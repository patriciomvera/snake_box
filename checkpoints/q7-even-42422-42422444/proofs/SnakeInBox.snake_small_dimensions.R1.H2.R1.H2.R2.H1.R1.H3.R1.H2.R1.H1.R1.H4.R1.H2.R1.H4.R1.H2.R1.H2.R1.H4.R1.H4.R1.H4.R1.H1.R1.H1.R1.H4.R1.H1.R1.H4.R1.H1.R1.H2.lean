import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s26651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1144013269854847028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1103512766159634536) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 6494001596149522546714) (lf 15906726061) (lf 15906726061))) (node (node (lf 614411) (lf 136347495432199) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 954863182198439990) (lf 15771984035) (lf 15771984035)) (node (lf 119311307415701) (lf 8781415865796572561416) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 7674638261661448142890) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1144037459110920256) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451407) (lf 7231916387398939181068) (lf 69825364451407) (lf 69825364451407)) (lf 3260675)) (node (node (lf 1302683) (lf 125355869110316) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 1035953265466703948) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 8781695095570539806740) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1597579) (lf 1105931) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1116991671688069172) (lf 15369281669) (lf 15369281669)) (node (lf 14027448519) (lf 6493920521460625080328) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324271) (lf 7305703371390492999706) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 16107233392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 8855419040162426601526) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 8191264170624869285896) (lf 14966907031) (lf 14966907031)) (node (lf 8523800679) (lf 909834889216999492) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295670933) (lf 9150611964845915668504) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 14227767372) (lf 65424633159703) (lf 65424633159703)) (node (lf 9371954918371161129118) (lf 6051207677487115059220) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244301)) (node (node (lf 120956615032972) (lf 8412670155297269645356) (lf 120956615032972) (lf 120956615032972)) (node (lf 5570650179) (lf 8634085149367948017748) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 6125057705276382412822) (lf 131407143526599) (lf 131407143526599)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8486511179185817124916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 8191029983444245594120) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452463) (lf 8781695098869074690074) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 6715389545532692463640) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 15301640256) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 8781316788803793485836) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161176) (lf 7969903274725300846660) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13745439023113) (lf 8412526040109193527340) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764496) (lf 8781343814799604269076) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490073)) (node (node (lf 14966579355) (lf 8486529189186280128556) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 8855491117547673960538) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642341) (lf 7969759134248457289750) (lf 66528037642341) (lf 66528037642341)) (lf 3318163))) (node (node (node (lf 1122439) (lf 1105984) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 954863182198341686) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 8191075019440519381000) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 7969930276531855818784) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879587985) (lf 8486313005409049673752) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 1035944469373550656) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 6493947545257412608012) (lf 122610245001371) (lf 122610245001371)) (lf 1720444884563640414)) (node (node (lf 88520954912905) (lf 9150404810258172526636) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752142490) (lf 139653278580836) (lf 12752142490) (lf 12752142490)) (node (lf 15504007331) (lf 7231916391796985692180) (lf 15504007331) (lf 15504007331)) (lf 3162411)) (node (node (lf 15100813465) (lf 819754093328646196) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 9371999957110039068772) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098570) (lf 8560172038198548529174) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 123157382692916) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495237412451287052) (lf 6272523563778688778248) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080994218402152620) (lf 7674593216869081333786) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1663115) (lf 1138764) (lf 1663115) (lf 1663115)) (node (lf 3288703019) (lf 1144014369366573110) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 7674638242969750470664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 7969885246033140170794) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 126454038577176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187605) (lf 1117018059967332416) (lf 3557187605) (lf 3557187605)) (node (lf 123710025195727) (lf 909828289194442764) (lf 123710025195727) (lf 123710025195727)) (lf 3482023)) (node (node (lf 1794203) (lf 136350985551916) (lf 1794203) (lf 1794203)) (node (lf 140200551833775) (lf 1053968763756265548) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 6493947550754970746902) (lf 57731273252903) (lf 57731273252903)) (lf 3457347))) (node (node (node (lf 7158066364012550996100) (lf 810742494416699399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 8412670159695316156468) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972619) (lf 8781316786604770230280) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 8560081968405024210970) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 9150593966940080570422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004269683425430) (lf 8781695088973470040072) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130791) (lf 972886383511928902) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 9371981900930087698456) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 15435874380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457315872) (lf 7453160227091591118868) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211535)) (node (node (lf 6375612447) (lf 9371900847131911159852) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 9371981933915436531796) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7969732112650693017622) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 8855464075059188760628) (lf 12416589991) (lf 12416589991)) (node (lf 131955422773392) (lf 6272586614173472079880) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372026984762365821102) (lf 7969786161343779700768) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214731785) (lf 7822194189957278826520) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 16643981376) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930329) (lf 6493929530858903093260) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904835801273) (lf 8781560015069509140550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945346057) (lf 9150395803058917769260) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 131956025983066) (lf 12416639129) (lf 12416639129)) (node (lf 1013430876934635680) (lf 6272640663966070390804) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 9371972904725949218860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 8634103170363527299168) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 7305703369191469744150) (lf 15638257893) (lf 15638257893)) (lf 3440993))) (node (node (node (lf 9739988966106397196292) (lf 9328754752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 1053942375476887606) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698569923) (lf 7969732104954111623176) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 7674611236765148987428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 9150404799263056248856) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 1144030862041055296) (lf 16174686353) (lf 16174686353)) (node (lf 990912328639266970) (lf 8191048000041778364428) (lf 990912328639266970) (lf 990912328639266970)) (lf 140204310388927)) (node (node (lf 119307280490633) (lf 981879282807078956) (lf 119307280490633) (lf 119307280490633)) (node (lf 532525) (lf 139653412798566) (lf 532525) (lf 532525)) (node (lf 1876069) (lf 7969786154746709934100) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 2617548835) (lf 8486322028001467220020) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150666050922397696102) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 8560199059796312801302) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 131953475846196) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 7674476113383164837896) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 6494019610548032061466) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017446539126980612) (lf 15033491552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 8486457137089800208438) (lf 3020251149) (lf 3020251149)) (node (lf 14967054487) (lf 972878683709308936) (lf 14967054487) (lf 14967054487)) (node (lf 2040053) (lf 972878686393663536) (lf 2040053) (lf 2040053))) (node (node (lf 12147925139) (lf 139648178307096) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1117019159478976576) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114603743) (lf 7453376395475658784780) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 14832328853) (lf 1008900880974053420) (lf 14832328853) (lf 14832328853)) (node (lf 4362592289) (lf 1080992560946430028) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118798886) (lf 8559982887014198624278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 11543863340) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 8265123228703135580212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 6124994647185017716744) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 8560181047596826542106) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 128649974611979) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 9371981917422762115126) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 6272559594774731063308) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 999913478834339920) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 9372062965723380514840) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 17046683724) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025212113) (lf 6051225691885624573972) (lf 123710025212113) (lf 123710025212113)) (lf 3326223)) (node (node (lf 6375596055) (lf 8634058105779951190060) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 9372026969911710318676) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 7674593214670058078230) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 1053941278180196404) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 9150620987438333214772) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 7674539163777948139528) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 972878685319921696) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 8633850929201975492632) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 126450682921024) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (node (lf 9187586568371679461560) (lf 8781695125257353756746) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330573015638421454856) (lf 819749695282135084) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 136901614280857) (lf 126458870415456) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181492323) (lf 7969741118750436147220) (lf 7181492323) (lf 7181492323)) (lf 3244321)) (node (node (lf 53330676293657) (lf 8855491092258906521644) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026937276495052932) (lf 8855491120846208843872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 8191147084731138834454) (lf 136905372803301) (lf 136905372803301)) (lf 3391845))) (node (node (node (lf 1188963496839159814) (lf 119852807749639) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 119858981978166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 7969741112153366380552) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085497268139327664) (lf 7453250308979743342630) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 981868287690801176) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 1053962166686400576) (lf 3691405347) (lf 3691405347)) (node (lf 15101305045) (lf 6272640659568023879692) (lf 15101305045) (lf 15101305045)) (lf 140204243140798)) (node (node (lf 119309428072601) (lf 1053936877918748716) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356211759) (lf 136355548954736) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 7674728321559367811092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309873)) (node (node (lf 11476967587) (lf 954862082686713908) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 9372063010803357253738) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 8560289131788860375062) (lf 129207851638955) (lf 129207851638955)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 981883680853688372) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 5534689829625983565832) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 7969759136447480545306) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774698310208405636) (lf 15436144742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 8265123229802647207990) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005383) (lf 7453376393276635529224) (lf 14967005383) (lf 14967005383)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 8634031073187070640152) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1144042956669141056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114587355) (lf 8781587004781436207116) (lf 17114587355) (lf 17114587355)) (lf 3293449)) (node (node (lf 14832279693) (lf 1116987273641558060) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 8486484175180238897236) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 7305631311597431685142) (lf 128108608643239) (lf 128108608643239)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 981879282806915079) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 8855419039062914973748) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192721) (lf 7231799291609604079624) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 8781559990880253329434) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433759) (lf 1117012563415990362) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 622656) (lf 7449468971) (lf 7449468971)) (node (lf 1549304248956297240) (lf 7674512144379207122956) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2023607) (lf 1071975470918910040) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 810742496027377708) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025113761) (lf 7231817312605183361044) (lf 123710025113761) (lf 123710025113761)) (lf 3162391)) (node (node (lf 12819112095) (lf 8412724198492798189612) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 8634112174264247173210) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 6494019608349008805910) (lf 1908841) (lf 1908841)) (lf 3391835))) (node (node (node (lf 73735) (lf 100064618446902) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 9372026952319524274228) (lf 12416589961) (lf 12416589961)) (node (lf 6107586579) (lf 828750301493461000) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792662138960) (lf 7674728328156437577760) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940557) (lf 6715425574329711493144) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 139646433067072) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224209946) (lf 8781325796003048243212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1941725) (lf 8781695136252470034526) (lf 1941725) (lf 1941725))) (node (node (lf 119307280507029) (lf 8412535047308448284716) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819259547) (lf 126459138850916) (lf 12819259547) (lf 12819259547)) (node (lf 15369789635) (lf 7969759133148945661972) (lf 15369789635) (lf 15369789635)) (lf 3309861)) (node (node (lf 10805829785) (lf 9372026947921477763116) (lf 10805829785) (lf 10805829785)) (node (lf 1468216364241534982) (lf 9150621013826612281444) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1117024664621465828) (lf 1044936278686892054) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457383))) (node (node (node (lf 684626317392527492) (lf 125351036977159) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234467) (lf 128655075131446) (lf 11611234467) (lf 11611234467)) (node (lf 1531270608053633044) (lf 7305676339897124077576) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 679987) (lf 7969876236634862157862) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1080947480969347096) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1026943867054456896) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034767) (lf 7231889365801174908940) (lf 53332690034767) (lf 53332690034767)) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 11543347244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956063) (lf 1080980466318344268) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074085041039229092) (lf 8560199058696801173524) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408183)) (node (node (lf 12013854883) (lf 1035926877187342388) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173196812426) (lf 134703329247300) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1062978719843958954) (lf 7453223280784909303834) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 12080218164) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 7231871359099246788634) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 136348502523968) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 981884780365316150) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406084) (lf 7231916385199915925512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 7969786166841337839658) (lf 2023651) (lf 2023651))) (node (node (lf 46730922074117) (lf 119856968712216) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466531) (lf 1035953265466703936) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 7674638245168773726220) (lf 69825364451359) (lf 69825364451359)) (lf 3293443)) (node (node (lf 14698143899) (lf 126455380754476) (lf 14698143899) (lf 14698143899)) (node (lf 17114325175) (lf 1053967664244621388) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616135) (lf 6051225692985136201750) (lf 61029942616135) (lf 61029942616135)) (lf 3440961))) (node (node (node (lf 1335443) (lf 810731504870522904) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 1144013269854945332) (lf 99517413499013) (lf 99517413499013)) (node (lf 14966989007) (lf 7305577260705321746440) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 7453277323980437848090) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 16107266160) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621060294) (lf 8781559980984648679432) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 8634112137980363456536) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 14630469708) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 6124994653782087483412) (lf 1843297) (lf 1843297)) (lf 3260685)) (node (node (lf 120957017686156) (lf 8634031084182186917932) (lf 120957017686156) (lf 120957017686156)) (node (lf 97322144410151951708749891) (lf 8634112170965712289876) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 6272631657866327261206) (lf 131407143526567) (lf 131407143526567)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 1116987274648551468) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 8634085131775761973300) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353681) (lf 8781325793804024987656) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 828753601639006240) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957193) (lf 774702703086764056) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 15435874368) (lf 16040468655) (lf 16040468655)) (node (lf 15101272217) (lf 5682272791614206427148) (lf 15101272217) (lf 15101272217)) (node (lf 206716307046488) (lf 7969930296323065118788) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945346069) (lf 8486313016404165951532) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 125358956118106) (lf 12416639157) (lf 12416639157)) (node (lf 1013431976714764448) (lf 7969714097152671875092) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162395)) (node (node (lf 12819095703) (lf 8634103141776224976940) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 9371999951612480929882) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068098148) (lf 8560054944608236683286) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342687))) (node (node (node (lf 1237127) (lf 524299) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230564) (lf 981884780365217846) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1794259) (lf 8560009900915381501960) (lf 1794259) (lf 1794259)) (node (lf 132507192107185) (lf 8560226086891635212320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027071633) (lf 819738699360550936) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1053958868151468096) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867210) (lf 7453178237092054122508) (lf 999920078253867210) (lf 999920078253867210)) (lf 1720444884563640382)) (node (node (lf 101715631349909) (lf 11543248940) (lf 101715631349909) (lf 101715631349909)) (node (lf 12752076954) (lf 128658296356966) (lf 12752076954) (lf 12752076954)) (node (lf 15772442819) (lf 7305703368091958116372) (lf 15772442819) (lf 15772442819)) (lf 3195179)) (node (node (lf 15100813457) (lf 7822239241346715402292) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 9150666049822886068324) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098538) (lf 8560181045397803286550) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 125356405981236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 6493884492663606050824) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7969741122048971030554) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8043735279319965663286) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564352151) (lf 7969786148149640167432) (lf 14564352151) (lf 14564352151)) (node (lf 1859763) (lf 7969930282029413957674) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 128653061865496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557072917) (lf 1144039658134208576) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862875) (lf 936849886958714892) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 10805797013) (lf 139649520484396) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 1080990361923141708) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365607) (lf 7453178242589612261398) (lf 61029808365607) (lf 61029808365607)) (lf 3178821))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8486457135990288580660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 5682272789415183171592) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 8781442897289941483546) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695889) (lf 17046790270) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 8634103147273783115830) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568620961942) (lf 5534689831825006821388) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2040055) (lf 936859785516154954) (lf 2040055) (lf 2040055))) (node (node (lf 30238650343447) (lf 9371999915328597213208) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 15704342604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457250336) (lf 7674521155976508391444) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244303)) (node (node (lf 2080595991) (lf 8265123224305089069100) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8855491114249139077204) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 6272640665065582018582) (lf 135805189808295) (lf 135805189808295)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 12080734260) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 9150611980239078457396) (lf 15637815463) (lf 15637815463)) (node (lf 1080987069898670224) (lf 6493947543058389352456) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762097385646) (lf 855785095008075808) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473609) (lf 8043555118842196099096) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 17046683712) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554264) (lf 7231799293808627335180) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1121531563521933528) (lf 8781695123058330501190) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945329673) (lf 9371756731943835041836) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 136354072559706) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 6494001592850987663380) (lf 1859683) (lf 1859683)) (lf 3293467)) (node (node (lf 1318945) (lf 8634112148975479734316) (lf 1318945) (lf 1318945)) (node (lf 125358554259650) (lf 9150612004428334268512) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803303) (lf 7453277321781414592534) (lf 136905372803303) (lf 136905372803303)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 116553870213127) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 1080963973643763766) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698569875) (lf 6272640657369000624136) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 972878685588357156) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 10201071640) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1008926169741606976) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305051) (lf 8559982881516640485388) (lf 15101305051) (lf 15101305051)) (lf 140203773386943)) (node (node (lf 119309428007061) (lf 1008900880973955116) (lf 119309428007061) (lf 119309428007061)) (node (lf 434221) (lf 131957099724906) (lf 434221) (lf 434221)) (node (lf 57731139018789) (lf 8191147083631627206676) (lf 57731139018789) (lf 57731139018789)) (lf 3326251)) (node (node (lf 2885984291) (lf 8633895980591412068404) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 9372026979807314968678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 8191291199919214952470) (lf 131407546245291) (lf 131407546245291)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 7969624018563054534664) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 7231889373497756303386) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797121270329483274) (lf 15301927012) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288703013) (lf 8634031089679745056822) (lf 3288703013) (lf 3288703013)) (node (lf 16577667271) (lf 1071957875511640072) (lf 16577667271) (lf 16577667271)) (node (lf 2007269) (lf 1044936280431722544) (lf 2007269) (lf 2007269))) (node (node (lf 14295408787) (lf 1035911484024651800) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296319140) (lf 1144040757645852736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101321375) (lf 8781541968785162420236) (lf 15101321375) (lf 15101321375)) (lf 3211529)) (node (node (lf 14832328845) (lf 1035922479140929580) (lf 14832328845) (lf 14832328845)) (node (lf 35738356162593) (lf 1144042956669141068) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 8781343815899115896854) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 94567060308012) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8412697181293080428596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 6272568599774962565128) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8781541976481743814682) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302663) (lf 136348502523980) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 8855491097756464660534) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 6493920523659648335884) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783927) (lf 1044949475108126800) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 6715425585324827770924) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025212065) (lf 6125012668180596998164) (lf 123710025212065) (lf 123710025212065)) (lf 3195157)) (node (node (lf 6375858207) (lf 8855419034664868462636) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8634085152666482901082) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 7969741119849947774998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 9371981916323250487348) (lf 11879620745) (lf 11879620745)) (node (lf 6107603027) (lf 7969687068957837836296) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 999900283084193824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 8855211858086892765208) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 128649974612032) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033349713947) (lf 7969669056758351577100) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121530463204868280) (lf 8781623070961850581072) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10330573015638421438472) (lf 7822239236948668891180) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (node (lf 7181459491) (lf 6494019607249497178132) (lf 7181459491) (lf 7181459491)) (lf 3178789)) (node (node (lf 53330676293649) (lf 9150638997438796218412) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026937276495052932) (lf 9150639026026098540640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 8781442895090918227990) (lf 16175145189) (lf 16175145189)) (lf 3424613))) (node (node (node (lf 9731907717) (lf 119855827861568) (lf 9731907717) (lf 9731907717)) (node (lf 10994736874783114616842) (lf 123157516910646) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933972254741) (lf 8781397851398063046664) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 7674638259462424887334) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1008889885857677336) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1080983764853276736) (lf 3691405331) (lf 3691405331)) (node (lf 1843421) (lf 7231871351402665394188) (lf 1843421) (lf 1843421)) (lf 140203706269886)) (node (node (lf 6789122479188201341064) (lf 1080958476085624876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356211743) (lf 139654083887216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603338648727093284) (lf 8560172037099036901396) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391797)) (node (node (lf 12013838499) (lf 981883680853590068) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 9372063014101892137072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071986469458690250) (lf 8781695096670051434518) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1008905279020564532) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 5682263782215928414216) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833871) (lf 8560054946807259938842) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 15435874315) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 8412697182392592056374) (lf 130304007577771) (lf 130304007577771)) (node (lf 14967005335) (lf 8781541966586139164680) (lf 14967005335) (lf 14967005335)) (node (lf 8523817079) (lf 8781623053369664536624) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295441557) (lf 8634058094784834912280) (lf 14295441557) (lf 14295441557)) (node (lf 1098979476296204436) (lf 1117024657037197376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070879) (lf 8781623033578455236620) (lf 14967070879) (lf 14967070879)) (lf 3326217)) (node (node (lf 87971266199692) (lf 1144008871808434220) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 8634058127770183745620) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 7969714098252183502870) (lf 135805726957799) (lf 135805726957799)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 981879285827190828) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 9150566944242804670516) (lf 12282355879) (lf 12282355879)) (node (lf 12396644407632502292496) (lf 7453160220494521352200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485287) (lf 8560226083593100328986) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 1117018060974129252) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 14227767360) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 7969660049559096819724) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 1071984267011932264) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 7822230229749414133804) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961617) (lf 7453178241490100633620) (lf 123709890961617) (lf 123709890961617)) (lf 3211543)) (node (node (lf 14966595743) (lf 8634085127377715462188) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 8855473103149164445786) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 7231889371298733047830) (lf 62129454243941) (lf 62129454243941)) (lf 3440987))) (node (node (node (lf 188423) (lf 100060658843659) (lf 188423) (lf 188423)) (node (lf 15637881009) (lf 9372062981116543303732) (lf 15637881009) (lf 15637881009)) (node (lf 1745107) (lf 7010483398720960593928) (lf 1745107) (lf 1745107)) (node (lf 1657386792662138928) (lf 7674737335355692335136) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715081) (lf 810731500105793560) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 981901273039798336) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558295504352788506) (lf 6051225687487578062860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 16376496348)) (node (node (lf 101715631349911) (lf 8486322023603420708908) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819194011) (lf 128658162139236) (lf 12819194011) (lf 12819194011)) (node (lf 15369789603) (lf 8560054943508725055508) (lf 15369789603) (lf 15369789603)) (lf 3162407)) (node (node (lf 15100813471) (lf 9372062976718496792620) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106338197510) (lf 9371981942711529554020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1071957876451164182) (lf 1925227) (lf 1925227)) (lf 3309929))) (node (node (node (lf 106507) (lf 125353386082368) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 131953610063926) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522401300) (lf 7453250292487068925960) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1666396739890462770) (lf 7453376409769309945894) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 1116976278525181976) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035951066443415616) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 7674611223571009454092) (lf 69825498701915) (lf 69825498701915)) (lf 3195139)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 1117009263874179148) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 8781559987581718446100) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424567)) (node (node (lf 15235080355) (lf 1053941275965259828) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1103489673596534846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 7969732114849716273178) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 116560312827956) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920104516) (lf 5534653800828964536328) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177901) (lf 7305658335394219212826) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 136347495432203) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1035927976699068470) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 7305703361494888349704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 1044936280029069354) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 1053967664244621376) (lf 1466515) (lf 1466515)) (node (lf 12913288357382577569822) (lf 7969786150348663422988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3318163)) (node (node (lf 1269907) (lf 128654404042796) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 1080989262411497548) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616103) (lf 6125012669280108625942) (lf 61029942616103) (lf 61029942616103)) (lf 3522881))) (node (node (node (lf 1597587) (lf 83571943931928) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 8043735278220454035508) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730831) (lf 7453151213295266594824) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567638062) (lf 7674638252865355120666) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 9371927874227233570870) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999917878626533526) (lf 8191291192222633558024) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7986798647) (lf 1044942878038360132) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 8855473066865280729112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 15033172044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 6272568606372032331796) (lf 53332689952801) (lf 53332689952801)) (lf 3293453)) (node (node (lf 2214846487) (lf 8855392013067104190508) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8855473099850629562452) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 6493992586751244533782) (lf 127008828350631) (lf 127008828350631)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 98960341893127) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 9150593965840568942644) (lf 12416508069) (lf 12416508069)) (node (lf 131956429430990) (lf 6051225685288554807304) (lf 131956429430990) (lf 131956429430990)) (node (lf 9372026984762366017710) (lf 7674593220167616217120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 15704342592) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 6124994649384040972300) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 8781587035567761784900) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143619768329) (lf 8633886968994110799916) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 126458467762266) (lf 101717107974297) (lf 101717107974297)) (node (lf 1013431976714698912) (lf 8191075026037589147668) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195163)) (node (node (lf 14966579351) (lf 8855464070661142249516) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 9372026973210245202010) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404901) (lf 8781415873493153955862) (lf 132506789404901) (lf 132506789404901)) (lf 3375457))) (node (node (node (lf 1368199) (lf 1138752) (lf 1368199) (lf 1368199)) (node (lf 1044931881714614408) (lf 1008906378532094006) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 6272631650169745866760) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 8560262115688654241824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 1080980466318344256) (lf 16174686381) (lf 16174686381)) (node (lf 999920078253867162) (lf 7674539165976971395084) (lf 999920078253867162) (lf 999920078253867162)) (lf 1720444884563509310)) (node (node (lf 119307817394325) (lf 94563100786732) (lf 119307817394325) (lf 119307817394325)) (node (lf 11946770586) (lf 131956831289446) (lf 11946770586) (lf 11946770586)) (node (lf 15772442787) (lf 7453277320681902964756) (lf 15772442787) (lf 15772442787)) (lf 3244331)) (node (node (lf 123705863905425) (lf 8264961099116549947444) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177349128326) (lf 9372063007504822370404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 7674755344256643710998) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 126455917625396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 7231754255613330292744) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 8560036932408750424090) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887652990688889487364) (lf 14228217940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020251173) (lf 8265096208204882935862) (lf 3020251173) (lf 3020251173)) (node (lf 14967054535) (lf 8781442887394336833544) (lf 14967054535) (lf 14967054535)) (node (lf 1728691) (lf 8781623050071129653290) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 1387137825643986964) (lf 1053968763756265536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 972878683977744396) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 10805797005) (lf 954857684640301100) (lf 10805797005) (lf 10805797005)) (node (lf 1144019320927797406) (lf 1117019159478976588) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61029808136231) (lf 7674539171474529533974) (lf 61029808136231) (lf 61029808136231)) (lf 3195205))) (node (node (node (lf 872488965) (lf 819749699241558060) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8855392017465150701620) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 5903633718300100444168) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 972878684917268506) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302667) (lf 125353386082380) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 8634112154473037873206) (lf 1433647) (lf 1433647)) (node (lf 1108007568218308758) (lf 5682263784414951669772) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16712130743) (lf 972888582535184458) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650327059) (lf 9150666008041444212760) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091735) (lf 16107044940) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401054597152) (lf 8559964871516177481748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260687)) (node (node (lf 4228112411) (lf 8412697176895033917484) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150639019429028773972) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 6494001593950499291158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 98965375254580) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 9371972909123995729972) (lf 15637880999) (lf 15637880999)) (node (lf 1080987069898670224) (lf 7231817306008113594376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372022478413690945710) (lf 891813892027105312) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957257) (lf 8264916047727113371672) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 116553870311488) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 7305586270103599759372) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 8191327257303536304202) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48930482233353) (lf 819749694476828716) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 139652607492186) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 7453232284685629177876) (lf 6913040483) (lf 6913040483)) (lf 3326235)) (node (node (lf 53328528793625) (lf 8855473077860397006892) (lf 53328528793625) (lf 53328528793625)) (node (lf 116561454579844) (lf 8855473106447699329120) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175145191) (lf 7674638250666331865110) (lf 16175145191) (lf 16175145191)) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 116557292929088) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 12214435894) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 8781695104366632828964) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 83567984508952) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1026940568519524416) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 8781343810401557757964) (lf 14832853205) (lf 14832853205)) (lf 140204243271902)) (node (node (lf 101715631349897) (lf 1026915279751872556) (lf 101715631349897) (lf 101715631349897)) (node (lf 173727132581932) (lf 136355146301546) (lf 173727132581932) (lf 173727132581932)) (node (lf 1603338648727339076) (lf 8781442893991406600212) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178801)) (node (node (lf 2886000675) (lf 12080119860) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 9372063008604333998182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 8781587010278994346006) (lf 131407411962027) (lf 131407411962027)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 8190984947447971807240) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 7453250302382673575962) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11611021453) (lf 15301959780) (lf 11611021453) (lf 11611021453)) (node (lf 26941055082509) (lf 8855392018564662329398) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564253847) (lf 7674728314962298044424) (lf 14564253847) (lf 14564253847)) (node (lf 2007253) (lf 7674728336952530599984) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 1053925882802569240) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 1080992560946430016) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862863) (lf 7674755338759085572108) (lf 140202833862863) (lf 140202833862863)) (lf 3227913)) (node (node (lf 10805747853) (lf 1053936877918847020) (lf 10805747853) (lf 10805747853)) (node (lf 4362477601) (lf 1117024657037197388) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777123) (lf 6125039690877872898070) (lf 131407277777123) (lf 131407277777123)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 954857684640038919) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 8486484157588052852788) (lf 11745419427) (lf 11745419427)) (node (lf 62128917192783) (lf 6493929528659879837704) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 7674755346455666966554) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 9150639002936354357302) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 7231790286609372577804) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 1071971072872398928) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 810742495222071340) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179345) (lf 6272586620770541846548) (lf 123710025179345) (lf 123710025179345)) (lf 3227925)) (node (node (lf 10805829787) (lf 9150566939844758159404) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8634103167064992415834) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 8560036930209727168534) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342681))) (node (node (node (lf 7231862348606289805445) (lf 12214919222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 9150639001836842729524) (lf 12416491657) (lf 12416491657)) (node (lf 5704933443) (lf 8781343808202534502408) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 1044936279357980704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 9150359763266782461976) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 131948912148544) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275530) (lf 8191029985643268849676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007277) (lf 8781695128555888640080) (lf 2007277) (lf 2007277))) (node (node (lf 88520954929301) (lf 8043600165833586163756) (lf 88520954929301) (lf 88520954929301)) (node (lf 1116994424628740248) (lf 136354475212896) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15504023779) (lf 7305676346494193844244) (lf 15504023779) (lf 15504023779)) (lf 3227941)) (node (node (lf 10625612834976808763408) (lf 9371999926323713490988) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125358554259588) (lf 9372026976508780085344) (lf 125358554259588) (lf 125358554259588)) (node (lf 16712016101) (lf 936849887629803542) (lf 16712016101) (lf 16712016101)) (lf 3457381))) (node (node (node (lf 10268778629) (lf 119852807749643) (lf 10268778629) (lf 10268778629)) (node (lf 10994736874783047434250) (lf 125356540198966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522516036) (lf 6494019600652427411464) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1026904284635594776) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1117012562409111616) (lf 12282405043) (lf 12282405043)) (node (lf 1810645) (lf 7453232280287582666764) (lf 1810645) (lf 1810645)) (lf 1148553160883421374)) (node (node (lf 7969822186296669536392) (lf 1116987273641459756) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956087) (lf 139654620758136) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497681093) (lf 7674755343157132083220) (lf 130307497681093) (lf 130307497681093)) (lf 3424565)) (node (node (lf 15235063971) (lf 1008905279020466228) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576127045770) (lf 1103500667102363686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458690218) (lf 6272631660065350516762) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1026919677798481972) (lf 12148056197) (lf 12148056197)) (node (lf 7449862223) (lf 6124985639985762959368) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 8781415875692177211418) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 15436177510) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 8486484158687564480566) (lf 130303739125925) (lf 130303739125925)) (node (lf 14161600663) (lf 7674755336560062316552) (lf 14161600663) (lf 14161600663)) (node (lf 8121147495) (lf 8781695110963702595632) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 8412724187497681911832) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 1144046255204073536) (lf 1499191) (lf 1499191)) (node (lf 17114587343) (lf 8781695091172493295628) (lf 17114587343) (lf 17114587343)) (lf 3178765)) (node (node (lf 120957017735316) (lf 8043735273822407524396) (lf 120957017735316) (lf 120957017735316)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 8191075027137100775446) (lf 131407277777095) (lf 131407277777095)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 9371927873127721943092) (lf 15503581351) (lf 15503581351)) (node (lf 12396716465226540220432) (lf 7674521149379438624776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485263) (lf 8781587012478017601562) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695919) (lf 1117021359509012586) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 14630469696) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 8191020978444014092300) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264484952) (lf 7969903271426765963326) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6715326495144419672198) (lf 8043591158634331406380) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 136353669906516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 7674539170375017906196) (lf 123709890896033) (lf 123709890896033)) (lf 3227927)) (node (node (lf 10671579287) (lf 8855446056262632734764) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 9150621008329054142554) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 7453250300183650320406) (lf 66527500755045) (lf 66527500755045)) (lf 3473755))) (node (node (node (lf 319495) (lf 1053942377423388726) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 12214337590) (lf 15637815433) (lf 15637815433)) (node (lf 14698586323) (lf 7305631303900850290696) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792259289136) (lf 7969885240535582031904) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 1008922871206674496) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 2089087)) (node (node (lf 119307817394327) (lf 8633895976193365557292) (lf 119307817394327) (lf 119307817394327)) (node (lf 12013887643) (lf 131956697071716) (lf 12013887643) (lf 12013887643)) (node (lf 15772475619) (lf 8781415872393642328084) (lf 15772475619) (lf 15772475619)) (lf 3227943)) (node (node (lf 123705863954585) (lf 819754092523339828) (lf 123705863954585) (lf 123705863954585)) (node (lf 1468229558850871302) (lf 8855491123045232099428) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61030076801067) (lf 7674728322658879438870) (lf 61030076801067) (lf 61030076801067)) (lf 3359083))) (node (node (node (lf 221195) (lf 125353654517824) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 136351656640566) (lf 11745452195) (lf 11745452195)) (node (lf 117112149942421) (lf 7674611221371986198536) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 8781559997477323096102) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1143997876692058136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 1053965465221333056) (lf 1499315) (lf 1499315)) (node (lf 53332690034719) (lf 8191120057635816423436) (lf 53332690034719) (lf 53332690034719)) (lf 3227907)) (node (node (lf 1270031589404983306) (lf 119858310889516) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823216672799) (lf 1053962166686400588) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 8781587009179482718228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522871)) (node (node (lf 12013887651) (lf 1080962874132135988) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1103492972534120516) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 8781388854094412939290) (lf 16175177963) (lf 16175177963)) (lf 3539315))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 5682227753418909384712) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 7453232287984164061210) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 1105996) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1053942375476985910) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 7453277314084833198088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 7674728333653995716650) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1080989262411497536) (lf 1482805) (lf 1482805)) (node (lf 15101321435) (lf 882806691430170636) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 14698111123) (lf 131952938975276) (lf 14698111123) (lf 14698111123)) (node (lf 17114325151) (lf 1117018059967332428) (lf 17114325151) (lf 17114325151)) (node (lf 65427989127207) (lf 6272586621870053474326) (lf 65427989127207) (lf 65427989127207)) (lf 3547567))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8265096207105371308084) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 7674512142180183867400) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 8191147086930162090010) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 16644137080) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 8634085132875273601078) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568621060246) (lf 8781623031379431981064) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17114800375) (lf 1071964475802632260) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 9150620972045170425880) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 15301640268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457315920) (lf 6493929535256949604372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162383)) (node (node (lf 4228128799) (lf 9150539918246993887276) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 7453223278585886048278) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 98960341893131) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 9371954894725486215220) (lf 15637733541) (lf 15637733541)) (node (lf 123159329751184) (lf 6125012661583527231496) (lf 123159329751184) (lf 123159329751184)) (node (lf 8855513644349823500462) (lf 7969741125347505913888) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957261) (lf 774702703892070424) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 16107044928) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 6272568601973985820684) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 8781695121958818873412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233367) (lf 8855247897879028072492) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297269) (lf 128657491050586) (lf 136901614297269) (lf 136901614297269)) (node (lf 1013431976446263456) (lf 7969732111551181389844) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244315)) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 9372063002007264231514) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 7231916392896497319958) (lf 136904835916005) (lf 136904835916005)) (lf 3408225))) (node (node (node (lf 1630343) (lf 9060319296) (lf 1630343) (lf 1630343)) (node (lf 1044936279761125512) (lf 1026920777310011446) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 8781695102167609573408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252833928) (lf 8633895965198249279512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 1117009263874179136) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253801626) (lf 7969687071156861091852) (lf 999920078253801626) (lf 999920078253801626)) (lf 1720444884026638398)) (node (node (lf 101715094446217) (lf 954857684640202796) (lf 101715094446217) (lf 101715094446217)) (node (lf 532533) (lf 136354877866086) (lf 532533) (lf 532533)) (node (lf 8634112179769926238370) (lf 7674638249566820237332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260715)) (node (node (lf 1008894837821472912) (lf 8412535051706494795828) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 9150639029324633423974) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 7969903249436533407766) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 128654940913716) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 7453115184498247565320) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 8781397861293667696666) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797105876965343236) (lf 14630838362) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577716441) (lf 936849886690279432) (lf 16577716441) (lf 16577716441)) (node (lf 1108019663920054450) (lf 8781695107665167712298) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516071190675) (lf 136349643374616) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 1080990361923141696) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321423) (lf 1044936278015803404) (lf 15101321423) (lf 15101321423)) (lf 3383707)) (node (node (lf 10403094669) (lf 981879282807177260) (lf 10403094669) (lf 10403094669)) (node (lf 4362592305) (lf 1144040757645852748) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798918) (lf 7969687076654419230742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 9371900851529957670964) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 6051207670890045292552) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 8781532969282489057306) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 128649974611975) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1044946176573243466) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256524826167014998022) (lf 9372026936926361485336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505339063) (lf 16643981388) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025212121) (lf 8781325800401094754324) (lf 123710025212121) (lf 123710025212121)) (lf 3293455)) (node (node (lf 6375596059) (lf 8486484153190006341676) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 9371999948313946046548) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7453232285785140805654) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 954862082686615559) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 8855473082258443518004) (lf 15637733513) (lf 15637733513)) (node (lf 131956429430928) (lf 7453178234893030866952) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 936849888300892192) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 8486276976612030644248) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 119852807848000) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 7453160222693544607756) (lf 52232909905995) (lf 52232909905995)) (node (lf 1121531563521802424) (lf 8781623067663315697738) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573015638421454868) (lf 100067101294636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711622837) (lf 125359358771296) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 7674593213570546450452) (lf 7181475939) (lf 7181475939)) (lf 3178785)) (node (node (lf 53328528744465) (lf 9150620983040286703660) (lf 53328528744465) (lf 53328528744465)) (node (lf 125357547602052) (lf 9371981940512506298464) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016103) (lf 7969786155846221561878) (lf 16712016103) (lf 16712016103)) (lf 3375461))) (node (node (node (lf 1188963496369373188) (lf 116553870213131) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10994466657705893576714) (lf 116560447045686) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933972369429) (lf 7453232278088559411208) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367650955440) (lf 7305676356389798494246) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5570256915) (lf 954846689523925016) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 1035947767908483136) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 7453223273088327909388) (lf 1810651) (lf 1810651)) (lf 140204243271870)) (node (node (lf 119307817394313) (lf 1035922479140831276) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 972878684514615316) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211569)) (node (node (lf 11208532131) (lf 98961147297844) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 9150666053121420951658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 8781623039076013375510) (lf 131407411765419) (lf 131407411765419)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 954862082686812212) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 8781280757807751200776) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 7674611231267590848538) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11610988677) (lf 15435874311) (lf 11610988677) (lf 11610988677)) (node (lf 3020201997) (lf 9371900852629469298742) (lf 3020201997) (lf 3020201997)) (node (lf 16577667223) (lf 7969876220142187741192) (lf 16577667223) (lf 16577667223)) (node (lf 2007221) (lf 7969903263730184568880) (lf 2007221) (lf 2007221))) (node (node (lf 10268876933) (lf 8412670144302153367576) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 1117021358502264896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070927) (lf 8781559983183671934988) (lf 14967070927) (lf 14967070927)) (lf 3260681)) (node (node (lf 14832377997) (lf 1080958476085723180) (lf 14832377997) (lf 14832377997)) (node (lf 1441187619047604256) (lf 1144046255204073548) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643271) (lf 828750302432985110) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 954857688062918700) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 8634058110177997701172) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192781) (lf 828744803935240200) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 7969903251635556663322) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 9150666024534118629430) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 7453151215494289850380) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 1044953873154637912) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 98967589650476) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179297) (lf 6493947549655459119124) (lf 123710025179297) (lf 123710025179297)) (lf 3277077)) (node (node (lf 10805829783) (lf 9371927868729675431980) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 8781397859094644441110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067))) (node (node (node (lf 1105927) (lf 100060658843655) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 9371999930721760002100) (lf 15637880997) (lf 15637880997)) (node (lf 5704933395) (lf 6125039683181291503624) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 1071957877122252832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 9371720692151699734552) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 136347495530560) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275482) (lf 8559964867118130970636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2007261) (lf 8781695132953935151192) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 8264961094718503436332) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819259563) (lf 139653010145376) (lf 12819259563) (lf 12819259563)) (node (lf 15772459235) (lf 7674611227969055965204) (lf 15772459235) (lf 15772459235)) (lf 3260709)) (node (node (lf 10625756950164884619280) (lf 9150666019036560490540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 8634112179761805312100) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 972878684648833046) (lf 16712081641) (lf 16712081641)) (lf 3506533))) (node (node (node (lf 10268844169) (lf 119856096297024) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 126456051843126) (lf 11745468587) (lf 11745468587)) (node (lf 1531272257522515988) (lf 7231889363602151653384) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811091) (lf 7674728331454972461094) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1053925882802470936) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1144034160575987776) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 7674593209172499939340) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 1144008871808335916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956079) (lf 1053958868151468108) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041039229124) (lf 7969903248337021779988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359031)) (node (node (lf 11476983971) (lf 1026919677798383668) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173398212746) (lf 1103500667773452336) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458493610) (lf 6493992588950267789338) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 1080962874132234292) (lf 15369412773) (lf 15369412773)) (node (lf 14027448523) (lf 6272559592575707807752) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324303) (lf 7231916395095520575514) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 15704580202) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 8634058111277509328950) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577716423) (lf 7969903241739952013320) (lf 16577716423) (lf 16577716423)) (node (lf 8121147447) (lf 972881985465417790) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 8634103130781108699160) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1144050653250650176) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587295) (lf 5682272796012252938260) (lf 17114587295) (lf 17114587295)) (lf 3195149)) (node (node (lf 120957017735308) (lf 8265096202707324796972) (lf 120957017735308) (lf 120957017735308)) (node (lf 5033746499) (lf 8412724220483030745172) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 8560009908611962896406) (lf 135805324288199) (lf 135805324288199)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 1026915282100977708) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 8412724202890844700724) (lf 15503646887) (lf 15503646887)) (node (lf 12396716473473078771728) (lf 7969669054559328321544) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452495) (lf 8560289133987883630618) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 6641602569237720039448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 15033172032) (lf 11879702699) (lf 11879702699)) (node (lf 14564368537) (lf 8559955859918876213260) (lf 14564368537) (lf 14564368537)) (node (lf 206716307161192) (lf 8781695118660283990078) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 8264952087519248678956) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622460577) (lf 7969687075554907602964) (lf 123709622460577) (lf 123709622460577)) (lf 3277079)) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 9371981937213971415130) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 7674611229068567592982) (lf 66528037642343) (lf 66528037642343)) (lf 3490139))) (node (node (node (lf 581639) (lf 524295) (lf 581639) (lf 581639)) (node (lf 15637880969) (lf 100060658925622) (lf 15637880969) (lf 15637880969)) (node (lf 14295916739) (lf 7969714090555602108424) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7969903254934091546656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 8412526029114077249560) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1026937269984591936) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 6272586616372495335436) (lf 122610245066955) (lf 122610245066955)) (lf 69826438225983)) (node (node (lf 119309428007063) (lf 8855256905078282829868) (lf 119309428007063) (lf 119309428007063)) (node (lf 12752142506) (lf 136354743648356) (lf 12752142506) (lf 12752142506)) (node (lf 15504007363) (lf 828759098391920660) (lf 15504007363) (lf 15504007363)) (lf 3309863)) (node (node (lf 10805780625) (lf 100067638165556) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 9150639028225121796196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 7969876227838769135638) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 352267) (lf 128652189450304) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 139650191573046) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237829) (lf 7969759126551875895304) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007251) (lf 8781695105466144456742) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 10201169944) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1117015860944044096) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701903) (lf 8781415867995595816972) (lf 69825498701903) (lf 69825498701903)) (lf 3252619)) (node (node (lf 1270064574753816586) (lf 123156845821996) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819292335) (lf 1053965465221333068) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 8781623037976501747732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277117)) (node (node (lf 15235113123) (lf 1116991671687970868) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1103500669518282826) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 6272640667264605274138) (lf 15906726117) (lf 15906726117)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p26651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fa3eec8070fed1dee403877a8fa7201c3e9479f90261e7a37ec7ff0df91d563ff87548e6b1ffc39a47cd901e3dfa37bc80f0ded1e6640787e68f0f203c3cc47858f0e1e123e5c7cd0f951efe3e687be8f671f343d947a38f9a1e8a1d1c7f307451f6e3f987e28fb31fcc3ec47a18fe61e823eac7f30fa91f0e40b87dc8f031e043f547c18f021f0a3dac7810f691ea63c087a88f1b1f043ed47598f821d621b6c7e906d91bee40886fa8f1320443c6467b8ffa19ea3bfc7fb0cf51c063fc867a87471e241d1436d8efe0db2005c70100151bf637e800a8df71bec00546f78dee002a791c4f51e453cd63558f349e17021c78542c5810e0b12368c6910da10fce04483f28133020c04c45798d2615e218bc697062d0c6634b831887eb02241fa43f981120fe2120c06504810a0e04382828d971a4436544858d2a12121f2c06707c904f6031813c8aef1a4c2bb457f8d2615fa2bdc6930af515f6349857c890f1a5424344838d2a120a244c69509110c5634b831486371a5c18d43138d2e0c4a366c6910d991b3e34886ce9ef7055c7bd4f138d523c4a77ec6971df93b6e0328eda9ebf0b3c7af4f9d80c606dc0ad813c9e9306dc03181551e913e6e2b1802880d3032c0344cef85160a1c6774f398082018479c4f998a423e5e23184e89ee3180415347499ee21d223cec7810f391d7e38e8743901e1d0a381c00b0e061d7a3b1c76304e93bc60238ef08e5b0b24326423380ba08ca03cc06100f1028639680a09f0b002c7c2808c9f2b039421080be9f2703947c8c423017d3e167c287208e0b1c140484f8f85c202fa39bc7e90e6d1e6e3c787108e530284394879390221e6a15fc087057e02fa1fbc08907ed1c9e02c80a10e4e203c388806d00063d02173c2e7017d1be62c686f88e570284393872b101e1ffc38887931f1e0f621fdc08907f53e3e002806c9f0f3e1c1fd4f8d8e2a1d923d2c7a508793e2e02c83dc9f1300b4145870501193e1e00d80be9edb016401881eb1eda09d2398c73101413e163ff86fc9f070284393880f0e2201b27c0c7150f4d1be637c83dc9eff1c9c0504f419e8208ca3fac8130fea19ea038c05900e13df62d484ac85b70e4c16d474f801602843a786fa8ed31f043b44f7b81e23d72382c70501413de639480a09e9702847a5817c9eef0b0c3344f7580b2030c046806b1ee71c54390426f80fe09ba7b8c7e90ecd3dbe3b487c10e493db63b4800b0e071f043814f3388a612d47994f6b889e14a27b4c69b0d7d3d9e40c87b990261ee2402c80710091cbe39780a08f5b204c3d64f65885e12b27b1c54d1ec316f47764815902e205479747338e6620443894f5f884a02fa7aec06303860cb409e476381421d3c3b14761901e1d823aec7ff0eb91d463a887158ffe1c52034c05d00d13d5e32a8b648edf1d8c3b782d880d300bc034471f90221c7a79ecf3d05b11e5e77087ce8eb720443b1470780ba3d5a382c727101e1c7237cc79701421c1c39843db8eb61d7c37c87050e221e541ed4f5b8e5602821edc3db00d93d663ff87929eaf07b411941618086058216bc08d05ae3d5638f876f90221dba7a9c089083e02fa39ec7ff0e791dc6382877087b700141ed4739901e1ce279dc06901423cec3884f518fd21d227a7c80f0eb51d1640887448f1f203c3c74f4d81423d2e3a2874f90221ca20eac0cf03aa028479d874e8dff028439586ff0e7a04ba7a4c0f102793d1e40887329e8b1c143af4f4390321f7e40987de9e831d7c05087050e5d3cfe16b8f3d81421db479dc80f0e4d1fc640e865b0e131c243f84f3981a601e279bc69b0dc63b8c35e4ee78d363b9a3bec6310ddd1c36386877c9e6b1a5425e86ce83f707e40fd868e9e6711dc385c7b30d821c2c405470f8e1e2052798c13706793cbe34d86e48ee7204c3b94f2d8d2e3cb2387c70f10021b02796c2f506293cae34885d70d993c4e3488f129e531a6c3604f2783e600a2791c69108b612f47914f258d461b921a8c11906a13c8e09084848eef205c3bb43518d220bdc1a883149e43149c78fc7ad10261f1a78ec679064d3c6e34a845b097e13d408d84848fef1fdc33d47af900e1eba78cc6a70ddd1d0638587409e2f1eac3dbc8170f6d3c563db881710013c4e2e586ca9e2319ec3dd88070fed3c3e1b0836306060a0a3bac8070ee93c3601180250acd3c2e0ff82c905050b1616282829e13149c227c805100e1f22222c4450156113a783c6a306ea0c92782c011004a0f32781c36106ca2e5604381f1058e0a0a255c3ad09552e160448427075a0fea5c0cb81170a16ec2e08b8c970b2e542de8b8a97032e1c5c285bf17013c0605380ab0a421ac42544eff80ce1ad41f2416180c2036c0b080788e7f1fa439f459f87ca165e2cb859f0d1d3bf617b83129df7021c1b241f5816202dc01441f383e607d43474ef98d561b2a77bc6830d12129a368c6a90da114ae27d852a82df036c030816f00f11b4e34886d28957022421383f2894b12ac34284a48a7b14f436d45318a621b6a77ac697043e15fa779c42100ce0e941f24ef180c2037c03c4215845208540144eef8d3e12dc36045e587d21792776c6bf0ade3bae40187d190261f42774c3e909b53b9e35f8ee58dc63b8e4008ee1902e205276fc69f0d812696572836913493b7622f846100513b6e0fb82c50481) (q (ReplayFast.packedGroup 6 0xa2c0f680691f1a09ba39cce091c7a385c1268245051619bc71d82a30ca6261a04ec03501d201ac38887190e361d8439c87710f5204bc04e81ab21723cec12282d91bfa42d470e50b985b2387414590b783da09ba16cc65510220b641ff828b0956385279dce0f10220ffc2558e069b4b3cec6d28f4b9896322461a8c8d18ea01f407581ab00b6104c15c8f4a9b4b00bc03587110e8636947088db901d606ac0be50ab81d21cf60d5873d0e8e05f26d2c0670ec2027c6e982b9199242d46e690ab1b4a0e94313c0530051027e3cc87390ec203a4097809d013e06ac71590b704ea189c0f685810482380285bc5db0bbe2e1471150b583d60a3c1374f3b9842349c6b38cb31ada354c69b805900f600b420982b903563cea859c16d05ee42c26afc4af027e05246af8c2104aa41ac858c3550d56097c36550af8abe42b635b868ea15733247f38dc684e30abc0f5828704e13d561ff829501223d5416c5087884e421a854c5e306de09b41af50a78f7e207c3de87db0c1e178433986e0a14b0bf41af45018a02187c37050a387fa149a850cee10dc1427e2a6856ea13b1ebc40d44c9899213cc2a1509b869e0c5284cc1190629425e10b8312a12b04641a68314a12713c424150918d363cca847c46309c9423630786e2a1170b1c1c650898bfa1b6a843c3ad07c9421635586cea107181c36d50818ada41fe3e987e087ab180c33843cb879600541ea507d809a41ee1d383cca067174481950798d1615f283bc4fb0a5141d6276845d090941ce17b8364a0e31eb43e8856d0cee11d2837c6930db541b61128318a0d70bdc18c5069826e419e35c84ac890f116c24350658fb6179a1d4c6890af215dc02983a90799418e22d8484a0c31ae409b833aa0bf089477e505d8d2e1b6a82dc27b06c941662ab85f2a0af1a0436d50558d7204dc25f84a6a0a713ec26c50518d2e413e30086daa09b200c360504b89de41260c484e4a08f1f1c3e487ad100a11dc33a86c0a08b074429650438ab6156401442e788ba138a16fc2df05cd410631c8637017e40f42218544a07f18e405f503d83c6076c05f503b82420c6281cc2cf0c8d40de10f8312a06b09ec2fa50338aae15e2818c27b06bd40be17b835ea05b0b24815c1f1050540a6040807f203d409e40287e0a04b1eec811c8050d8140862118443017d407e2a785e6a03b0484242501b88a6136a80cc08108321f3280bc08301aa02fa80ac13f00d5404e06680c30196340a808c39f201f0f7c3cdc79b00d93e460dd80e31f2140362ae85f2a017031420080390e09402627981a29a2f1e6c0354d119a2e1634688500788c6138a7e4c15702793efe15b81ed1f7d328e23184eb0a0e138a0bcc13d092205e221fc7650ed63d643d483dd087e16042c6864f1f92328a77dc2b703da3bea7e5c5ff1f95345606880c51a293e7e38f875b1f3d3ea614381eb1f5114ee29d86da9f3715947cd45a78b42169c34750058ace1a3a801c2511b4d400634a86da9aef35dc0a0814b1bcd35de69481491aed3ffe27a86da9ffb14442a04ffb87620ebc3474ff9902e0f327fbc42107c93fd622d84829fe718dc3764ff180ce02fa7f7c58d00be1c1a7f6c4131a2d3fae03181c3017d3fa635885110de13f9e01684031ee701ac7b9808e9fcb1c6c3d4843e9fc7071409e4fe18c7a1bb27efc75304153f762ab85769fb717f42fbc62b0bed1d8e15b81ed00fe01743b146678cce1b6a7ecc0bd088d14f607084470892199c29e4fd7871a0bf41b24fd58c0a0aa27e9c2c1038e3e4a7e8c0dd00f13f3e1cd83d89f9b014c1e64f5f8386018c7af47018b020f921d1c3a30e013f2e2ab85f88ea315742d941d78ea2075a7e4c6eb1f753d061478f409f8f0a2c77d4fad80d61c4439c8fac9f8b108422346658cca1b6a7e1c3a507993f0601383ce9f7f01a438887611f713ef634886da8f4b1f343d24fbb859e192a7d2c111041e00a2650c40b0822103c2098ca11932328c0e380671f493ee614482709f6f042c39b800a99df17e42ab85650455303e1458cef04aa303a7dac0cb00d201ac0168cb68e9305f43a482749f471c540364811819620427b6c0cb055e0a1c7b64045808a01e23aac1ed055e0a1c01d82710eca1d547d14fb38d621bb27d8c1c31f5f03c409e4fad835603b40974fab8a9a3bb27d4c2af0ede09c27d3c6eb059e0e3207cc02301f20c541154fa5859e02fa7d1c30b04153e863db84d49f3f023400182709f2b1c540354f7f874a0f3a7bac0d901313db60f5803104e23e340354f41806e07ac77dc08d1df33dbc138473d8e7a04ba40bc3ab07521a3a409c04b05420262408c655082610f2407cf5d01f20d92403c6b10a221bb23ffc7550ec91ff63e585268ff7049427a819e85af031401b829505ad0cfe0718446866f0cdc343833e85af01ec16b470580f61c123fcc05d1e81167e033859e8fef010c03c43db80fe3db202fc05f07b51fce066843a85b70acc16d47eb80f63dd23f4c6911df11f9e0428efa8fc7019c7ca406d80b201b2037c05900dd01ae02c806a82fb01f40be423180ba08c2048c07b012109c603f8270811b01ec04643ed81020fb21ecc05f07b10f7e02f83de87bb017c1ee412f80b604ba1f5c08107d5023e03d808e812701ec0494405886e101213ac07f04e90fbe04083ee84e701fc139417f80fa) (ReplayFast.packedGroup 6 0x5c40ad84a9094e1bfc18e8163027e1bec04e82d987fe3dca04fc68d02e21a1c0ad84a7037212a4033842d017e0bdc4348367109902760cb80c3005a06e47d3842d00ce0e8c1ac808b064212ac69d8e151c720ae403587110e321c6c3b087710f520b641c686dd060611bc04e8251013d0b6670a82b901860b0416c8e228df70c7409f817102c61a34343815b094e12a437f809b032e0d6404583210bbb0bdc0dc8fa7085a019c1d1868b095617ec0f08521070a02fc2238e351c2e1dbc71e446f9c2a42d46fc4197805a030c7d6410b8a72111a04dc10b032e026a225c1ed0bbe09d21d1c087058e02fa0cbc13f01da1cf2085c09b03721a340b8868702b6129c37f84a900ce10b40b1816d027e042c1659017032d042e1ab831d03720d647d38067085a04fc08583210e020b040cb432189de0682085c303060a0d5c0dc835900ce10b409f8083202e0ab416083850df635f4015804d00de0c8460d8c4918a6311c6268c4501d207b4239828704de1d9439a810a864310b409f8d75019634f42ed83211a6603a41d1432188963efc1908e12889734d47b68d308643032c03587131e8e03a47df844a80df019c2169017055a016c7088c4b1c0234dc70f807f03da03a403787110ec21bdc13a839d0bb634f4711403d80b6306c6278c4918a6311c62680e9010207b401e8473073a3eda096c0cb00b60c8469c8d411a6a34ec6998033073a01fc0f6806b0e22406409686f68643032c074802f074601a43898f470642384c225c10b08e63862190c0cb01d20e8c0348711005e016c03f81ed1f7e0c8437b8e39073a38ba1d1c02f1c16380c239844b00d50c8603f802f01d2016c2ee85df1c0e38dc034832103da1c4438986f71e8e042c239846f07451c0666f8ce1195a301c6768cdd0ebe3efa0cbc31d03723e9c34580bf06ae0bdc1ac80890bf6065c33dc0e901da32b20cbc0890e7a337c676876f19c5026e18e81b90d1a05c4343815b094e3e9c37f84a900ce10b40b1868b013603bc0cb8cd919920b0405f835705ee1e620cbc6ff0d0e1a340b8815b0952019c253842d02da04fc0dc9017058230d46e7802f0cf603346e6818d1b1203ac0cb804d1b8e11cc037844b8e66042a0cbc539032e1a0436d80990c0a112a37dc04b0d021a3434381f3010606e41828d7c8cf7056c0b686870d1a05c425480670372129c2169017058230d401782c71b720b2c6d682ad027e0d646c4858b81d6137603f81ed00ba01ac3888f4f0dee1c1c1cc870081df06e46938cab0582405a04dc31d0d1a05c4343815b094e1bfc2548067085a058c0b6813f10a20ab416582c70136348c6558d251832032c18e81b91f4e34bc216868105da0dbc0c681971a3e03bc26e86da81df01ac077871289bb00c44098d2081df01fc0f6805d00d61c447a787070b021a942c583270ef21fd407786fb07320f9204dc31d0dfe026a1e9c3a5009a026430383d2874300bc02c806903da1c4438987611e9e3d1c38386a5064e1c347dc807f0bb615445c284dd0bbe364c33d80eb07421bda26ecd8b1bce19ec075846f0215026e0b1815b0d1a05c434384a7095210b40338851058e0b2c15681b91f4e05b409f83590eaa0e1426e809b019630cc6158c311af603ac0f6874890a306e47d3868b06ae0bdc428475586060c141ac82f706ae1a1c346817102b612a403384a7085a058c0b6813f0d1606e442880af055a0b2c1c284dd1afa00ac3aa8dc51866361c6d580eb1b4601a42908711099a1d0c0bf4da38a4614e46df865508263f9403547558d1a1a1c25384a91afa04fc6bd87549afb019c2168029075a35d23aac02b009635f43b2871500d630c43aa8c2e9afb09d413881ed1b4135ee343868d0952129c21685db1a7a35d60f081971f3134f621683ad07e913766028cd9198e331403481ed0e221d8413a85db0bbe333c5c284dd034121460dc9017017e33643ccccc7011217ec667876f8bbe21fc1b388508dff1a340b8868702b6129c254816302da04fc0dc831d014602a406080e301aa03841c686dd0a321bac1ab8359060a0c0c6d286ff0ede32ac6638c0519a233641578f3b0caa104c38887990c4a176c2ef8b85199d1dbe38b80350ede36fc61e8cff85161faa3b7c03500ce1ce46198fe70fd636ec14a83a50c4e368a39cc035055e0a2c39c873f84e61da4392808c8e730a2c2ed8b850e72310c2ef8c3a8e7300d403587130e3e023238bcd2518320abc145802d00d61c443b090b504de34840f682451a451bfe38b873f00f61ce46ab8d3d1afa0abc14581ab01da04bc37f873b08321d6c3b78d748e7301ec67f8d351aba06ac07682b50e7133fe03d82af051633fc60d802d00d61c4438c871b0ec21dc43d490b5217234c41228d3299ff06ac076812f0dfe1cec209840d0eb635ec3b7c2730bb62e1239fccb1198232b465c807f055e06ac076873988261bfa38bc0e90e721c5c67f8cfb19be0ad4209807d03561bfa38bc0e900fe0abc3b781ab025e1bfc39f87171e7630442098c169e7700bc035476f855e301c6728ced005e01ac32a84130e221e64312875f8bb6177c5c28ce28e731ce43af90ab18923154157828b0caa1dbc6fed0b504de31140f68245188d1bfe02d86fe8ebf00d40748c7d0ebe314239cc09d0e711d7e0d5828b02fa1d7c0464739a15638f470b8739056a))) (q (ReplayFast.packedGroup 6 0x16b4120809b1c4a38047108e2b1c5216343288b648137026c04f8e331c7a39042c4865716c9027e04f8e311c76036e2c68f56813f194c2c28b648137383c7048e051c1a19542c18b6480df12a436584ab04ae093404d806f19c2388c7088e011c5637dc15b85df1e8101be03782af056237fa037c09f19be387470b8df51c2a00b4037409f81b600b404f40db99da339c6718cdb0bbe05247b6409f85160234390871d0e2a1d8403590b5029237ea04dccc31b16364c6c38d891b1a360c01682b900df19547aa403d800e0c74346868701220bdc1aa83051f3a024c1ac8357013a0bb40dc836f0982129c25486cb085a3e9c28885070a6609342e784ab071a0f941568015074a424c09281a1007a363c68f8d871b1236140a583a0807b0f5c01e8d3f1a6e0524096403d87ae0504017812d00dd001e18e868d0d0e024417b8355060a3e74049835906ae027434081b9000e00dc6038c2b01aa06540f38c1b09e6130436d848518a6129c25486cb07a6050c283824d095600f2049c1b901c20b040f3838d09821444253403780fa027434586870d1a06e41ab82f7060a00dc0f380c101c603546028c0b1812304402d81ab02160abc7a880a10822104c60a8fa7182d00de1aa817b0372130425386cb095210b47d385110a0e14cc12b85cf095617ec1c683e501520ab400a83a5212604940d08037013603b439e810b0e961da404c8093050a050c60f8c29184a177c139409b986630e461f8c431876306423985df1671024e6538c6918fe327c2ef8270806f30d46458c2101da050c39e400781221a2c34386810d1a06e418e808b006e05ec003835705ee203c1aa84c1094e1b2c2548fa70a0e14cc12d82570baa175c25585fb0db60a8c3044007863a024401b809d0d0e1a340dc81e70146029405480c101c603841c6835705ee0c1418183551f3a001c04f80db012630d4641810b00723d44391808e8127030414582af0126026c13790b50e3a07b43a1810b185e091461840db81460294060831d01520e341aa8007013e036c0158053011e1c743b08743021630d461782af2169042e0d580ed02f9036e05180a501820c74054838d06aa001c04f817b011600a41d284a9095a12f47d3812503421b6415380db1e96308206dc28b12f1027e6198c75035603b40be8f510e46024c0478285052a00ac01a803918ca00a41158c1f18ee0f1c092400781560294051817b0116001c63e83ff080631ec63b83a700520fcc0288320800f02a404f8007055e0adc15c8c6d191a09043758f7c813f0a2c1478c8918ce0ffc2018257190e320c36583a700a612f41e64007818202ac04d826f04e6001c00185db011a1c743a1817f02fa13341f481ab07ee30ea04dc0c1014a028c3b387691ea21c94046802b000200d401c802902fe05f426681ab035e306461c8c41024a0e9425e8f00806f02740dc809b006e079c05180a50182038c070835706b20c141818c4918a2312c1ff840305160abc6278c4d1bfa0e9c3b480290e4a00ac0464037813a1a1c3468036813b06e406d90b303ce130417b835481371a1c346809b006f00dc1ab82f706b2203c1aa84c10951026e0dc81e7018203841ab83591892312c14582af01263dbc6fe40378d0e1a340dc835705ee0d64624880f06aa130425386cb1f4e141c29c825b04ae31542558c511896311415c8c4f018e195401b8f5481231a1c34681b9063a05b40b8816302b6129c254842d00ce1bfc7d383590746026c0458321095602740978c4f1836312462a80350572177c085809f05960b046238c4b03da03141458ef90121042e21683ff02163142097c13f02da05c40b1815b0d1a1a1c25384a90dfe0c740dc8fa706b2026c04583210956027423781b9085a019c1d1831d1f4e14f409790ab184904be85581ab01da04bc39d87930eb6307c61482b90bbe106416c453d885a42ac61283ff0216309a237c1b9085a019c1d18c3b1832310c61980350646042c61e43238832177c15c80c707fe023c38e87610f0e0b661f6800904e90276343868d02e2056c25481b9094e10b403386ff0746058c1ac809b01160c84255816d027e00b4061809d064611bc29e82d9005a372c3f5828f200514f6061802d05b236f2237c0c3005a1a1c34684a9063a129c7d384ab08de37146de84130caa0ffc0358f81087911be061831d0d1a1a1c2538fa709521ce438b43238dfe026c04e81b90d1a05c4343815b094e12a42168067074617740dc86ff0d1a05c4343815b094e12a404e8067085a0e8c34083231b7214f46df432383721bfc34681710d0e056c253831d09520d6404d816301160c8404e846f0b16019c21680bf1f4e0e8c34584ab0bf60bb40e5836f0e020c8c3bd87830e1a1ccc2ef8dcb049236ba399cdd3049236da386c39710fd1c0638086870d1a12a4253842d0d021c346e5853d1bc91c3634085df1ba614f46f64701818600b41488efa8b17030c01681b9085a019c1d1815b02c604fc15682cb058217746938dad0b1636e237dcdc51a5e0e846db45dd818600b409f85dd1f2a1c822eec0c3005a10b4046828b021636fa237c6870d1a05c40ad84a9094e058c1ac808b064217740ad81b90d1a05c434384a706b23e9c6c984a902c6022c19084ab1b16030c016901507fe1c6c04f87a9058220446c4409d8136030c01686870d1a) (q (ReplayFast.packedGroup 6 0x33fa062c06919e239bc016839f082a345c1ec40698d7603146aa80691d11031635d80c51d1a3574034c12f00d103162c689290c1e175c492403581b6052c0778035181232046358c7d18f216341ff8912806b016c04085df182e326c6398c29018a00d4145839f03da03a47c2414b98f632746508c0f193231bc68a843f216d036e07680db184a327c0a18c3a81b703b407780db183e177c61440db8286036a077cc330bbe310a076cd7701da05040a58def0bbe3702076c0ed029234942ef8d2e81db35642ef8d7e800b05c4002815b005a00bc65d81491955001600280db02863014619803501dd00160768c231806307c6148c27183a001420780c5051616341ef8f9f0f21058e12a83192161056e0b6815b0292058a0b6c141029605b20b8c92b1236239c7928f6709ad03ae1f985fa800f1aac0f384c10d9e3e7427980eb0a821264003416d99a603bc6e04163995603bc692415b997603bc6ac412f897204b63da871a821705040a58dce81df0314145873e81db300c60f8c1d018a07b47e340eb83ce1aac26086cb0a72129c23285cf07c9036e6098c71194e31fc64f80c5006a0a2c2ef8efa812730d463a8c8d1842322c6438c830bbe050c239891881230e1428886ed0a8212942128ff0811b06e40f384c10d5613cc04382c7071a144437685411ebe0234047c0670949023635581b903ce0e8c2608511094a01be21786ec807b103c3cd83dc805712341d886ed0b420f92003c6ab0d221a3c25486cb0762167a000c1b9063a0dbc34682ed0d0e02441ab82f706b20c141aa8f9d0126001c01e800103ce13cc26084a709521b2c2168fa70a22141c29c84ab04ae09342e7838d07ca0ab400a8399074a424c09281a1011600ac03780ed02161cf404f874b029235646a88d470ed207b4143826e80df032c29c806f1a5634946978d211a5219542ef8fa880df01f4075806f1aee052c6e08def1b52177c1ed406f805e032c02c806b0df6368c38883a10dee07ac6d0402b80ce00ac066806f1b7203bc6d68dcf005e03ac0a584dc80df03b439e809f029235a2015cdcd013e359a000c07d00b21a3434382f706aa0c147ce809306060d641ab809d0d1606e405180a5015202ac06080e301aa0e340378001011a3e9c28c802b1b9a39cc74c8e81035603b408582b703da1d1c7a880a10e921d7430d87068057036c076810b0e7a027c3a38f5102923d64391802b091a12ac6828e97005a0ffc047402b895212f43648265005635b46b18d4b082616347c540db9b7233246d68dd3005a0adc20983231b9612ac7f78dc8811b01f425384ad0dda12f436482650056068436c84ef0ce212ac2fc86470b020f840148053011a036c6dc8dad1b96374415b81ed081a06bc3fc40db8216027c3a68cb31ac235946b5879d08060e7420684d107d502366818dcd025e359a037c38d0d0e1a34120824d0d9601bc25685a90dd901be34586871f4e01b624685ac80030d540dc80a9071a1b7406a80e3018202ac7ce809300023e9c28c806d011a06ac037408d9b6233446df82b102b501be02c80ed02161cf404f8f5102921c8c046802d00dd023608587470eba3d44076807d1a3233dc67d817103da1c1c050861b0e9101be046828b052a3a2c6ab8e69097a00aa036c12d005a01b40858fa30e8d01b6016806f091a12ac365825700da1c4c38f808f011a0ffc14a8da680df1aec25485b7097a1b24037866f1bc637cc06d8db4825b01640b1816d035604b425584a9097a1b24015826482db05b40b8807d1eb63de43ae87450216331c6628cd9025a1c1c255858d199905b6207841302da12ac6894171855e0ac4678416d881a3fb20b1c1a10db217d41fb812d0216027c3a58cc1196232bc65b87690572112a096ccc7198a336466782af03da104c32a85df04ea18943c0876a813f03ac04f400186aa06e4054838d01aa038c06080ab014a028c7ce80930d76129c25686ed097a1b24132802b03421b642778671095617e4323858107c200a4029812d0002058c66b867b013e32fa0b1c05902da04bc6f88de91b6a370c6f081af08220ac40b1416d9af234b46ad8d73081a06ac1578162825b0164096816d021604bc3a38d571a9e1d74157870682db36c46f58de51b7e377415881af082e058e145900a825f05040cb412d99a219ec65c809f82821cf2015c04f0249000603e805900de027c157802b19aa06bc20887cd1ef21c443a2806d000205f2015c07d00b206ac076810b0e7a1d1c7a881410e2a028403684110056049465e409f80fa33f46638cf1035e104408582b11e9901be32b802d00da1c4438987190e861c7c3c6810b011e02342e18403051615a41e58dba807b001c18e868d0d0e024417b8355060a3e7404986bb06060d641ab868b037200f40f380a90182038c06a838d0dba01bc25384ad0dda12f4364809b013e04bc66e8e09025a3832097c0590562058c0978e3f19d6364470d81b1082201ec7c441638562339470b815b805a0a2c0f6808d1ede09ba097c2b100b2195c0968cc319be33a403f81ed036210443fc87630e621e942c087c1210e14141f48ce2825b195c016806d0e261c6438f878d011e02342e18403051615a41e58e12813f01646708e251c2236247138e0100f600b40d88411056e3e0a04dc5a9048101be1c68fa70a3201bc364848d0cde) (ReplayFast.packedGroup 6 0xee42bd43dd89e212ec83143db8a9e15ba1ecc68b06310f5e34f8f3287a70fa42f043b189660e8e229847687430fa42f3401d8106007400780850ff6066a1cfc45d09d10e7636c819e86b3174436543578b2a1a3a191c35321090c8630282a6805b00b420a901085b3022404385f68583085c15442b78f66202c76f42998a22150a0fec4fb09ad06ce04480851f2d0636041808509e607840cf41718fba206a096c1fd03fe1a3a085c68f03fe0d92076c07f055e1cba06dc05d03d21bda06bc2bb03663d6a049c0d70532026201ac6a10dc500160dc80be800300040dc81e7000a00d40858fb309e606e408580ef06aa024417b836f071a02bc05a80bd05960b041638365031606340c283191f3a080c12a821d041e085c10f802908ca05c4096866b0bfa19bc1fb853f094e1a6406d83cb04e2024c48740db8796036c7b18b3516b62d844838619096a03b4653429b86d22c1206dc90916c6024e06d80ed012504b6096829b05390ab62e08b64853b2b0c1b4898285371a7414a829b0d7e200c3e8909f13920da4585429b8d3a1afc77388030c2a1f4484f89c506d22c1a14ac5bf0b7a2d72096c12d051f2c44145c369139d05c635a855f0b5d04b60b8812d16be16ec5b8412d825a1854143cb1b04eb0da44eb412d9d3a360468e8df319523a3c145814111a9042e1aa809105ee1a5c0dc84f306de13dc28385110a7214dc1c686db015e02d416082c70cde0d940bd818b030a0c647ce8203043a083c10b821f0052119408584a90d061a6435a812d0c1109ce40a880084e3274c0d7c369162d06ae22984d6832f2b240cac369131105fe560816386d226020b0c5c10ae604be77586be825b17ec1f3812f02c6058425a8907121a04b4484416382c62dd20b8c9db02db0da458f41638dca20643dc901b018b031457a41618d82200c40087b91dc2406c3728af702b70da44db414b934e050e1b48ae6825f2cf459b8b3b166a04b62df8faa8217119424f83b10d1d023e031808e806b06e40f3800106aa02442798fa7006a03be2319048812313cc25d808d88b6407201ac1b9059e0e343588fa7000a00041aa82f703ce13cc01a87e711164104061842f0c7a18fc04683191ef604440c5811d02c212b41b284651db600a4132827905d5023634b86db042e087c3044035837213cc34b86db059e0e343588fa7006a18dc330862b0c06181433180c30a820064030806300ca019c07584af050609942568365040611440bd888f08ea1ec43d587d50f6e227c77488ad006f153c2b8403583720b3c1c686b109e61a5c36d8fa7006a181c2ff821f05d6023418c80c30316058431f83651db6099201ac1b909e61a5c36d82cf071a1ac47d383cb006e0d94042817b031606340c283191f3a09541288245042e0244304853f0c7a18ec05f80eb111e176c01a40c3874602fc0428364811b018c0328067016e12b432386890b6500d62298541095e00d423a80c30f561ecc3db880b09b603bc1ff8cf91a023034665808d19e503be459885917021a7c35e40eb910e0efc44940c39d0e32546ee8e771d2a02360a08fbe806b019c22984770f561edc26d808d006a030c6138d67197235c46a7901300660a2c77d4035916600d442c40c387fe0ff465a408d9a9235546588d57183e356c2c4802d018600f201bc1b90bd6182414e829b0632058413280651db618fc1d1400580020d5417b81b90d2e079c2798257063203fc7bd812103160d941368087058e0e3435885110dda423c36d80910c1617ac2578005006e18fc2ce85c9074612b4228888b01d6023401a88bc81d700d445c408d88ee1ec43ed85e30bca153c45640378cbe182c2dc86470bb210bc30384ad08a200dc04680e995c60da44d1408d811a2bc45868b1711ee1a94799408d806a0da44e94037806e023401a80c508ee1ec43ed85e30bca15445c640c586d226d2046c08d15de2bd43528551013a1af2046c4770f621f6c2f185e50aa22b4201bcabb011a00dc5cc8b9d0aa23b7c04ed0270bc502364c68b7916f60b5476f80718cb601a63848808806f17943f088051dbe2cf201acedf000f200c3d68476800b197c2f5860b058e0e341368005006a1764003860711c60da446040358c7e21541d140078b72001c01a8a9d15223ccc55740358aa2178c3f088050d7a29f2003ca770d3a29f2002c2c7071a21744738a93153e2ad41d18f330c7e1a7455640018372079c27986ab09821b2c367808d000a1a34345800105ee0d64182880f04b6173c25384a9210e10b47d385fb07ca00541d29093024a06840458007006a03b4017403586b2027401b8c531856050c60d402f93d60d9c534400791c60d9c46c4005811a1aac0dc81e709e6130436786cb0d76148c1b2808502f6062c0c68189030a3e74048838d017a0b2c16082cf000e12a425284510d12119429c85b701d60fec0b18005005e321461a8c7518da32346108c8b190e16340a185df124500be25284f706de404c01a817100d200bc0388e9b1d06177c74b4071897204b403540699aca35b42ef8d52806b042c6938d5f1ad100160dc81e70a7213dc1c682cf05820b2c15680bd0a460dbc00280db006a404c03880691ce235340748cf480d301a47da81ed0e221d847a7826f0e0e0a2c68840718d7603142ef80711a3600b467f4071897204b403840e9805e)))) (q (q (ReplayFast.packedGroup 6 0x24a62e985789247086c2be491ba04e194a489c21b0afd239e83f856e91c70d9c56448d989622db2460c8030d7922f62e9857e91771a9c37848b9949e186452c48b785921922249c4b1142500ae249802a82f307140bc48b5843a3e9207cc0f101f11a962de86a481af017406b48b381be1fda3b5c6010ed516a630785a88ca31a5432844c983c21322156c5bd05590b6e06782da915b13bc803477d89da1df2270c1c109c10cce358833290d316ec84f409b859a026a42ec3751e4903be27780ee90b3180c81948538bfe41621a2c119068920562f68f0a89b718142fe84db102a02ac04c8823002a0fe240ac6050bfa136c41183f689b7205426d809890a30fdc1fa845d074e1222426c3f707ea0ecc824482584b2097c33744db8026005414180bd07e901fe36c86ed0de61a141ad84e480fb01f4040807f0f6e1f0c81485e7116e19dc26d48238db220860c484e50d1a0d9240ac0a901560a0c01383f4902710dc29348118d0e0d7a3fec8050d7d1df60c4877c80db171c03686ca8ff70bf419c46cf898e1b3a3fcc6730bcd1fae35886ee8f8b004401283ce8f83409c36047b58aae17fc2bc47a98cba01a436140038196000a02fc2f706c1000e001805e8f3b10c40e386eb0a411e6e28c908e8bbf3abc75d85df1d091e661df80368f1b13c424247878f062da43068b6e8f0718543078b628f03243c2df89088eff1ae4250833c857716ec2e08b66852b2d7c14a8b58846307a415d82308efb11742724705818e104c382477b8d1e205c3bcc56100510b160fb82c489c310a427085208ee303dc7ae476f89e61cf2322c0f106563f220f7c1ef0481190e32180bd0c891dae13d82a48d4b1a742a686a50d7d1da622984748ecf1d8c405470f8e1e1b823b0c25b0ec103b6137876901d91d8e3e5852c8e5313d4394476184a215e2035c1a5019201aa3afc6890911075e03380650d6a16ca035c14503ae01aa3aec8090d851d5603380630d121a0c256474f8c2a0dd401a474b8d1a1d1634384ac8e8709cc7b4473d8c0a1b6a39ac6a70d951c7e359871e801b006c00683cc8e53116c24447258aaa15e2391c6890d0612a238ac8b50b6b1ad43aa45b18b6a1a0c2d846f98d4a1b0a364c69b0dc11b1600d800d0c060f3a226c16b0902132a1f5c6af0e450af639483ea8207210c42982071175015e3e58528807b1c543a18715007a1b14364806500c6015c17e833c80af02cc052813f03ce1c5401e86c9089a019c032806300c2015c410872f10aa39347218c591b2e394c207831f019a04ac7258fa71cae0af437c403d8e2a12bc22680b3014a019c03280630e4a04fc0f386ab097a002442a88910e5e222c29487c70f8a1eb47708735019a1cf436687450a32223c1d881410206367c6cc8d950b1200f239ec8a90e7a3c9239ac13f0e5e224443080b3014a079c033806500c601843a58c6318ae31746168589063e1d3c44c400986961cd2001c0090006403a3a7c75d18b51c9639d83530e4a1cea3a6c6a70d991c96412834f0e491d263018576825304ac094874e8e2f041423d471586461c5405980a500c6018400b800d104e42141a781e70e5e366c62f81410d56350c3aa81248e2b0c8c355874c868f1ab41a38716889b1d241a986ab0e2a1b2c05b80b3014a079c2eb844d0e9a1cbc730474d904e1d543a6475d9f4e16d23adc06500c601846388db3028a391a3aac06700c6116c254474d911612cc448474b81660294030813f03a2079c63047498e2a42123a3cc91028e30da38ac7430e9212f424787470e2a1b243a5806700ca006c00683cd0e9a398c72d8e591c8a162444588990e2603aa3a6c13f0e5d1c5605b80a5088e1c523a4c4bd0e923ac43a5c0a5016e111a3a4c74300c202dc05287470e8a111c6524745827e005c006874b0e8a1d223a5c0630e5e36723a4c141028a35123a3c13f016602940f34745869e04923a1c4c5104d1cfe85087c48e7b22a41ba88608e771aac36647398ffa207a39ac6ad0d991cce430873186ce2122397c891104e0744430472586ce208a391c06700ca18c42da472189de1b6a38fc06500c60e0c38ec2fd06811c6e30382250e3341e4189471780ca018c17a833c8e2b018c0308dd5191e0514727471380ce01942f8c5550b6508ce2f785f10b59017e02f82328e231a2434682008e1b07a415e82328e0f07d41f24701885e0f922fdc55d0bf51bfe35986ee8b4311941da868e893f01441e743338a22201c7f484bb07ba0a6424f85411e920ccc22d86950946120c77985a10d1d1bee81e85dc8def1f6c3de46a590061f442b6467b8c62195e35786ec8ca71a7435e465188b6189635c868e8c37117c1e745f78d5a0d2c36745e58a9e15b22e1c1370d72170a2eec4f30a890d161a28f2c8b87118c2719087095916a627d85a90cee19d42f08f430dc116a627d90a70a79167e34d86bc88e319dc23885708b3b1b640cf819d009202622cac7a30fad16362bc857700a641ea2c5c6b9094514fe2a790810bc114f627d84d48a7318342a885e08a6f020c0438607044a0aa2299c6af0ef9141621b83e91d55139e3558f2a89bb022404284ef09cd133635486cc89731304842449f88b6144435884a6893303fc23c42d98bfa0b62239c3bf08df1dfc225c7b308e910fe3d9877e883317e42fd85fd0c95105e30586e287bf) (q (ReplayFast.packedGroup 6 0x4061df8b2a80fb01f42f480ef0aa6040451b8afd19552d76082847695fb1a6c4088c39073220442ee81e11885204665089448bd301f407788110bd121e62ad8b5c8bd30f9c5218a370bd22bf443c8bd295fb291c34d853d09f612c460187bf0f7216e440f87c70dc2323429345e98bd228da52bc879148f0dac4dd4a3793620dac51b4a4394ae0dac4ea4879984a208e1b589d2902303bc03e83e707ee107c2158553102231541b38afc902328dc2f4ca55184a290a2a9cc3f14ad01f603e80ef07f720441fb410788a6154430c86a1190e208c3f088190fba291c371408b86ce2ae203ec0ef07f603bc0458399020201f40834399883e0fda03ec3e707ee0fe421583990cd2296c03e850386ce320a03ec5b90a0601f425784f30a81140e2e684f30a8212bc2f441078202022c07783e707ee0fe4055841f0856009400a8669013216e43a28c47020e0c264ff8948820f13cc2ee81e10a82049425781a10b3e05ec631410181de2e6203ec4530d360d9c2cf9023100620043dd87ad00fa135480d84770a06041c080830902fa1fd47a885530a9e21e40054b9987ee29461728b9894970f9c5288cc1186e32cc5254cc187ce29446608b7986d625fa411c55108a61ee43ef87f52036208c5bc4cc1984a12c42f4c36b0d3625a44d785510c321b0440188010fbe3b842f48b9d0dc609b44aa836f21492946623893f0a7a13ec61287bf14a2207c63d493f927e27d2659c53d09f61efc40f8c7b06ce2c4263dc6190d421b8257dc59f06ce200c6598afa8117022c0778c7b07f1322617787f5209931261df907092d7153c2cf88030fa21f7c2b7828d203d022e04580ef07ce308c4b58c4899070dac4ba496b98fe0d9c1b5896b184a25d263fc36718970dac4b44c49988e27b449f8c2506d2252249fc369127d311e4f983691279308e3a28a5b86ce296a58fcfd71e1d296e1b589768e8b252c1b48a0088132e641fb408b81de10243a2808a948f0dbc176835e8e8b0f9c1fb841f08561d145238a4b86ce2bfa523cc47186e14f43dd87bd0fa61f6c80f836704da31fc56b47458e8a29161b38abe8e8b1a6c2588c231896153c1b38a5b159d022e20480ef170a0f9c1fb83f9017a107c21583b3148e292c5108a3b08a62914045826d095e1d12523ca090d3612c4523854f1846286452dc3bf18aa320a523c4b10d36308c519440981de10241f38b1f148e0d9c5804a47989212c41b38af715b2114c045440981de0f9c5268a3d14b6291c22984b11446022e1df84750f621f543d087db0f32102480f8203011609b4154482384da208a1fdcc7919120fea65fc28306bd32f6355868e904705ec176836480ff1b64411884d085601fa4ffc36913fd32ee1b489f6997309b480f4c8199021f5a14bc3bf052d32de1b489ee996b153434e8f6099671f7c6434cb19eee19c2657c4c50fd10d663558358995b118c2c54cab93a60dac52a4ca785d202fa652c36b12d932861b489fa993f0da449b4c9d86d2250264dc2c906bd32661748f8e992b1ab42eb834b0d99323e35386ec8b2b10242ca8570991b10cc305866898df1a74637482189de2082645c5c518ea16c4121866e9913107c21585d30cd1321e2a886190bc11f961b387a386d6259a14bc7e10fca1f4c3d18799052e1022642c1e10249204620f842b0bae19a23a2c58b0e8a128c1c68810990715b4775859e99031ecc23d4c7f8f320b9410182a498fb0ed42b34c7b876a174c2c64c79876a0e9c63bc5d30aed31d62aa85c50af12e6620f8b9898e711c423a4c71883e0fd2637c5bd0d7d31b61df89ee98d70efc3524c1187061acc37845cb8b963042634c2e50ce1319e17e90ae884f0eb421383f498cb1a341b0467f831219fa491c3a71245318e78a901a8e8b1d141af83630d0e06f42564745837e070c3a2836498c3107c2a04c5d8d621a3a2dbc6b50b6d316e0448edd090612141d381130051315e2e08a1098ab16e4172866e98a702ec1c64c518fc21f4c2f24c4f817604f2626c025002a0492625c36715d931261b38b0a988f0d9c5844c4585de0c32621c36711ed310634d8c389867006c6194c3f86ce2c6261ec465005130ee1b38ade987304147994b1f86ce2c7a61bc36715e930d60bd901a8fdb0b9415547c38f861fb25cec6a306ea1b8a0ecc1d9017d29165258a5b173a2912619c0b707f530a61c18c28986314f427d87bf103e1b82617c4330cb130b62608c2b8d56128a614c6b30de9309e35785b68f831a743e08538984b1a6c2588c23a04a14f260ac5bf182a27164e2881a984316fc3294c1f89622d4a60ec67908ed1ff63fe87e0973b2e7429e4c1b90061b0a60cc36f02f60d82489c5d51225305e3ef87ef0cb1305635086150dc1304e1c0833a98231aa42d64c0f8c1e18645b24bcd8c1e18645e64c0d8766009434886ab095a168417e813c962f183c30c8a4e95fb2bf458b8ae31632300c578453d88a614f2601c4530a7a1a6c6014c0b80520c14604c4670d1d301e229901b1e2e11d2602c4670272419a601cf150d7d2e762a790650f792e66215866c971b1c2c23d4b81896211ea5bdc52d089e1b0a139c2730d812de62a886190bd12d760f8857c8f071e0c5b54b0d8b9215e233fc4e50cfe1b6a573c60f1e6d2ad63ed881d0dc52a7e7718ede93d7089c2be49c5900a3da2495c6150069) (ReplayFast.packedGroup 6 0x7c57e4cd98d361a7c34e8ab099af156c108857c99ab06147814cd3896e2372668c43714050fde1fb8ccf85ee0484666c21f06310fde1fb8cc699970fa465bccb7127133262a8860d0bc5331e49b8cc586d227b2661c369126533062df8a0c995714843aa4c8b816a0a0a4a3c94706d227f2641ca4706c2123e0dc819c87ef0d9c1fb83c9078e123c1838f1b08b61ac4619886118522f1a63cc36106c6021c58f4c4f810a021c1b14c29814602b40f3801c978f2c7c0148b85830a2bf258fc303060a00a2519c085010606821fbc48f07ee14643be450583ce067a1fbcb7909ea123c4bb8a33163e3c6c51a851d07ee11141b3830706aa141258fc4f508b6120c25e84f5091e25dc22d84890236044c5198b79060e0d54358844506ce2c7c282c36b148625a44b2850512e52c7e5c283f7189e12b2523c19d034203540f34a3389ea0bf41c1835f14660a0c2ad8cb294670e0c17e835f10460b24614845b0922120a4ebc2c90ddd208e17e83830d662c041a0473985fa30a41c186b306be2054347448f94b628cc22e84f5031213a43be8429178e120c2478c3315fa1a2c63b82fd095e28d427b8a47163e208c1b58c7913ae258421b860f0d461ce258fcafd0d1631dc34d8c8306d625e44c3860f086e2c7a641c6c110160dac3e589951732149a63bc60318ed291e27a8a330efa11740c484e908522f1c51a8c83148d2f1e1d383f4948f13dc24184af178e1a6c52386c110020dac77089bd190f183c3644c8394661df422e84f5031213a42148c2d07e931e61b5899898671a4c181855b0d1d30ae1f485a8978f0dac4df4a339466296a39cc7390dc12e6621b8b6a9547154430c90a9006928ce5bc8a33154631fa58fc7390d912a8e1b58a4315462bee2d483e912f12a8e1b5898694831adc11f85550b9216ba383c55b0aaa1c1a51fc0711ed128d622d84bd090528ce27a89778c0641ba4a1c0b9038e3c3a48dc36712ed1b4626285cf0da1041e17e838306bd01f603e8a0f18f20fdc083807d148523863528bb8889f182c335407d923601f422783f907662e14470491b80fa1174227842711c312f4615444f889e284c227807d0d2a13d436d86050a051ff65518af506ea2f1a2f4c4fb10b9136e35b85610d1d113e63c83f709b631e41fc83a70766009c1fb841f017602f403e869501122bec3fe8c7907f20e9c1da83b3002a009c1fb842b18662e1403e83e7089e13d462d8489095e046c50a891b0bd21a6c4fc8a41146a238446fc4fb03a2320a227c9430ffa31e41fc83a7076a0ecc00a8027186601f427a8c5b091212bc08d8b1f173228cc4fb8a3f11be13ec0e88529089e32aa5ccc60518ed2c7e3028c771499250e3fe8c7907f20ed41d98015004e0fdc21580bb017a30cc5c2807d0d2a0f9c6168283147a13d462d84af0e8a246c5cc894296030b141af4afd86ca0d8416382828ffb31e41fb84db18f20fe41d383b3004e0fdc20f80bb017a01f434a80890ffa2bee27885450912062c36d860505062c7a3fecc7907f20ed41d98015004e0fdc21580bb017a30cc5c2807d07ce2bec27a8c5b095e0d9c565869b0ffa413434a87df203e09b45cc8ac295f731e41fc83a7076a005401383f70856107c6198b8500fa0f9c27a8c5b095e0d9c660860515f633041d383b507ce2c0434d86c1100620143ef8c87076a0f9c6458aed16062bf460c4c8b8c0a322c5614b018c0a31dc5854afb96022be464585770b722bea660cc2d194932ee1b5896299670bf43284cab8d361b04650c4af1fe93236345835e99073dac3604c798efa01f2633ceeb0d79318e276845d090641d41d3849e98ab156c10885789887180c2aa85c50aed30fe35a868e986f12bc2424c1989f61eec40d905318323cba616c60318f121e630c8c871e8600d2408c879050501f6077807d102230b41fb836b020e259a616c367102130361c6835e8ffb1a6c2de87fd190d04be09785e48bd31ad42f44a518c16201a48dcc870b7a246a51bc3691275204603e8a048b97321c7a18c7a8897112c3eb45538766154a03ec07d01de0fdc26dc6b11fe50fee1b388c2820f1814528407d81de2e141fc83b3020e30b403e80ef07ee107c36c81070a8a18141fc80150c06009426d83e707f620442a084af181a078451b8125034205ec60383bf0b9530361b38b0487f70fec077807d0db2181426d810707ee107c2a28541095e0fe400a802507ce30340f08125034205ec1b58c7f180e0efc1b38964981b0fec03e86050c06295e1b5836712d90fee1f380ef00fa18141fb83f9017a009c141841f0db2041c26d86030a8a0fec36a83b3017628f42a78015004a311c52b81e108a6319c1848125071a1a6c0d0835f02f60bb4788901a947b32ec4a043fb87ee107c2a084af07ce296c5118a4d129628f41df83fa820f01f430281071497283c521c36b1309172e1b58994820f03bc03e83f9076a0fdc2158b851486172c30280bd004e0a0c1f38a4b14ae31fc083896f86d60d9c4b74bd386ce25a252bcc47020e250e4fc83691285292e3028c22948703bc03e860507ce292c5218a3714ae283a525c0ef00fa18141fb842b07f202f461180bb0daa009c14183b507662e145258b9998ce0e341af8afd8d0e17a62e685ac87f7114c23a82970f62407c3ea828d0f3101f607783fb00f9154e60684c50945))) (q (q (ReplayFast.packedGroup 6 0x32ec4f64873828621ca4d3c1891905255e07f847a90e70d3c439874c91e70fa41df8769180e1ec40bd87db19720d92476c817079d21ce17b8691069e175c18983150c123c0c0c886da8f471e8c4f8481192ca0dac4f747f9869e1d323e0c34f1df91e8600980231a851e6e0ce819f009204923b3cf751f22067a203cb15086e2b4a0a1ccff02860624277879b05ee062402f8365058e2bf40778d2519ba0e321fbc43720890f7e77286c08287050c67f43d78176111a0a1c14312ee0fdc17b83d7032233321ebc6031021050e0a18cfe80db155403643478c1613dc6474143868e0fdc6ab834715d6050c1a382f7043e3bf418c8343069a03fc1ef836912ae0f5c46643df94ca0f5c479434782860fdc1ef876701d20d1c20382f70f42087c77e831906860d3407f895d07ae23423d0c2f706d2087c77e831906860d3407f8a6907ae23da3b3c9d106d22c521efc14307ee0d1c4d383df1a9a101e6ac84b105ee352421b821f1dfa0c641a1834d01fe411c296840706d2074446544078962007c349887314c623c46758eef10061eb423b845118b90f7e4d3814307ee101c6ad82f71a92007c1fb83e9086e087c77e8343069a0f7c1b48953119212dc0e887671ddd0f7e4368a6111de33ac25b8eef0f82200c570879f0b920f7c2024407934e050c17b84070f42087c77e831906860d3407f895107ae231a3d0c4b108a60bdc1f4821f063203fc23b87b10f561ecc3d087b71016101467d86c3077205ec2dc8d2c880f050c258845305ee101c10f8efd06320d0c1a680ff08ee0da43d98a5f11da202c7774407828612c422989a705ee0fa421b821f063203fc23b87b10f661e843ed880b080e1b0414887f8934f35841fb89a5134e265c1b48ad4934f050c25882f7139e269c469821f1dfa0c641a180ff07ae257a4d3c2f702320d1418c89a712bd273e0a182f7139e087c77e8319068603fc79983690d3e29aa4e7c14309620bdc1b488f902320d1418c8a6b134f3c0c34f817b20461eec67d414382860bdc61a88d88287050c67880c48287050c678827082870bdc1fb89cf028630d44d34143939e0bdc1fb8c350285273e17b89cf19fa35b484a88d49adb0d444624cfd939e33c467e4d6786de09b48174cfd85ee0da484a88fa939f359c17b8d49003e12cc6788d6b12ea266442181d107d210dc675852d0f8e1eb43ef8cfd0a72273a6b5c369159135a62328c5c9acf33c41434d658d6e08fc1a187fa99fb1a4c67e4d5f8d3e03fc7994d5d81fe0d0c18a4d5585ee425267ec6b50d1e1144233846508ee085407f831899e30bdc61ac34f206d300e232868e97330f9c61a49bf89f61a6c25890230f76206c0fe8f2f02f60dbc02f4347868e352a46cc9bf06d22bfa1a3c3f719c22e642dc834719fe0bdc6018d6516de236467888030b3e2db2601cd4717320d1c6018d5299e3114c3d687b908ea11dc0fe83b901fe05ec67e4cc793320da456b4c03998e13ec2dc83e91aba300c2e585c516cd2e661fb8b9919c12b8e1b48ae299c32aec612c36912f52e661fb834719fe0bdc670817b1732180c61288d91aca114c67887ab0f6e07f46a94cf185ee352400f8475077215dc44f8cea984b351c1fb834719fe0bdc6a48ce1030a2e640bd801f1aa6180c27d81fd0f761efc402881f18f60ea46128b2f165212c476f8cf114d930961f48d55184a2d9a5ccc2f719c205ec6af8b991acb2bc46b1c36913612e666a988d909f607f43dc87c70a4e2e645954d5f9abe351a6aac5550d261ad40eb868f08ca35526b0caf306d226ca6afcd531aba0fa46634d5d8b5230945b843478baa0d1a6adc98d06d22b326accacf06d2263a663c97906d22ae21a3ccf3068e331a6abc99f06d22b72575c9ab06d22baa6a5cabf19570da44bf434785ee35241fb8ce10302061400f8cab1a96355400c8347191535561e682150af5354e56583691315352e2328d4a99170bdc00f8029191602d41c6902e9aa31edc67d4d4f96320da44ea4d4d95b60da44ce4d4b8d261aac655868e9a93047411483189a8f25f41b48abc9a8b0d3c3664d43824a03526a0c437130d34fe79087689a7b10dc5634d3b81aa34e602681a09a6f0d4c3664ce199c22bf47818013004e0f342bd4d358c1e2e72699cffb0b6534c669780a703721672697c36521160d8216ac2d50cb534b6670857a9a5718345e74d298c1e1a8c3704d27871a3c3a692c4630d7230ca691c42907e920461b28361058e2042690c4f701dd28fe30782d5147d347e13685e29a370da44ee47458e8a30ac65b4d1986d227c268bc137104534561a48f308ecb07ac37e876504dd344e2aa857a9a23180c63a4d058c0615fa681c69f0e171c2c3b44d019e121b0267fccf3198d33f66708f0315fa15f400986d901ab06740d080d5013133ee2298ee899f310dc67bc60f0cb12046408828319eb004c01383cc8937126c4114cf386d60d9c4b1449b8d660e0c17e8c110dfe205424d868e808f011c1324cf18d26155485641fd88a607f2676c5d3044215fa675c55b0ab22f1a674c51901dd338e671890e813b027435f4ce78a060c2251bc7e5146e27c2672c69f0d3a2a42671c4b316a932ae0c28181031202142ad855903ea32ac5e34ce18d16156c57e4cdf8d3a294a249ca090926281266ec0ad1285336e58f835e9917322c5e3401f810a) (ReplayFast.packedGroup 6 0x4a4817805f0522036c136817b09621ac41498453000e07b42de88031dbe2f544af853312b50a4e4d985330dde26bc193898e81b733a4817826d09620bdc2e0800712d226c406d8d171046232c09381d10d86200c40587d10e820f6c3e0814e81b7153c41c883d12d21704258895501b61a7c76f837106e60e3c401812f0f521f7c1df83bd087210d415e85e685230da41468129205e1a5c674829109360a4a148c291205e09b425882f719d21ac41a888f3000e16f45688533158d0d4657985330dde2bbc56783278c1616f41df883485230da42e0800719d20a44578400780be05ec81784b108a6001c10181f105060b2437984f703561eec3e990230ce615ba148c5c100be05ec473860b0de613dc14884530356001c3dd820319f50a466748abc825312c4674838302520a444d8832592ba3b7c40189950f5a0d42148cce907060c941b784b105ee1ac406d85b90b7a0c9c479899712a2264c34f86310cf6408c14884f70f7605ec0d5432799d225f2192c38306de33a42e0898501b712c406d8453000e080c19342978faa1d7206dc4b1060e255441e869f1dbe2e14400812f04061ddc1de83c1000e19e422b832501b607a47ef4129870633a40948369052712c4104caf114d21a7c56983bf0e1504a61b4838309620bdc67481290412114c479800704062e1434f8a5e8413298c34f86bd159e3124401412982520e0c25882f719d21ac42dc85bd157a23cc1048ad1052205ec563867b14be13dc34f902503550a4617b869702160d9434482c50b5d082617b8ce9157a23cc56a863115a104a61c18ce902520da456241298b820dbc25883690252114c0038203170a081634f8a5c800f12c417b831901fe001c36141298b8212c417b836911ce184c308887510e2298c34f86bd170a200c40488010406082410282930f5a41c438487771dfa0c6432e834d077a03fc21c88f108ee04a478e428d85ee33a40ad828d13a626d44cc83bf1ab6235408c831904063c0c01b817b1aa21f3a146c15b035e33a41b4854f15ea2b5c1f483bf052e179c146829081db03b451b48e791ce1fbc3e887df07b60a342f147a386d21e8a41acc510bc503b664486b102b6301c076432796021b0a076c2f719d21ac4076805f205e05ec1368327134626744b38953212a23240e88eef096e200c40587df03da1f2c80f84cf0a510c9e69f8ae319d20da417b902f04da2b6c15788030fbe32ec80f42af9dde34aa0f6c7b90fbe135c2f184f70c161bd2076c2f719d20dbc6a68ceb134620d44b389530a9e1a7c84a88c903a23bbc25b89f51002202c40687770f961e142968529072e13e406882af0cf20c9c192812b099e179c0f680ec855f1a7c4b3854f106a074477784b713ea200c405880d0fea1f2c3c282f10a5a14a41cb84fd09f20344076901f07d22632076c2af01d9195606886551a8b0ad479e4d3f86d22982695d09511dd33ae1b48aba99770fa45664c8982b6052a603c38317ab0d0c3fd4bcd8d3e32225c2c6bd16033bac1ed4afb8fa21eb41ed87c108ed2be60ad88d895d70da44b04a358c121b6a500c36912b927ee4778369119127d63f088051dde052a4dcc3bf165924fe1df8b2491fb3e843e748f793720da457c46f787d21bda0adc15b1a9516561b48abe85230a442ca47fb85fa2c043fd48d780462e12469cb7913e923465bc893e919f02247c3487383ce1e6a3e4cbcd1a562f523a2c45905e61fd22e5c7d30f91101e25e906286a30efc3b4415b828605fc0ad8a6b02b6273a191c4c50645056e0ad887305ee0d4420388d11e461d1427d88d711ee242c1f485cb06d2233c46988c91e2612bc47948f785ee0da44c28d5b12f5235e1b489788e8b1aac1a8874512223c8c17b836911fa27523a2c745172d23462038a351a591f5e23d87990f8303fc3d9c2030631101e1a8815b080e3c8c56282f70f662aec67588f28f671aac56a87458bae3512203ca3506a22b3c5788f2315b60efc20387c1006d101e47884b3077e0bdc3eb87b3197611ea0adc873146a056c20388d106d235641b3874491a321cc51a815b180e101e5008aeb11ee27ec1b5874482b721cc51a8351080e3c8c0ad8d2d06d225ec57d899511a210dc1df81d1096635b4295415b9e460d4417b815b06d2266c4ea88d711fb356c4d4440786a20bdc79188fd080e2af247bc965185625c2203c4fb0c9e2aec6b08ad311ee101c1df84b31a7d35b678f87689ac316a41f48ab891fb2b6457b8b1911fa2ba46adc4b311e5250652b89409ab3290c4a24d438fde206432d838f0dcd34b61b4897c93f70dac4fd48e78a9e196c144829311ce178a3e0c2030f81251e1b3894692e725cc4fe4a5b86d627ca500ca5b14011cfe39f8528949b0d9c5264d2585ee312a67ec19d148e02e40dc8f0e956b2ad42f1c54f0bc528d64398691031213bc35581b301de118c28d851709d2042c21383f505ee0bf41828015074e349c06a8a350152049404c84c5033e05560aa84a88217042c57e497386d625ca67dc7d307b533c61b489a099d712cc4754cdd95da0da44d64ccd8b721fe237bd01b0dee178265dc0ff213532e65058ca586ce2b021cfc4f503120e7a64ecf1b0fc921ce4398cfe9897312c1b38c9c989732944fb474d86a61d3261ac3691385301e1b48b1586ce24f2575cc4b13e529ae1b38c9e939f)) (q (ReplayFast.packedGroup 6 0x236c777880310161f7c3fa87cb08b209c429484350a4e073c0e684d302fa178480f8f5108260ae405042718a9e1a1c184400b806e05540ad82fd05ee001c005828d04e2246c27d835109621f921a8c36701da0d42146c36b0017001c01b815502b60bf417b828d1296002c49d428d806e055417b800702b60bb4146845d0962346222ec54f18461a6c1b489f108a631b4237415585ee11740aa415b806e0bdc0ad8ce688bb0bdc78d8c2909ea0bf43be818919d2146c67e8d27023e02a40f38099033d0fee35a868f040b157c3bc410b8efa146434a845d0312042c35c812883ff06241b040379a96081401b84b1096e135c1b581fe877b17044e28c86855f1ad43bd41ff993a0fea01bc0371486135a01bc4d7055e081401b83670d360dac36088050b2a306201bc03718460ef422d869509ae0abc10286b103fe042c0bd836b0a060dac2a7869f179a0d9c36088030f721f7c28b84d90b2b0fa44b245178d62153c184c4f7099e0c242f0450386ce2532280c93b1e3622fa26bc037126e00dc66244359e36236c4ee8eef10061ee466584d88613182c37642738d3609ca005c93500160dd44994297852e15ba157c037055e06bc63f42af835e281a0ffc71f0ca2116c27a86950d72007c08388230a021ce40ff8491023e120c40b8bc68253062409480ee84e30a345e9420582b600dc281815b061107b60f689b482db0e0c35987fa8253146c6974037806e04a41de8435055d00de0b6812106323c0c0c0817b04060c5427a88d7040a1b7434d803709f609c421ec20f043a0d0c645427188be122424283b9095e1b0440187d10f7215c433b84d6806f05b4102869b0dba048418c8f0303120604101831509ea1a5c46b82710d82200c3e8820f043a0d0c645845f09120ee440b80370d6a2382102c121062a0c640b684f511ae007c1a18205113e126c6a742058406081422d9063091212bc1dc80370faa2024360869f129d0816101845b20c6122425783b9006e1f5440486c106d20812138c4af20c505b60b686dd02b6048418c8f03030205ec101831509ea235c21e84fb041e08741a18c8b08be12241dc8cc704e200dc1f487cf0f6e1362280c4f51046116c83184910e7105b6090831909ea235c00f815b02da276c421849a82db048418c815b09ea235c00f8501093605b2280c3691105126e10e820f0d2e10e476e84890d62205a21ec15b02420c647818189018910e6107821d005110d625881ab137e351a0d5c69b03120d84781836f063203fc360880310021eb4770847703563cba1e0cf0303160c52157c0e9035e04a41de82af068a0f0425b89fa87831a6c1e08b8504060c9a1e0c3450d3616f41e08369133a237c46443c18d2e007c4368ae106860c4c18a837111690abe15784b71a560da484a88c8855f353427d8351055e25ac1b48cba86a3259c4a98a9f10b90abe84a8d4d1a7e13ec2e0869b06d20abc437886b11de200440588051dc21f2c60c8f2f0a0214a429383e906f60df41a843bd800e354a094c14302b604a408442f385de1a8c3ee41af83122bf40c4802709de03bc23181658a2e0fd4274412982b606bc179812882ab13bc0c480070d1a1a1c17e8305209613a40d985170a36349c054887307ea109c00a80d50132067c0b2815485e7056c0d782f2865f1ae468a42f38a0627fa0d7c15b035e236215ec3bf19021e620d7cc8905ee056c00382bd068a06bc4e988d505e626d46ad8998835f056c179816d035e0da4197437188ca42ba197c34505ee056c442888115ea23ec27d84b31ab60cbc02f902f02f609b40fe87bd0f721f6c3e383710bc50cbe17b815b15ea0d1447d8d5b096613ec440888506de0cbc0bd81fd0f7e1ee440f87c70dce0dc629485270c1e188430f81cd06a3073c3d2432f85ee3c0c193c3431df90bce17b86970312017c7818efd065e118c08542bd85ee3224003815b057a0c9c4ed89b512ea258427d837510ba0bcc40c817b0f5a3c0c18c80ff02320ec446a432782b635aa179c4fb03fa3d9c79242bd85ee007c0c48d2f128603ba0d5c4f708a2412a003c00703560a4e0a188f683570a4c003814305e20bcc4a08143057a0bdc25889591dbe200c3d687b919d226b4229847701fe1ac418a83191e0605ec0d584f706e213dc41f832685e70a4c0a1800705e20bcc1b4835086e70d9c4f3435186d627da179c36902860af417b84b114ce1a7c6748aed20461eec1798f0302f606ac27b86b106a20dc6817902d0de90d4617b84b114ce1a7c22990230f760bcc781817b035613dc43d86c110061eb423b80ff062a0c9e1a682f711ae007c34b8f5d041e08745e384651ff612b2179c2f7063203fc08c8f3311e90bc66788ade857b0e0c3598bd48527001c148c14302b604264e383691611001e00388d10212001c14989bb19d226ac17b8291132223cc25a909511990a4e00385948523001c6ab4109800e2be2076c97112d225342a784531799002e258893d128a20ac41489351266114c2a7869f1dbe200c405880d0f5a1fd43e587850ed211dc17882f3077e0ef41e086fd00161e9c39b810903a20e5c294852d09fa13e4068843d05a63d6a003c0ed000e33fa146c36914b507b61b58a3a8253140c4a440db8c6219ec3358fd30cd1001e674828d02520a4406d81ed1362274429989cb0b7a001a0f6cce9051a) (ReplayFast.packedGroup 6 0x1bce195868e8dcf02a4055864c8cff10942234677860200a2310c423088d187e326866e8c23184448084b71665184625a84b112090f7e34d83de8c130d9c50a45e98d361c3a1ccc399148d179e6718b3c8b3b1ae423383010d1d165627a8edd0052044c24245178d723cc2281c137066d140608c831a89fb41a426544f99592134e55d84b1157d126e0f0854688e73a7c74883931ca111be57a84fb15fd0f062798fbc83bf02ac05d81e683b3077c0ec4399837606721c7c4ef09c50c9635f8f6919bd0c164e286c886070dd479b429b8c020a6c157c6930e410a6e13d85570c0217e42fa842b12460fca138c601040f13cc36d41ed87820c4a0d5c38f1dcd05664bd84b51189042e59c84b51215040e35a85ae81db0da4417402da05640ba00ac02d002a001c279868d0206121408f82fd0236120c1828687079e0e9401bc4a91fc6128a016c103002a06ac1388103002a1a540038159021603b435d803709e60f7422d8f1b023e076c24183551ca215241dc83cf0732199c7788f750d4a0e947568e911922343475480cf005906ae34a800709e60f7422d86b9023e23b42414159802a1a5400384f31469040e00a84bb000d03b601b8015000e13cc076829b055e1a34343830305fa121408d811f02b208ac1aa8e6b020606ac62d8ead05da07b44e9820714a907b61f481ec85db062427442af806e005434a800707ba047c27980ed08b6120c67386ab11d90a6e01b829b19cd076e0ed818b1a5d0a6e00384f30c123ef2148c0a9014e0e32146c1e10a9109c600384f306660052104c3b7163d06ae4cc82071441030e2208443018503b601b8015000e131c67340e98a9e1782062c269008a098a01bc015003f0244003401999b21af200ac01905ee292c00f854f00320bf417b82ed018a005401b83670a9e00dc65b83bf06d224f449984530d3e11ba01bc03706d603b201bc9f313ba27bc229869f08e5005600384f30d021b6c34682af0029007e14d8019818a00dc00c80e91496007c4ea89950d360efc0d5870b1361007e1b48b1915a61a6c1df81ab0e162bc200cc03709a60314670801f003208241388b1511e60d9c49c427186d208264b180c509a600dc67084f9003f001c27986970db6007c1048271068a0da414688f31336126c463428d936e263c34d86c110061f44148879884e30da413888f312f109c64c7828d12a9007e003869709e61b6c46b801f04120c9455e88f315b2219c34d90230fc2206c1a18aa306262b441388438864b14045318acf051b1a7c1df86c110061f443d687d68033062400c828d1a5d09c62af86b7047e1734699420983123c0c1b08271062500de26980c504120c94525843d041206bc01b801f000e153c27e850308a623cc1b48cb7179a20b428b4503800e0da441d851689fb10f401b84fd01da24d227ec037157a23cc1b58cb6864b134c0d7801f000e0c9441b8516864b031426987a3041300dc003801f087a082461284fd1ac60da419244fd835e140c22988f306d225444198edf10062bec2de84fd1325140e0d78369131e20ec1df86a5135e13f633d85330b9a13f41c2902089fb19ec31884fd0a65082621e80371576140c10445178a221ac40aa4503806e2af4280c8f3157113f628a866f070a329a269c4d314d6134c4e744f986d627b226bc94712e5134e00384f30d2e28d2267c4390625126e6ae909088bb183c038859e8523080c148445987721a9221ec007086b0e0c7f44351877e2cba163c5110cf5031606282c705ee339a184c4c303c20a62163c687000e13cc7de86090982056200ac2fd05ee0c14346800709e6062482584e90a1a14240448d2707ea02a400a859d190a0352013c511004e3fa2157c50b20950a6e17b8a3682d70d9c51740c582d62db414d816b000e0a4c06288f3198d0a6e0b58b3c8527141c077416b800e13cc7de84c10d5618240acc5d70d9500060f08000804f13cc26084b90992150c0f180008033001c279818915fa004c06a836106ca0b1c16280270032007c3d080ef03c214243b3854907ea05640b584e90d0a0cf2148c34306250a3600384f30176143442688ac84e30d0c69841af870e06041b0417d877e2c8a0adc3850c721bba0aac4f320821bb20a1c82f01430da4430407f870a275c1af4037800e13cc28588ad00fe19fa005c4f50909001e00582930016050c003829b1385001e00581431a4a002c0a18c4b0142048418a83430142048418c845b09ea1224029801f1e3633f40c09063095e0c54085869511ae001c01b800b028610f400d8817055e1a643608803100233743ef8ee102aa0da44ac85e9139105565858aa31605028600380370016050c0d78c4b014233741b489a1137e2722050cadf161626fc5764007800e050c0058d24800f050c0058a570016050c51e88d7003e001c005814302420c6409084f51126126a01bc291001700dc0058b78806f002c01b82f71411002e0058a43001600dc17b8a0e8017056c01b8155001633cc17e82f702fa02846238cc5126a252c499837509f609ca050c46d0a9e0bf417b82ed014224d449e882b105224cc2808edf0d3e0744401880b101a1f7c3fa87cb0f0a14a429684f709fa13e426785e10c161bcc1b78655072d028617b80a1188d05f678d8cd281430bf417b8d1b1e36153c17e82f705da1a7c1b48845108e))))) (q (q (q (ReplayFast.packedGroup 6 0x22742aa87bd06d620c24b9c083010e3f524b5c2e50cd517ee04480870bf500764b2801c86430b94057c083010e0c8200ec8a70b7232bc00e40ad815e02b4043808512d60e341b1401d803a16e405680a30d96079a4b8c5b9001125ae17e87e6883302c40578089010e10624b4c45b097612a24b2c087010a41ca4b0c2170a0125763028fbc92b7319c2f249518c0e41ba4a5c08701123f2a4a4c607079227aa4a3c217054925162a086d90cd1250e1df85e492833d94376493d896a23723e0ca050f1f0d9c55d478b8f1e1e2a0eec6d703ba144c2a1467d8cfa1b543e0493b80fa138a49cc637100d24de28e8ff2926b0fa45fe48e186922382499c4b5121a17044834929966a170459d49238d221a5c1aa8bf891fb1adc1a048858bfa18ac33488fd0cd502762a8860d0b7e027229cc60d110a14e248dc0950555244e34a8ffe921741c4460401380263f023dec21b0c0e15e2036c06d191d04d609a80288b8b18c42e286030f7a19a23ccc6b10a3e1bc20e0c1c10f310e4e357863b0b5d0b5e1c982b305ad241622d86b9026e12a247ecc8f1fa63c62069c4fb0d91010602080d291eb012c7ba48f388b64152478c4b11a0523be229854f077e15b41f488fc91db0f7427884bb11cf014424148e1826e05d23d4c55d0f51237e27a848891b318a480648d78f2e24c2323c6430c8e10c437848d58ba61ed2466c23f04c516162a080e30a85160e2c28e7b0b0639f22c2c5890b0a3b223a8c6490ea2192a034c0690cb91d1e1678648829b1d1c0a681451bad199e2118666919713c480046678cce039422440a7814e02ec22445278c020f020dbca47036e067220ec41d0826149a43ac5ff10e90ca62aa8b0c80bb016c02e832884c33ce413045098a1231842714177826e05da28bc8c90cee145a464c55f07c216ca272c1211e590ed634484e509d20ed4691417182e21b92463c4ef1f79146635886ed0a32231621483f2916f183c09780e9110b0ff432c48838aba16ba3cbc92b0f2e21a2068c0d108223cfa41fc54f0faa1f6c41f856e9103305c2f042b186ce124a001c2b1000509fe3e887ad0ae60c2c23c427784fe09dc003487b881e3f3a43cc5ef116d21d62ab85f490e718ac33548718c5617d2436ce75063e3a7a433c4f70a5120ee1b7883a909b157441b4845831231923d2c8450681074e20981d30f4908be1178590908f13bc4d3484586de09ca421c0b7016a1804302864680d301a435f40c9819603241cb483f8bc6080c13682a4907b18ac429483b80ce019403186b700ee1a2c1a0475f8c0e1d7c2be4839906e09ec64648378c0240d2365c6ab0d951ea62fe87a885db13bc17648358c0633b2419c607122520a6303882880db1aa4036482d840e001a365c4c10d9520ae10b82aa9047130c14c47bd8cf618c429985c51fa619aa3bdc05107991d7610185728e6f180c49446378c6e40fa199c4f106651c1e27d8f248deb0134028819a889b02a4055864880371a4c30185d300363bd410f871f0af20d341a186890d161a0c2ac82071a920c6422681110e0e00da282c085010614121c8c693040d0cee09c84a9071e129a15fc33b048a0d0209ac6770e6d04c658f8029021a061423381308037180c2e986930036086c1728c750af2155c09a40d381a60262129c559078e15da0fac57f0af215641e641c98c060f24676415d8d161a0c19d4135840e1dea04fc4ef1045024e229847880ef1adc2d9401b8c061a4c7ff801a80432c7c0ae401b8c06174c3498207000e155c2bc82210aee16342fc801b0dea024c338401b8d26180c10380070aae174c2c685f910a60b24316860b0aee15e4110875d0db6081c00385f9079a0e9400d8f050042049409a84cb1db60d5403b82150ce2037c134407785d2094c15f8181033606ec0db81f51bae35bc648809f1c59008610380070bf20f3400d802103b20e4403b813585fa1f5a03bcedb026a085403b8268826b0ba412982bf03020724257813502ed07266118ce70bd20f7c27b836f026a07221c8c4ef040e0d24128867108660ee461183910ecf124c1b384f88723339c79483df1006200440587ad1dc21f2c3de8b9d0ece0e4429647bd93da0dac3de411b89ea28cc08d8c2882bb13d476e815d005120a62ad82130af104960288124904706cc0b28028903706e40cd48058052061463c43b788ca0eda098c13101f91f9617e85168fbb0f5c290470580721c123ebc6b9180508a65138769146105e611481788f8318bc2fa47bf87d221e23dec9670ed225a23d4c6290be91e8e35a8c0880ab045c02a4505814602b4282477981121de23d0c52109c21e660e383608dbf3b3476786df1d791896231862489fb13f42c543d7814e0f5a3bdc2150dce19aa0dec2f7062903de0de80f702791de61d380288ecf2a343b48a9887670ecc1f942098d1a1a2c104442d859e19321c7c42d07c907d625784a4830f3fdc380866e82cb13bc235818702ca13bc1c784e507ea061c0fa4183830613920aec5950226061407e819d02ba320a3aec62910a519fe5378a73096229f210ac6710cfe19aa0bcc21505f205e239cc6b70cee1a3a0bcc111062905ce0bc817281f70cf407d868e8e6f1ae4604471f8af21a2c189470f8af21a2c2ac855b06321c2e08880288dfb1da44d542f985f20bec014467785fe19da37ac04d1ee9) (q (ReplayFast.packedGroup 6 0x302a1c5c38b0f312b46358815b0fd619a433586ed070e3e4a00bc025002e264c45a8326946b28d44c444df89be10a41d947d78d7212a4391868d026b1f5c09a45a997962f945f18bdf0b522eda418c68f08d711ac23480288fff1bc42a188310a810b4e2ea800884df183434e854f0b821a94137809d8d3a0272137ceed00e200fc0f582d304161ffc137442b8c4e10ac41b403d85a200f254fc3f1163d298e5638a5b86ce284252bc27b1ee11f263e48bd094ab3bdc08145e187fa1782521cedf1dc62e7251ecc21204e332251dc07d05cd25ae4b58ef6946b12c44bf49d7852a176475b49d5963e34ba146c6d9051911864eb89d488bf1a3422f8461087240ea519c6870d1616ba518c21b0e4d1b9635084fb0dc9288646e8a09096628124ffc6b1074a01bc1f249fb8b9a036a4fbc0db1419159633b80290aca19424fac2030e4d144e289853093cf020c15140fd827203f24b5c38f0e45258622d9092926f315c50949058aae141e2ea87bc8047141c0118448917b086c45e406f8a3a01ba476c367141d20c607189e68ebb175c4b545098d2a20c2011c4eb0a1100460118010823725d408d40158ad2005206dc0db0a651b46291875c86a70d4c36845ad8d6a16b2464c34d12c10e4e2ae839283bb130c0ee44bf897e241243cc6b5119121c6215887889db17f443842e789da0b9a46cc5ff1fb9203e35889368f4317f446c477188b623b232ac4f3208117be21487a081f70c0407d4413882619522a9c3ad0aa505963b8880e802300440b2400183c600020f6c2f703d904a6674812881b70fac06d44db89ea316a07cc01101f10bfe17f84da875f0e941d784888a6b14d4134404f809e3c9a0b3c16711650b2616485ef2055131e27884c70a811ece08f8113040915ce3d9857292170efc258890a93e316f45b14395872a2dea30bc2d30c2e196a4f7c4bd02ae3cd24f5c60512251c963548725048a17c2182c60b060901c603886be92af0ee44ab49e7884a00124cec21113391616166826888931614224854093b70b2c76d835e93af275c5f4861917dd275e307861517cd27565f68bf30c1a2fc24e9ce571bb60514649451b8d6a12a20c1c51b03050f4624083d081c303840f340f1895203c401b464585020802251c18915f90e36301857885970b2c12041c5837e0e320abc45b20c6120c02883cf004a0eac1d284a3095207140ab813d0c8a19424e7c2fd20c1122e2ff848a882f152c33984170be9272e59a84b5120d11e623c83bf1661271e2e08b74937326e459d49c5914a3b9c454463f8cc61b6a28ac6af0a2a18fc37643d180a231341e849bb941626d650183bf140926c608e8111040926be2e780088bc7183c2f149ad833e01240ce49a1809e012c0d040f581ea30f2396c349134110b6396842d06bd26ae1a79096934f410c1128726934308fc3f2473f89f61cfa286c50d030514061a68500933b410c2bd49998c0209ec15448ab886e196244ec5d10bfa21640298fdc8447047411147ed8c0a08643f6488f823a41aa255c5fd11b21ea42558232826704cc17e8c12910b18a4426488385f20c621ecc3d90af5206e1df856c8b5b157c1f085ac8ebb1d7434d8b4c8f9b085c1934223844641aa3aecb41086a1a7c53844d98c0a11220a6c3e9214e13620a4c14d02911cae17d811120d91c9e303857c8d071a0c343827b0c4e2e641b246f38d0e1a1409088df06320ee43ae46278c0209ec2fc42bb8c0e086c1944005859e0012156c1bf10350a5614a82ad05762dc22d5c6430c9610ac2fc433580b21caa0fcc1f9066a0902245c5570af9057e0af813d0916125c379459b8b4a16ac34742b38a921b6433841a7834e0acc3e6440d902e189a040c081081a1c9a1abc59b06ad1fa6174867101be09aa3eec6b307061bbc31587fa8bcf18442f3479d896a12dc5cf46cd8c0a0b944a3453583de09aa0a4ce5118b205246cb453182761ae4253418389de060a297c629110513161b281bf06bd00762fe82d9003a1a442988423118e1f7201ec2030ed500763f485fd003a14bc7de401d8bfa14d47ee84af0cd218a4305867109ee0b6435584c5097a1244366801d0f3a092401e471d95861b2e1b38a0c807b00f459b8b33167e240435086e1103e1f2c4cc403d807a1b2c38e8b31077e2d8238ec885077e1c7447f488596862c9c5ac86a10dc2206440f87b90f96428c29e471d877e2ca435086e1103e1f2c29481d115711b2e49f8b4e807b1b2c442888f0e3a1b8200ec4bd0bfa14d47ee84af0cd218a430584f705b21aec01e801d113a22ac446889511121a841df86e120e2206201ec51b0bfa19c401e8668933314a40e88aba8e3b1c74447cb57167e2d343b487ad0f8e14a40e88aca8e3b1a84351871d14ed221640f87cb10321eb43b48b410a52074455e46cb9212240448889030d421b8484e87688a6b14d42fe867108fe0f2c35587b504a21b3201ec62d196200f465345358bfa3ef201ec6cb05b21aac01e84f71122019c03188a909f612b4231888e85b317f439a82d90c562214647866909ee14d401e483188b630fa190c321106125d6090899886430c844ba499b847e09a2418c83112ca0dac425499989ea28ca4cac4370a59264e1a18f2c8583020c04386050581264604180870581261610f8d1092eb228c4b2884b003a16e42e085bf112a) (ReplayFast.packedGroup 6 0x322f5c383020e17ac78c40278a22304401344df86ce0da4505898103270bdc4d5400d801a13cc39a86730e66003427987350ce619fc00684f30e6a19cc674819313722d4c5a488f106ce29ec1b4871f1421064e67485c106ce137c1b48a03164625e417b845303261f1c595419385ee416c0c982171331003600687350ce61d74399c7330bce0d9c1b48a13119228d2399c73309960d9c1b48a13119226223aec75d0cff12c460f893f0562179c1a281190cfe41ac34f820302c11d76674875d165a26e45a98b4911e2112c1b38a7b052a28441c18d648ebb33a42e0836709be1d745918a031656114c17b87c795f6306a3aec36709be0da4501905112f11d6e1f588368e6b33a45af8ac116861cd400386c50eab085c46487cd20d6241c6af8a748e6b0d9c1b48a0b1302112617b821720b641ac0c78998801b201c3058511182233a41e5800d089212bc261873515922cbc2358b4b0ed2248c1b487b10db626243ed860116da0fa407447358e6a2b1c26f8ab88893201c2888ffd084a112239ac73513722d246818a7a8e6b17041b384df06d2280c5918a6d12f20bdc2298edf20ba200c3008afb1655003600185111822201c358889516be2b045a18a750ffe1a7c261836706d2241c50589811e6603fc0064733888a0f2c38acb71165e11ac38a8b548e632b24397c367142514361b38ac48a170d9c50141558a16118c358850d02a91c8e34b90888e3f1f344c344df8b82137a339cab9159213e42f0844b157d0d1e1df90710f8e1fbc40983471155112e1df890b0ce619d4225856c8e2b10dc761471398922302385c5d70ff11b161b38a0a8caf080c280463b94f6170453e45e1958e170456444ed8c0a1d720ebcfdb03ae13b229fc3b30d1d13561f483bf08a614fc2dc8735095e1da43d887ab0fb61edc074834709a914fe1df83e911de0d1c29f45b78a22000c35786570a2a1bc430582cf185e1bea26fcc4918350ece34283b309be3f822dac27b191a189a2d9c84505d9162634682ec81ab13bc06a451b81fe41aa06ac00303120354825811d15b5133e1b4898688d72cf41a88b5e81ab41ac17b81891342416c06a44598d1e0fae0018f9a860b18ec42640eb844603aa181c003099d08961df8aba83af158c46241438bfa21ca076c003133903ae0018821209609e423540b78006047438540b587360f0a059c2250c0e1c7a052c225055502860688658811f048481d868d0909019e09088de80c7186455a40618b7e2bfa006c21720d5000e0768733069e003444c8003011e018c03088a515fa132c279897701d6224a031c00301da003444c8733011e0d3c45284af10c20d0c42a8edf10023b8440487090d2e2bf4450874f0b7e22a403084cb09e6201c36d860b10860b54417406180ce018c4b48060811f03b41a788a5095e21841a188551dbe2004770808f11421d3c35888a8811f229425788611dbe200c3e8869715fa1ac4454801b1486224c30c85bd113e17f410386f309950196303891280c32294257869d0d82202c3e58afd00ce018c448872f08b6219c256400d81da00340504057842e40ea006c581000612bc02b85b90b9a116445086c3100620243e887df0e12003457180610c16196444f88930a9e17942f0888680c3015c0068003095e16e4361880b0f962bf403380650b6e201c3aa889109ee1cbc294400d80ae1734450806700ca22a4006860b0c1e16dc2ae889e801b003402bc003095e019c03285b10c16015c1f581d70eaa13dc2f488a880af16243578713112612bc57e8061114222a40eb85c10eaa1b0c27b8511101622443978056801b16e435d8003095e2184032806311522714181836f10aa0bf447e4003801a050c44c80030b9e2292001c0ed001a050c12d8afd016e02d405980a500ce018c35d88990a36023c182846311522b8c28888cf0006209a182c06700c6023c39184f7060911662e488988287050c033806500c611642c486af0e4616ca2c4c0b500ce01942d880b70d6a1d4222cc00d1131050e006845902860fac44c44598b9a22620a1c00d028622a40068afd114a209c44c8061096a16d4445406180ca019c2d8860b10c2290c1ef883b10a9000e0598afd014a079c448800d10c2074400184b709661c52001c06700c21d6c62f8e5d1cbe392420a800282873c4c44c400d801a03b4050c861114a0d3c398400d88b2003445088930142162410d81428b1316fc03280610f6a09942c4889e814303b412d825711261a742df86bf014220bc30388030fbe0a941368cc90ed6227a2c4c2d115fd003622c8861001a224c2c48603117a3bd4535400d88b22bf42c4800d104d16262e98892801b0034362888b11962bf405980a500ce0194448872f03ce12dc7238e5d0b123992006c46d0019116622c873281d703ac352445988b231bc40187d10a9a16f42b4856d01d604842434aff8d3a18340384afd81da0d34399481b8faa206a57cc60707810ade25882b7170121b64368dd690930bdc0ff40ed90c21cc44308efd06ce212410b80ec81d703ac4454af58b821a7c0384af18c0a4172576c60d0cb12b8e03380650aba18ec613430580ce01940eb85b70b720c1256fc54d0b7615b254fc18915b6416c54f82ec95b71a34235828106c92b660288d3895af180482b905a95ab118475f406d8c7601b2569c6931866))) (q (q (ReplayFast.packedGroup 6 0x42340808b45168e213469641018d3e0dd44008ee1211a2e7430588030f5a1f4400680ad05ee0da4080897b08a612641df897882030bdc11181ab1672114c0808499893215ca0d5d05b030a1d6a013cac10d8a11e40388ac106ea0034056863b09ea04840d58b430c8e009c139464789f602445a7463b85ee2b0459a863b02522d0a31dc3690eaa260223cc0710d3e00345b086ed159611e430484f516e602b417b81212076080c0b083b908be122223ccacb0c122cfc323880305ee11e40948b4c88f30bdc3d687d108a62cc423c83bf01fe15ca0d5c2f7025103ae0c482f7109203ac0e38d2e80e3003453f8a7b14ea18ec34d8a5d06d2253c3ff81ab00e11ffe30586150c1e29dc4268a7880830bec020417389762582046c4f50119010627981e120121dbc47a804102e615123fcc97508bd1e36090897508be1e323aeca6f096a2392385c93312511bce30585ac8ddb00345b089c716e5191e35f8f690d3e29fa035c03100d5186e34a826f095e023a08dc96f1419009e22f8c36801b009c006811b13d633fa013c0270236003427a872315e2001a2fbc6470ddd161622d83fa8acb1fe4376448f85ba0b8c05f43ff81520b341a3c07904c90b6628e80be839b073416c83ff07fa341a16ccea1080634220e6cd0b1d561004751411b801a13d408d86a713dd0656631839e8237003478d81cd0236133c563411b801a073408d8ac1159223ac2f0896306d627b41998abf096e0b6208dc00d039a009c08d8007001a13d434a8195095e1ac422d9063068e120c089811f05fa205c2b24195801a058c0ca85c114d60b6636188030fa21a5417b86f32076080c14b854b08b61a3a047c4f50242023c243878d00a6186a0e7c12103790736006828505b22b04431885f158e2b2447585e106662afc55c84b70d86202c3e588090e1234f445589950cba107415a81cd039e3cfa16cc00d05b2015c52d42d986ce0b621a3c4f5095e116c8318483023e3dfc07842d9801a0b6419980571426237449b8a09096e0744361880b0f96265450142d9801a282c02bc2f700ad078e25e85f683af08e438841bf84ce3f4413141b781ee06da0c9c2c30b09055679c829f04c9036e0df848e804f0ccc006c00d15760c140068abb06d2064c4bd400d804e0554560800d1572175c16c8346804f055401384f915922b040068ab9157e219422585b90b7a2b0c06d85fd0c0a001a0aac1e302aa003467481d70d8905f61d1817c83af0d9c535870b0c5609ec0eb8c8e8e171d7450141e3801a1c2c0aac02702aa0ac40f1400380062b6a3ebc0030fad1fe600187fe826b000c09a47db80062b4a2b2c0030ac9013e001804e88bf000c22f47c7800627523d9c0030f651de60018c988e73000c44147358006269a07ac00301e91bee00186fa840b000c10243fb80060fea397c0031361145e00185168e3f000c7a9440d80061032002c00300091c3e00187388d97000c82146838006302a2e2c0030b8919fe0018cda8cef000c49c4637800618da04fc003013d19ce00188048263000c09841d980060762104c00304111956001870e8043000c01045b780061de20bcc00302f11656001859485f3000c17c40c38006030a2a3c0030ced10e600184388a7f000c58f44db8006136a16fc00305bd137e001903c89ab000c32a4309800622d205fc003017d00a6001802883cb000c76e41e382aa1cbc0aa800d004e1b14399836714d6212c5018605089616e42de89f682ab009c0aa8d550bcd055600183cb12ca0bdc006880f004e33a40d78155165e11ac5a5876906d21eac4c487b70c0a0b7c46483090812132c5b683e91d8105560018155004e25940068193000e18ac2fe8ad10b720da44bc844b12fd064e001800d05ee06bc407896505be1814358815b017e0254415415582c633a45a1875516bd009e013800d03262b0443281e510ca078c4f68155157a114c55c8ac911d60b1c25a8b5d15861ec42a685bd1035079600181e4861318ac13d868303ae1bb20c9c19309e60c22137c4f30ede422400a4193801a064c13782c709aa243c47f8c6b121113560c984d50e5d0556001815489ab12d41b38a0d0b7a1a74259c713140509be006819303c7000c4b282f70d2e13cc3b781af0e460054257829903c624e20f2c5111fd2201c26183870c6e110c0f285468327003436284f315e2058a006c00d1576064c13783050d2219fa137cb3504de3554182426f96762cf42e08b330bce24040e886c310161f2c4ca8b208327003455d826f060a064c612426f801a2aec137830586ce2812137c00d09e62cd434b86db167a2aec59d836912f6180459c836912f60c1c2e0888d0f9a29bc34f826f0d7e2cdc40487090b6d003626f8673158e2b04006832306090d1e6748ac509aa2af2182cabf157223ac25983470b76333456189ed19d22af426a8cf3060a2b12285c3bf1571137e00684df0a16296c267800305ee2cb445186a70d22088c29f8b6b09aa2d240c484ef076a0d9413c88308a171c7c535871f001a19cc26f8ce90646142c39a86cb06ce1d7650384d5141d1b2e18286ca8e6b16ec39a836714411cd61a3873386ce282238fc00d0d2219cc33fc2f70326001c2fc800312ca0d3c77e88b5037917e62b18d688a7f000c111896505ee1a9c348860104f6416c54f818507d614fc2fc4673804e) (ReplayFast.packedGroup 6 0x16f444d84590c9e2b0c5a88b69112e1a6c0998909096e074479488011016203417e8ee10e821f2c3c29077168a211c0ff80ff06de054c0a786e304e60e5c1b480c9036213fc6a2413380a616f45a882fd026612c459b823b8d721a5447984bf1ff60e3a099cf2910023b8417e83490d36014c2de8b5108b21aec19085b90d721f94830813304760dbc37182730c1613dc27d88f3168a118c2e184fd0db201cc3f186688307118c0c141e58d2a0794387415186fe0e0405f41278daa19c2091c1230c7503e627a86890f661212065c93d14090206473848480a7116439685b9047e1adc29785810d760c8402980f913da138c46e82c714120744184860b0c6218cc50a8f2907be17a4405836f06f20ddc27b87410f960bf403e88fd0a26049c09d849d0996169c0a887790a5a2fd45fb8bff01960202184c45901f2014c1638a090e5a237427189ed0b721adc11f852f064228cc2d883090a2612343bf84a1142a27ec36c81568a27074433d8a151e52202c3e58a3b20ee281a184c23f0b7216c451980f900a6138c35b830909420fd60068a148613116439682c70d76132c07c8053047e16e42d883e302061a2446e89ed1412074427183210cf614c418487791e5219bc40584330ec50b1e271805308b203e411f82c7142a1a6c79488011dc20fd430586330c6a1b2437184f706de1bb21fac5b908b21adc11f85b107c628cc07c8053058e285427183f5092a0d041c08459064216e43bc866f08860dfc05f43f58b721adc11f852f10f216c41f183f5194628cc25081030d12283c39683210a2629544a28779088619ac0628605065a1b7c6658c4689c703e4029872d09c6334c50444e3895e014c39685b9047e21e407c893d090e2812029c72d0b7208fc43c8053095e0d9c47584b7096a2afc55d84878ee21702029c45900a60e0c299405388b21cb418385b9047e21e435b852f06ce2b2c34d88eb00a6138c51985b107c612841fa8ca3157a30e42438aba89c70c1c1b3805308b21cb44758acb0d3616e411f88790d6e14bc19084e3157a30e455d869508b61dc425d89610a8e1f141fd44e38c660fd465140539596116439685b90d6e08fc29786bb157e014c51985b10942138c265849506820dbc13984fb14762af2271c6b7047e11642dc8053146616c425083e302061a2455f852f064214c43bc866f08661c2c2718abc8e171a6c27d8d0089c701cc344893a80e71b643354053957e11643968f2910023b8434d86bb0c161b8c2f480d306de13dc55e807300a6132a039c4630c6616e411f88790d6e14bc19084a70a621de42718547065601ca243c4bb090d1bb619082fd11fa04ec05f84430df51b5e3b884bb0b830f3c4b044a189ee12843d24487847e16e42d883e302061a2435b8321094e14c409c8779040a011c08f8486893b1a2424e80768b4f169c27e44e388c632b42d386d50dae19c463884e2866f013c24440538b7208fc35b852f1475011e029804680e718d4319823f064216e419b813b017e1de4039899a86130c2450a44598d76116414a40f9868603e222cc4590d760c2449b84590b82191e1b38ac688b31aec22c82948acb14442b244598d76116432386ed120e08fc34d830914161c2c4948c3905262d0a385c5b910f20c8434a845b07ba1dc43d9870e8c8f1cb414a463b822a00a22f0cc3b14510c2619085b913260c9c11f88790611116665c82f50d2e0c8400bc993002e1f34193811d06121ae42328459000d16ce11f88788ae7044c01440f99dfa08743e6869705fa0c842dc86b7047e0cf407c8303040a3fec03b44cf94ba0d9c4ef44798e5e117e07a8c3e877b10e41bdc46507f509fe27d877d12f905864008ee110061f7c2f18d672119040604b83ce814332a4038cf391a39009e013810108be09fc080802708f201c434f8161158e218c42f89ed06d6258c267837d06f602842858ac481430dac7b488090e12183c1de80a115e9142e300891284ff0404013847900e2003413f850b125217042f080031e520a4c60f450b83121a7c7b488030fbe000c56389ed06d6258c267836f0b660d8c1f3826d04f6407c56244cf9ed220047708ee7125642343058ac3109a2b12001c8011dc2200c3ef818909de02b442e84f720962084456868d04da0f9c0ff8d2f203e06e44d6800311d909fe13f845f926e0d9c2f0427f9ed2200c0b08abd157627b4229850b04fd058652d8f6910023b845ce860b06ea1a7c3a7908d06ce327c506884d141d040617b812905ee009c00680ad020213d4090903b02c20a5422f8217090a12bc00a84998aba14220b0c2f7020240ec1018121004e003405680710d3e12640b08ac6893311e417b81012076080c0908027001a02b4038869f09322d240b0c1610772117c46f44999ed2200477083750e0e12640488b528933080c090869f02c20ee4394410185ee009c23c8071020216e414a89290b82178484a8b490e16126452181bd20d6182c12282170d6a16bc2ae801482030bdc34b802708f2003405680710d3e3da440187d102022b1c55e8abb099e41ac10188691dda2b0c2a586b50d1e11942338438899f03fc08c8f3311d504067b488011dc2200c3e8800d015a2e74305810116922cec24c906b04060f6c5b584cf03570bdc11181aa893303fc08c9091121904064008ee1173a182c1ba869f0e9e)) (q (ReplayFast.packedGroup 6 0x117c13285a50b4603c4337853b0995032e12988c900fb01f40658b3f142a24445b0801714fe1a7c08284b50d820c34401856b0f5a1c5a065c07d04a60afc4e5810b0d76179c0658017004e0f2c3c78605096a23fc17282930ede0efc204893512050afe65c807d04a61f0400b82ff0d76009c17286050b720afc79488030f5a1a6c47589ed020a0c342b5871680fb01f40eeca1506ce2b2a03ec25300fa005c35d85b9004e181417282ff062e0dd41b384930ede19ac33883cb13761a040ee8bfb0c6a030a18bc0170d76009c1728605064216e427c866b0ce218cc31a84430ede077405f42ff802e133a03ec0170d76009c03e825305fe16e430282e5057e01f456042ff802e079203ec253002e1aec2dc80270c0a0b94267807d057f113c521407d8d76005c7948803004e1a6c2dc8abb13da2b14177854f0fea11442298abd01de0bb427b85e90de601f2129c25302fe0af60ac8ceb04e712d41b488ea82ff00540bf40c5815208f406242538642043c67f421194ce0da44ac410f869a1a5c17b8efd037a083c10e810f040a117a0fcc015189507961b98a6683930f1c2ca41878b7e261a0bbc7811219057604b81f4827702ac175407590ea3f2c31e83f2802f05dc00b80750d6605740f2813a82ef005c03a86b302ba079422d83210b72180c0e4825318aa00a419d8177030d079622d8693064216e42aa82ff0b3a07920aec15d04e6005c09dc13b06f2027a0aec273002e01d435986bb064216e4301838b101e0e243bc815d017e0c5c0fc821b19fd07e61ea80df0c0611643f482bd0692132a09dc01706420cdc09d845b04220f241e385470ca21b2c19d847f12a233ca0bbc47f12ed04ee03a84350275057619085b9101e19dc3bc844307a904ee1088017066e0c1c0fc815d0276086c0bb413b802e16e415f81f5009a04ea15fc3ff002d04ee35d84cb002e01d435983210b7215e4029813b02ee0aac16e82e3017e0e0c28e86f082bb005c15f81f9066e0c1c00b80750b7205741ffc60702ed057609b83490af20e0c0ae41f984220cdc03a86b3002e1a4c35d83210b72180c1c5880f071231543bc80bf1e0a0f5406f83ff09960af422c840d03f20cac13444598fd20cc413243ff80ea203c1c58321071202fc00b86030b720d243f482bf843633ca108c211002e181c6794211802e16e42bf85770d161564190821100ea1acc09c8383057d0f8e2df8ac2830f1acc19085b90c060e2c4078d050e9220d43bc868b0ab21b2c33581870272301437582be87130e2431c86fe866f01d435980170d260c842dc85550b3a09cc22d82ff03cb079468985b3066d07961e381e484e7005c34980750aaa167419085b904e608fc52082bb10f219041088d1319ea041e1418106865314442a2407580ea116400b83790652027e6608a1080eb0ffc2df807508b2005c190832904e62d8c5b483e307920f1c5948547013e2d146158b51097616542ad865087ff116432343e388b6005c19083e2813f1a4c312855b013d0f8e46f8113023e1b2c659407588b2005c194807507c616fc00b837914190f8e00b845900ea0de45084075802e116419480750b7e0c221c0c607040d01d600b827300ea11641b3890d070212d4572438188b2005c139807507020ca4183836b07c6243434e85b90d82200c40087df1dc20ffc5d88bab05fa2a8a1ffc69d0d82200477088030fbe1eb40828717061a0ee4101857f0af6181c34589d9154627421f1c69307c62734275908287c7293c5d28beb177631044924381802e09cc03a84590652190c35d83210996179c1c086890ab20cec3658211088a0ffc19383e287ff16fc3c38b51165210dc76943e38b720f8c2bf860709ad0f8e35d85e70996190c028890d167628445b98b6b020a303c6bf4381802e116419485b90f7a0e0410f81768703005c2dc87bd08b20ca4193817684e71ae434983210b7217fc3da88d90702315417e840c80eb116400b80750436087c194817789ae16fc08d4075826e0d2400b845906521ae434983210b7209cc26180530af633d40bb80751ff2151c1d287d684e7005c1398607000d09ce1a48137002e16e42bc815d08b20ca402984c3095e0dbc349872104e616fc3c383df16d109ce5b983df04e61f2427d8b4886531ae434983210b72155411f8a410be221e41f1859d093a0ca410885ff07fe1922108c221042200a21ffc2c31a26011c1ff4329864216e41948c55044200a224ec5b90d7208fc2f883e314820c841a485030a2e1d1c11087b4861b1b0440187ad0ee630741864177898607840bb40a58c0e029219bc693064216e42bb86d9066d07962aa83c903c9116635d801b002d0e3e05b899287031a4c2ab859c86f3087c1934377867600a218bc5b918aa0c841a182f5043e3bd42bc83170ab2048c3bd42bd8c060ea402984a90e920e9415e433b8d720cea15ec6030e923f342bc407d9a4601f20b1c47b1575014e2ac896a802f005c02984bb12c2121c1d58cb280a7014c5608cb90f9a058a029c0530b7a2cdc22c801709e60ddc506834305ea0d144c983130e46242407f820316c612d415e8b2886ef014c2de830986ce2b0a00bc00d002d06c6786859c81931de4132401781920c840d880170d890b1e172876a802f0bf434b801683ff001c2b18134836303245604133923a12c448b40c980a6) (ReplayFast.packedGroup 6 0x32c18983a50d0e049a078c21f09ba096c05280f10d0e25440cc906c8417181c4c8821f09ba333c34986b1040e132c078825b0e32032c18983a5024d03c639586071322333c10f80a5012e0ef467a83cd074a03c20fcccff0d760d54024869f038e1af44008ee110121f6440187ad013a1a4c2b4821b0c0e0aec11682d1041607e4139833513fa2c3c58e831f1a4231ea19ac06f08ba2c4a18fc8f918722bca139c69f040e07e414286bb099639ac75b825d0496324473a803103d208343ab8ce9050a0db418583a31579082e032809c83f32b940378ae083d7116c24d8c3307920f1c01041c78d7602740bb81c58c06071a0bbc5d304360aec26e814e813b02740bb81eb038a07e4076800d041507164b68b0703f203b45818a3d051201820bbc09d0d3e012428b80ed038a07ac35e880310021f7c770817704170da44e08387139105de5818177161507ae04e8014838b203c00a81c5000e3fa4403851109420b3c33086fb06d221020e2c80f10fa001c7f488070a22128416786610df502761ed80ed013a0c7c22f838716b104ae578880f042e181417282ab05821a5c17d8207012a066439c84cb088e0714232866d059e09ca04ec31f0256012419a80ed06ce1a7c4ad8b850e26153c76f8809050a003404e82e50c0a20fc59886191651027604e8b8f07aa2e2a04ecedf10121c243ec869f070e2e5c01f860d013a2bb42c781eb041621ea19ac3670d3e12ca18fcac102561a7c02481538e262ae20a7c3550a2504ae28b851d01da2aec59b838709fd03360e8814f02a614b4294812b019a104419a85930b1e0c7c20983968a3b145c02b801e8a2f07e41edc0490a3a1b1434f86bd10061f4435d835507b6080c299851685b3147c16c451787b6080c28b451d8092147402486bb0a6214ce1fd82ff85ca18142e682fe8a631aec1aa85170a3b080c34f8b851581145e1fd851385ca181411645038e9e2eba131c5d304c5137629b860709b9140618d871b01fe0ee45c644dd8af21a2c26e44ff801a2cfa27ec3671985082e10587590f29138e30184dd9a921952250c697040d12761dc80678ff2019a117c5510c3a08ba24dc607043613d4393875f19ae156408f857284c30fec563821b00dd08b615282ab1db60982037c551013a1834030826d0b220b44151822d04c100ae037802a80a715540294041868a01020d5c965035511f6358856481ab137406a444b8962112a037c6b100dd0046012801088bf00345b044598d5627ba0d3c5c70e49033e06781a688871aac2a943bd8a6e1cd20bccc4f0cfd032e0bc80ca821f0dac4a640ed821e03b4221800681db110c07680910579045655d84b511d503b622186970092259417b8115002a03b410e8f03030a0ef2076c2f712ca1ad434b906b111e03fc39781110d861a3c22f880308a21eb423b82f10b9233d4076432787fe0c9a227c5c91a25110e10b906b05ee259434b822303af1cbc08881d687f71aec0134201847208020ebc45f03ae0fea220c4c518191036347881708fa1dea08ac69708b60f743b8811507f510262af8d6887ff0bd435b8343047e0cf434b813906e210e21f9c3f312a5043e4b2810e806f00941f0803687e7298451f8a9687c70da44d183d513510c6611c831887ab183c52143158d5e0c521c4ca0f13f234d452943878c32290a190c8b9141d0c6613c8200862b19042d742779fd240e440341d784f2075a02fc05f205e060413b80be85f7025c3f641c1838234ba139c6b1017e3fac28f84a6838f1a4c41641c58f3218dc3f54187870e1e620bbc2f7154504ce3ce81328167032c10e820f016500de232803681e314040938319023a03d407841278d1a0bec01b40cb86260c6c08e82f8816702dc17c8314813f071c0e184a4811f0bdc77e808f038a3c0a047c2f71dfa40ac1af40498d760c842dc8049013e023c14a83890d3e049c303882901661ef477a834d0d1615641dc817720da03fc09180cb096a2e32093c049011e049c2df818706d22b1a093c98316ca0da41f1408f813e012400b83f307fe13cc4bb800d024e0f5402084090b7a26045b08ac10c32290c2578273011e2cd2204c4f312ee2d64484861b002a12d459b43ff8092027c1f98006871b180c10f8655071a1a2c6a443f3802e16e4131c6050d9a085c1728edb05560994131834d1e710f5600b8a750b7a29da093c04913e22d6a04fc049024e027c1ea85bf0c8d0f56024830882bb181c0ae412799fe012409383f30b7228342de83d51415049e30280490b7213cc4bb800d040e0b9434081270cd6110421643f38b720fcc1eac60507a90fce02483090b7a32920aec15d05550f56172821b123608521c5c60310590e2600b8a770b7e29ea065cb370b7e2cea024c049019613d434a80170d761cf484180268197001c00b80490d76032c0138321066d05fe1f48a0681971aec19080cb0092001c0bf84af011e33fa19bc5550d6a116c25d877112c20f1c3ed4317843e140217fc2ff05550c3634a858485ff0d5479c826a8093012415d804919fe087c67f80490aaa1a4c19085b91a2633d483582f7111e117a15fc4f70866126a129c7691471032e2e2801a80fb0dd455a4041869a1a5c84a811900821402024c00d019601f434b82530d6a005c35d83210b72009c30282f7042e0b94366906b055609e40248f3901ea)))) (q (q (ReplayFast.packedGroup 6 0x640858019006212bc0468a0f06ce2b14018c01900621d7400c84af0062023426740318062027415e8018813b02740188019015e12bc046836906ce22fa057c031013a230c00c84af06d6023446d409d80621a7c00c84af00921aec25b809d015e1afc4008ee119560d9c199878d0036212c50a833701a102be04e8019096e00c434f8049157e05cc1998771078e258c4328acb0d7e200c40087df1dc20dac4f6833705f202ba04ec019095e023434f8049013a1afc40187d1019a05cc1dc85e50d8903360188006813b006425b8031095e0124066808d0d3e1afc40187d1013a05ca066c08d11a502be5518ac2806300c434b80af070202bc01880cd07f502be00c84af006202343084031806202bc1b388dc815f006401880af096a0c12065c367144d02be00c8031015e1a5430382070195034658b8b9c819712dc39940af89ea1a5439e83fa806323ac00c8115003212dc35d83550d3e0124018821b0576053c35f88090fb2098456140318d2a2afc3b783fa802300440c4879a805f061406d87c6803f0aec10d86070459006600f80190062012453486c310061eb401780ed155a02bc5008ccf1526087c0f540af8d3a2acc02486c310061f445558adf0772019c5498713150d00c600f801914d21aec0188177140100c600f801914d22aac500801f0032012401780ed019a2ab4553869d150e242c352849d152500be00f802f0033007c024803101da032c04880d10256058410f80f10032200c40488010f5a1f7c3848ee103f20244149906b021e03fc0e383a3154202bc16a41f987e62a520e3c953074625520b0c01f02560054108412b81a200c406580ed003e012410b80f10032200c3d687df0256085c26e860701223bf412d82a504da07ac54a8cc9152104ae02480f10032336440187ad01220a4c83580ff02560e8c5508a9b02c22a92095ca95151e058454b410f812209cc53040d18062032c0668091003e00540688210819b1a5c3b740cb800e043c066801f006203b402486bb0196085c17b812920d603fc361880310121eb43ef870902560e8c23b8a9915362a0c33a890a82572a546728a91151e2a0429c895a821f001c066801f006203b402486bb042e098c172860502560b04155801910023b8440187ad19b20bdc075906b01fe063c1b0836f021e0e8c54c8a9b12162a0a087ca8d15222a5c3728a8a819b00c402b80068063007c018806f89fa01ba057caa10c1a2a7204ec3b90bca312a037c10f13b9018634983808063012400f806f00621aec1aa809d0436181c15d822d05a229ec0308a76813b012400f806f07f600c635d817700620dca037c01f14b900c62a786bb052e080c17f814e803f01bc01880af00921a7c35e88011dc2200c3d680cd013a03b400f81c7043e001c07881f9041641ac14980ff07462f0c3a78bb88417012434f86bd10061eb412541c780921a7c35e88011dc220243848007002a270c5ee822f14a20b52066c06f006202bc024869f0d7a200477088030f5a1aec0e3809d01da085c066820b03f207ae395822303d5033604e821701da071c0378031015e012434f86bd10023b8406680f103f208bc389820c849741ac14980ff07462f02117cbdd17ae1d3c5f0420d97222e243a78b9283f32eac2818ba2819b085c076828500921a7c35e880b0f9607e4066891f17ba2f241fb8b82819b012434f86bd101a1e1440587cb0e82202438487d90e2624544578b91171222c45bf86170a9a146c06641f992322eac5bb83f71741071e02b809c824f3c3462e40d1843e1cdc2ac86030ba63bd43bd906a815f034434b80af071600c40578127002a30d2093c0d1006202bc43f81270ba60e32093c015160903460578031149502be03782e5015e012434f80310d7a202c3e588030f5a1aec0bb809d0d2e085c02b812b0ede034483580eb01fe0e8c0248bb3176a112c5be40d192322e845d780eb03a241dc5cd409d80de00c4476406f958a00c604e869f0092071c35e88030f5a034401880ed00de049c667821f06d2001c835829301fe07e41ea83e3074626da0fcc9a5074626ca093c049013a071c068803101da01bc10f812680df1a7c35e88030fbe1eb435d820b043e13743038ccf0d3e01bc1ea8b3f0a02096c4a3826d19922da2037c72b043e1374667869f00de140412d80a5012e07ae1de83b90a3611ea037cbb1070e2e92018c03114d60342018c6bb06aa0344024869f038e1af44008ee110121f6404e821b057600c41b3869f009201bc1908b9d14b101be037838880631aec1aa860704360aec11682d10d3e1af414288090e121f643498569040e07ac2658eb71cd609741258c911cea00c40f4820d0ea63d3c34f8a5b00de1c3432d41eb8d26181c1038c290d6207aa068c049038e02740fc80ed043e333c0688127000e012434f86bd10023b8440187df0f5a08bc139c2f720d60a4c07f83a315de2a8c57b422f95d2259c5728ae108ba0a2451e4127800e03c62798fe9100e09dc212832900023bf2068cccf043e1a7c35e88011dc2202438487d910061f7c3d686bb050a181c26e820b01960344078825b0e32255c18d40f18e56181c66780a5128e025c13683bd077241f43b48ca315e6332457740d18d3e2ba4572886b10de2b8422e8ae7190e0df411780d115d9032e3038991199e087c26580f10e32) (q (ReplayFast.packedGroup 6 0xc4408e811107f6229c06281ab0ed609ec1f58601058616aa0e6c0f7028237ca0cec2dd0881065e3978102825f04bc10b906b000a04bc10b811d061e1a5c4b281d68293095c835412f800a0d3c062c3fb032d02f605e812f197d02ae11c8644811f00141a7808f069a061c0908027a0d6080c013408f811e0bdc02b8499000d023e002834f069a061a021c21f008317243da40058d2e001427980ab21121cf404784f30d2e422439e82f71dfa0b84054820f12ee07b40208003008603142eb86650a9212bc1378b5e828f0794474893106ea23ea09dceb71caa051c6ec40ab9dfa02ac002821f040612e401340ab8d2e259417b8efd037a02cc10e811106f5001617b81cf12ca02cc84c81bd038e425c0038563000a02ac2fe85f3027617bc1d681d5094904ee0c484ef08d20fc427440ab82761a5c17b89650166425c003856301ce073c77e821f000a02ac84c85e70b5a275a09dc69705ee25940599097000e158c0e780e72132132a055c2f7212e001c4b280b30ac61a5c07380aa825f02f462940e788ca32f2055cefd05ee425c00389650166158c10e821f041e02ac2ec40d185e20e8c66e405f85ee25941b0805f031e062c07340ab8d2e04ba002c96501660bdc84b80070ac63bf410e820f2132073c34b800503b2034409780ab008604ea068c1cf000a07642e780d11f760b3c62940d1839e00140ec8efd043e0f2c2e780ab12ca02cc17b9097000e158c1af805f10e210bc1db400585ee425c00381cf1dfa259410f81bd2132071c26585e701a218b40ce860b039a0dbc14880050086052448783df1221073677e820f05ee276c84c81cf0bce132c0de81c712ca0d8402f818b05d207320ecc1d91e5607543439098845b087c24540ab815202ac325422385860baa0c9cf75067e068a09dc1930c9604ec29a421196d22dd42de845e841b1b8c37087fd08de13ec5ce8aa8833b18a431a808e804f009c0ce420b8bb20a5423086431d8d07e62ec829515a90796496892711ae2482062c269018a276a013c027159229f41ba8b7480c71a8403141d98bae1b4a0eac4e709950736436847314b9071e07b8fb106c106ce20c8134808b2ef41d18ba68087011403c8043063506761fd8b7116ce2dd43cb8b5e83373fec254418d8112020c0e68888830f179c26580d082ef12ec0b983a5090d058621387a9210d056e2a486670a85054e2798548829f201c212827681a30f2c068412f8f460dec0144119a112187a087c02d13a504362bd83d90ab6156405b40d187f6111438a406996e22cbc21b8b54805b01a401640cd9d663a942018d0e815f16ac2fa40698f0e01a204ec5c7099901a66078b72805b1e0c5b740198d96151c32840038032000c53c401980d2000c03780190c0e1a4c103802c80d3027400c403f859a1bba00cc0490032000c0168161007e01a4533836911922562034c4c303c213cc08c80690532067433a869b152e05ec54489430f9e0a4c3db8ee90da101a62a786571dd900b601f809d005900fe00184ce805b001c00c88c9005a000c024816103ca0d9c4f189e508962782016c0030032012452f8a6714ca112c78d8a60800700b401f800311d900fe0018ac48063021c04182a8805b355400c4003803200c4001803f09860784279811905324024835804b013202a4148802c807f00640188003007e0784279882309861a7c0248c2309ae02bc35f403f8062000c00c84c30d3e01240f084f31046150c27b803f0d7e2004770885d184500fe35d81e109e6208c00d8f1b0d3e204401f8c4a8007000c30383910061000e00c88c90092006401880691e36033414284c309e6063423e800306ce1a7c35f88011dc203445118d35143d034634f86bf10023b8440187d11286034469a8a4880070d9c0018a16819b01a402480310032033434f86bf10023b8426181e109e6063423e854309ee21741828b3101a31a7c35f88030fa2250c52640cd8c0a232c0184069806213cc34f8019009201a44bb86bf098613cc0f0829900922b1c56580af90023b8440487090c1e34a415f865880d32ae40b0869f00922b0401fc225025d00c60038019119200c400c8f1b015e1aec158400386ce1a7c35f88030fbe213c2f0854f025e3bb401f83bb000601a4512400399d2000c51740af8062006478d84d2806300c4003406987d21d140a7403180322324018869f00920d9c05780cd1436287c6688068819b02bc01883670d3e012450480d1142102be05780191e36043a057c03106ce006478d8049015e03341b3869f0e26282a066c0cd143902be78d83048063001c0a98019015e00c205fcacd0ed22b3a018c1530d3e012435e801902ee043455f869f0d7a202c3e588090e1204fc35d803100362194303880f030e1ac40ad81b3044e084c34982df03b202fc09880950ab235a40cd835d054d06ce4b982df123602fa086c8030f5a1dcc00c80ff021a045c23d83a30772071c27781b30d9628c20e3c9f310ee311436589f48353181c15741779e362aea0a9c04902c21a7c55d81531581058678d8018829f40a4074901f05721d92017c673005e00a2095c4f312ed043e10d80f18c06174c17d81f481a310dc03440cd8d3e01244dd895a80d30e5403440af869a417a04ec317003100c642f8863158e2ae469e89951156204c32e81a9083a184c0ea40198062) (ReplayFast.packedGroup 6 0x1f400a80670b9a03b431485fd0bf627ec00286b7047e14ba033c06700fa023400a809f8d721fec1bf82f51dfa083c02281bd1e061f744b2869703da001c0c880c302a61774248850f067a1de412381188133128432f88068123090c123866a802b019c03e84e500ce0bd403e8697002a1adc11f80ed0aba03ec1b889650605005600a8067002e0bd403e86bb0d2e0234048864301321ae44b28efd0ff606c41818b950b4217642ef810a81330d140334091811a019c03e816c811b0054257806705ea01f434b89651dfa06f4107821d001a06cc07a856306760faa00ac07d002a1394033401580ce0bd403e8313002a25941ff401580ce0bd403e8313041e264c08e80ff02221a5c4b2838f011e005c04880150946023440187ad01a102461f58134811f17e40b6408d8b3e194c5ed407d8686019e001807d004e259434b82f700cd01f601383fb00f241ac34b89650bfa18ac17b8721111e04441f585f30766317203cc25704a2050a033c5f90165018e10e820f05ee259401386970bf20082021c5f9016d00be12b82450725009e0138043005e098c002834f008600bc0ce800312ca03ac10b802705ca0bdc30282ab20d6063c1b0836f00ce1b341368b7516da018c5b3406797be2e1c5ec8be50f7e2eda017c2f712ca009c017821f0ba6138a017c02f000e0244013802f000e13cc34b882d00860bdc002834f011e09bc2578067085a1984218854080cf0bdc094802f000600141a78027000e1a5c021808f04de12bc27982f7021a019c835821d04ae0944781866f02f63dd40d1800106be09b403c808d162201f45f6408d8a9a2cf45a58b2f0dee2db203cc003013e2dd2033c027000e13cc02182f712ca001434b831103b6056c2a48665017a0324132402f8086001417b8965004e0d3c34b85fd01aa081c03c84f520760484033808d0406083c10e802f07720eac40b83a7095e1a642f9860b013204240628819041a2dd2062c7d10ae2153414740998d8220047708099196a2da45618b9d14ed026636088011dc2117c66e80d311ed01e634b80270bfa081c002834d069e179c04c8005069e035434b80270bfa081c021834d05ee031426583cb00f2182c317814b08823b6c08483511bbe39e409980ff20d6095464b8141121d04ce23d828f0f621eac2a687d51dc215b41088587041904be3b4898e8133001434b80270bfa081c02180d5069a026407f906b040604bc65a829c825f06ac22f409999b21b0440187ad026633840be8b8c80f31a5c01385fd040e001403c8311043a095c128809900e619bc2b18193083e17ca03cc697004e17f410380d5008600141a682f7018a2594835888f02220fac03c85f281933b6c09740bd93b602f402280c8821b0954412816720d5027e5b6861916cd01e62f790870949010e17b8965004e1a5c021821705f6075423c906a8087009c4c28043000617344b28005069e1a5c003882d00f218d431986610cc6137c15984af002a2d7a03cc0270b9a0bdc0218079000a027c18888790131027e4b2819720d5011605c82830989010e00280270d2e1734314855d020609240399088804f051c002834f0086000c0138b1b17e62adc5f7846117d22e742a888190fbe09d468f81c0804f010c0018005069e2dd40218003000a0d3c0a38461004e087c447896520d604443658ccf02c603fc17b8697021a070c30381c101d607543b0826d016e02941d28817031e1a64697836106de027c37184af10321eb43ef81eb008a33245d641c3800a0d3c013821f008625940b1888f20d604443658147021a000c23086430386075c10f888f20d6044466782f700060d3c67a877b039a276c25185b7074a160c0eccb6d165e0fa45a5410d8006118408687270b720a2c0e681d786ea2baa0a3c027043e41ac0888ccf111e0bdc4b28697028e113a0eac27903810736495881d0e120b544c441c380060a3a0b1c043000600141a78ac8828f0dec1e64043800a0d3c0ce8163050e058c013821f20d603fc0218005069a33640a3892f01aa333c5e28f331761051e013822d043e41ac2ab82f7028e058c0218cd90f6a16e435f8ac710023b840ce836900a2257c0e18b9c82c707341b48005069e009c021822d033a087c835855705ee051c1a687b50b72058c4c441cd800a0d3c1a68027008608b410f87b50b720674835855705ee051c564816380a2336435f88090e12058c56581110b6e214c30582d51315058e66c86bf10023b84404870902c6073416a8b9d129d058e35f88030f5a014407f82f70772252c0e68ee706de0d840798029078e04540b141cd80a2070e3058853022216da03ecaaf17ce1a8c03e41c1842e41ac17b844106ca0b740c782a281ab0bdc0c481c101a906ae1788cdd137e23da04cd06b043a083c17b8965087219cc0c282911a5e02641564133826603420cec2f7042e09ec0ce876a828f1914140812f846a1102062c0f71a5e070c1b040ab8ac20c62047c003021101e611e82c5088101ae4b280b70aba02aa013c005069a0d3c09785d9052a009c001864308c20bdc035906b1b02080c12a82171e06051c0e68ca880d704bc002834f004e0bdc00184610c860a542ec808f0a460d34188811d03b6071c7368e671be601ac6548f3904b201e468e8e9d05220b5c0fc4027818a00141a7812f004d0316002834f025e))) (q (q (ReplayFast.packedGroup 6 0x20c00085cd01021aec78d87a10f520d5475b86b5095608cc24680ee81031734257855d0c521e843d480810186136a040c4f5023e020483a86850955030e0fb8102817f17f433540bd83e2000411540b7837206ec45d40b58b4231c2055c1a301560682054c0a91fb1005600a85a8816711941db84ad08521482055c1b501c101e61808078814b1ab4367409f801a2b2a01ac5bb0fe200d204cc5a107f1023e27a811f15b2237a046c2fd2061020e35b823f0b9a14ba03ec78b016901e623380fc80eb021c04182a680df021c4f3406b800233fa033c3bf18e62e02031c27b08810186305884c80af0034598405580022832028c5e30f8633e2020c69101cd00be1508154802313bc008402182fe280a00dc0df0429006600c82bb0042006400d8d110aaa1a4c2e4823f089e290401783c90b3a01d40518223068d006e00d80210032155402085c9047e113c67a8315020d006e00d8021003234442e4823f089e290443c844d079a088c023402f869234442e4806f047e290413380dd0445006e0208019803200bc028801a803300644f580f0803300bc00c8006805f006400d802109161aec1dc85570d660004017869305fa0a6c1c1808d0d1e114402a85e7011d01561a489ce8037006400d805509ea2544003405580ae006e00c805500021aec00d8063000e30a430385e709960084030857d0afe335c344855900ce0aac04b837680cf190c12d802d1d71018600c86bb00c601542f380210d720182031c29b09160ee42ff86bb003200bc02a85e70d86006c00086930e42019a02ac0190002015402fc6bb0ecd0156056802105fa006402f80070c0e1ae4030857d0afe156c2ac832f0262093c04b805480c31aec00c802f0d86202438488030f5a008417e801b0002001c0d486070d260ee47fc809705560b44030802d0cb50186323806280bf0a6c01081370d721aec00d87b50692122c1dc85570bfe0064000802f0d260bf439087e5081a093c0ba84af00bd006600c80790256014604c802080330084028817307ba1dc41e38113015a0062028c061015a008417e86b9025601e4000802f0d26027c052805100d615ec347832f00fa08dc08b80f4814b308c36188011dc2200c3ef8a4b1546046a04fc12b00f2008417e86b909e6000401786930772205c7fc877b009a068c0f08051011e1144347857520dd0146085811500a2010c51f8158811f1b0c40187ad013d02364a5848b078e0f242a3855705360234047409f88ea28da04cc6b305fa0e0c37f8c9b0bed023611b864480fb0d243f284c3049e238203ac3c9078e0062037c5c9119901ae09b84c300a5017e03386c280af17fc489402180060a6c0108045800201ba010c003053601f4003807d1296122c035808d008a015c1e483c70502008202bc48b011a00bc34f86bb00fa235435f88030f5a0ee4000805f06ce234426b84f900ae02fa02fc49300bd01ae2ff807d0d261aec00d808d1ffe00bc34f86bb0d7e122c1dc80010ece019e40187ad00be01d41b5806b00cd01d61b5807480bf200c3d6822900be015c031408f89ea0f241e38595005212040c28d3a811b17fc157407f9292072203ec00300f31a4c2ff820680eb26f44cb89b31a821c2c4ec406b80ae04bc4c640678dfa267a031c2531459015e404870910061e7c02b405f942e1da450c4057880a22ac1f3860b10a5014648684b51675010e59f84b5122100be2dc87b50091001640b8004804f1acc1a084910de100565c38bb707d22f7a002c1f3200900060028965064e009c17b8965000a1a5c2048001042e02ac05b906a80031a5c00282f7004e10244b280b3002a41ac447806b0e5e02dc003820104fa3fa42888515040e00041ad86fb1eea0e7200ac96501660bdc0028439005e3352002c6970086259417b8efd0166425c107821d002a015c00284b903fd00560218efd043a087c10782f7212e259405981cf002a1a5c02b8005026a158c04f805080af010c0de81111dfa087410782f7212a425c4b280b30d2e06bc047813d0d6203d42fc8ffb000e14442564051879611ac105404580ea0e9c7e540438d2e0d0c1a7834d004e1ac40218217008a259417b906b038e223c02b805100be02dc07a84cb0335017e0d786b104f20d941af818f070a0a8c12482e3091e1c4416c894080a31dbc02f40458892010e17b89650686009c02181af000e019c403851109a9010e1a180270086011418887b50019011617b89650686009c358869720d6083c10f8063008a01f40038439100e3fa4288805f000235a403f881500a1018e031906b043a087c10782f712ca0d0c01386b1069a0d3c34b80790bf21a0c0c386890d62201c7f485110bda0594256802b094d018e1a180270666001c1a180270666018c835407d88ce049a01fc241059600fa028c35f01861772021c1490086095c12d805115e218140cc82aa80a30d3c2ec81490086096c02880a48087010c1a1802700fa0264003407d80860d0c0138067800e017e7f48511029e00042ee40138026205c2b340438686009c34b82f704ae41ac4b2824d111e04441f586450085005600a87cd0892000a028c19912a1005600a8379002a087c00188d50aae1ed42ff822d1296009c34b82f71dfa41ac12d824d04be014432280671e0a3fe42db820710a6111431e86e900bd019e1e38122802b) (ReplayFast.packedGroup 6 0x4e27a8695209e004c00a81210e6100560028002801713d4005801f010a005408f8113040a00bc0028509010a047c08982050d6a3c6c07b8189030214fc01b83e109761204059401f804e142c4f580150316063c08f8f1b000a03dc042802f050a190c014804f005600cc7e8801f052a3aec6ec8d0f1d26395475280cd1d66016c0d282b50e0900ce013850b13d600540c58f1b000a03dc0178032809f126c2ec40338c86043c0734029804e27ac00a818b1e36001407b84810052176414a813b01cd00a600a8481031e044c78d800501ee02143038053078e01fc04182790551009e78d800501f50056002850b09ea3c6c20380fb0006073c398401389ea002e4a88458800b009c009806505fa002c35c845b0d2a001427a82fd03c601940098015000205cc07a82030ca2152c07880290e6100ae0b989eb088900a600b8296804f004c10c845b05fa1a5485786b90026005403286d7079e13d424481130a0a013a00ac2fd047612fc22d86950b360cba009cf1b002a004c03282fd004e0f7422d869512261b648578489079e013411f80ab008d00562dc801305fa116c34a835700521b64302802708b6122417e80130d2a42bc03283cf009a121425783b90ca2152c1ee81e300161ae40d181cb03be2144015839f002a1b0c40187d10ada03c200ac06916aa005429685cb0ad900a600982fd08b61a54857802700ca00a415480318202237a014c03100260bf4328859908b6009c014830d006601bc1ad808e80df1ae412d83388067025c15540298d7204e403c835b0681004e013806505fa002c35c845b0d2a194400988de804f01940f182fd00161ae422d8695122618143288029004e07ec019856718fa205c0b98445052a17640068071005a190c7688ec707fa3b52019c23f004f244c30282fd004e00cc014802f001616c422687f70ca21ae413282dd0ea202c43d94033804e0194489845b05fa1a5485786d7093e194430284450066096c0c687b2806701bc3d9402f80ca0032015c3830ddd009e48986050056019417e86b903c6047c2ec86d9037e055c1c180268057002c03289130d72078c3028001023e0a542ec869503621b64321802b037e00bc132815702de0344019402b8016019417e89130ca21ae40f186050052000408f86d9053e00ac1da818b0c860a542ec81bf02ae0f44019402b8c860a542ec8695013206fc0ab84bb07a21114038802d01a900a6000869508b61ae400582fd00ca244c328802b03c600a40578597005d02be30280ae80573fec0fd859b0acd00a622d86b900160bf40f180651226181432881770db21a547fd849f090600ac08f80290ac204b41f287010bb20a5415180bb01c200ce0168e6700663472014c113005102be2ec802e80170bf400580af08b6237c34a847f209d002e057845b001500a66148028815f1ae432885630c02116c34a87e720b609ec079818f009e0aa2050c5bb018501ee30285d718d101ce000873280b3062406e4039800228aa019c46d02e63b1c07380331daa00e42018ecb165e2c9429284b71db2123476b40339d8e03f422d846d01ce02a422283d7015e0284654803300e6111c7e286210e3e102c7658ed105ce3f3c1cd81d90f221e241e28569000601648338ebb066216c2039cec708b6030407280d901c601cc68e8e670912120c03d81451be63aec24884951f5e3dec76c8ecb06623afc20d8fcf1cfe3d6406b40af888a03f405785db07ae02a4763845b088e3f14310871f08163b2c76c8ed11f9e0e6c3c8879307da0fbc06a84d11c82063c46f40af81ca02fa02cc3d71d8e03f422d8c010c9e039c0508ca900b2031c07280d901c601cc74e8d1d1cce1224241807b028a37cc75d8497092a3ebc196832b016a3b2c75f80af1da1031e07883d7015203f422d8c01088e3f14310871f08163b2c76882e71f9e07643ca80031e8a0c740d8858b20ce3aec257815f065a0cc42a58ebf1cfe08c414b40a19166237a038c00d052a00b432185d91d963b54763840f1f9e0e6c3c88f590f121e9c038852301fa11b41e1803900660282038c7f3087632a4063807081fb132c2f38ed681f700041aa40f9802e1afa073c0e711d503d665085e68047118c26084eb0045024e229843f0125029e06c80a70e3d018e13d86810cfa018a078cac100021b12075c21b13d603aa077c55107a5018669a8b9d00c2283a076c3e513fe156463b40eb8ba20b940ae40e786ce000446e409189e21162004c009012102be20a80ae81bf062430785e301d209b41f380dd8b120d9205bc19f135a036405b40cb95ba0004065408989de0222048c1ef059a024206acec71a3a100476840cf884202dc1038fc4816f13647ba40af85b6033c3b6407d888e13c41e5403990f600e4201807c8113062456b4087816e079a03ac601206209ec34580ae801f1b64043800f011201d467740a78176111c3b780a681a305a424081248193074439f40c58002284a05ec8d90179030e0008a628033086c00c4083844e084c014408180ee0124442806a80ef020400186b70102000c2e68083018601dc22d88df023e16cc34a870e80ef0204001823f0b9a020c2d785cd0102000c11f808300ee13d434a85691efe18fc02340c38102000c11f85cd010616bc31880ac81071a2c3f3868909ea1ecc24483b901f212bc2a586f88103)) (q (ReplayFast.packedGroup 6 0x3e000800f000e1822007c073001a004c00a83670d46000c0008cff0576005c276860b001d005e07381d10186018440f87cb1406006c4ca852b095e28840ca8a06802b0c8c001401386ce00044ef400d801601540058308800f002c000871d0006003403685550a0e001a005c00300263254005400f81ce000c00288c7140e0f044f58a0914420322005c003000a0f04222800b0b02003c0098643005a000c1a58eb50002000c00283c10186006c1b380168027000c00283c10032002c0078581002a00b40618013003a007c010cac5157a358455f401f8026003c1b38b9d10321f7c0008a0f140603bc503401d800a231c0014019801e00540618013000a000c3488a7914da0f045398c2b0e4229c200ac0030b02002c035800f0d2201ec276876f084a1b9c223400f801e004e005800103b9003e00780c30c2a01ac009892b10321f4414d80f110d200f401a40138026003c035800b0b020dbc291800304f601d441c85b506c602e416184e10ed6295c025844302f1004e009806b00061a4400082711411004e03580030a4e2912007c01300060024035800b000201ec17284ed192a0864316862f000a000c34886db04f6295c220800f01b2033c053807d0411004e163806a8023114c0b8400b80060034169800b005e01aa005c00119fe000c00680110006003400486a70b02001409f85d5120a086c4198c5503ea00fc02382dd05c617dc005804d0dea0d6c154400b95f2021a002c001000a030c3028cfe800b00043278005000627b4009801519fe18043038a0f01e2183c00580190fc21f7c3e987ef1a86179467b84f7136a10cc263801a8033004c00a800519fe1804507860f0c0e00640784015800a1b640018a1507ea17ac4a8843c8027001400a8013141d005636c8015000a277c4f6856907ea183c69a88190fbe006607480df0041005e55c8437157d001636c8307000a0056078895119fd00462ea874d01cd002e4b88002800b0c1c67f86010a1a15a400e836700061b644ae80c30c1e15a40068005088a18041838abf157230ac69e8abd002a16e40508ac30d5234dc005818307960894762844d03ce004200acab900061b644ae80c3000a2afc6158abd1a7a183c2a78051110209b41f38058800b15a400e86010a1a000c36c895d0186183c04580050c0215a4006834b135e029432183cb003e3a9a002c08b0006130400280030db225740618015002e1b640018367051a13240f08423016e13dc0bd8189029a2af200bc569003900562b4801d01ce00142a780030db2257400a80170032007e1b3822480331a8c177800306ce2aec082809300462af200bc36714b90056001856901210016300850c8007000c00080050027180467f4005802a004c00288011dc2200c3e8806b00321b740018015015a09ec14d80f10026023400f836f1332105c10180170add004e001806b0536006436e801507f6018c009401f812a025c04682fd02a2416c215818507d5000e0018019803215a400083f5003b0d9c04f4003804a00540008019000600144008ee110061f7c00e82fd154628343e880490bca1a6c4048709140626d445b801e804b005400c8003000a200477088030fbe007417e8aa30d360d9c3e880490bca20243848ab9158622dc112801f80ee030a00ec0010a1a283a00dc01f14110066078800119fe006400ac8e30189004e07882070025002600485d101d604ac00e8006801304ac00485d10e7609440758859000d00262e8812b0c0619c400d8359192a180c2e88c550cd6002404d826504421744301867118aa19ac21280eb02561a4c05482150146009400a8fcb004e310c07686e6804f12f47e14015884a205400a402585920582004c6030012069c04e400986b21744301867118aa04ac00480271296155c44e86c70d261a0c012804107ae057c3a5400984d2002413540278ba2180c338866b084a03ac09580a90c9a071441e8c2d0c561462002c0270002001467f4027802e1b0c013800100bd009e21a80f90d3a005c7b4802916260d9c0134029802e1b0c7b4872d0085009e00b80010649007e6688a10802b00541d28eff0d05005605e902a8027000c00f869509ea413c6a58015003e01142b48013001a0fec4b1898b01020dd44c185bd0e85004e27b801304fe262a00fc01f019624fc00180150ad21a944bf83fb110a2d4200fc031000615a4014801f077e1a9400683fb000233fc4428026803f00a40188003002a15a400683fb00ae25e4442801e805300c40148367005500a60188003002a15a400683fb12f600a44428b368063005455c80030ad2089435283fb12c62214561402b8002285a014c003002a1a941df8029135206740b54029819631bc4008ee1000600541b3802912a606744f1402986ce0dd43838001146e022451240278006009c5d48bcf156223c40448bbe804f01cc0138367000227a2013c89b19b20d9c01c84b1056e3ca4521880310021f443d6877700ce11d401d867908ae1154783805d0e1a07a4381401f800612c479488031002202c3dc8ee10f96007c542885710b6022454184fb01a607f438590770dca305431181ad03a5007e2588f2910023b8400183750e0e0d9c044819d14310056142806a802715a4006400b88b6004c00584f503423c6c1ee8005036e291c1cc80db00ca00c41d7874b06c1) (ReplayFast.packedGroup 3 0x400283c1000500060038001001a002c0048a0c801b002c1b38ac3000e00264d78002800f003c0038abb09ea00147de8002800f003c00089ed14ba2afc0038acb001a00240788cf305de1a8c00887750025004600a87bb0fc2007455e80110a7a07f41b783e702f60d8c2da826d158a0e8455c40138d4633cc00a87d30f5e0bcc0098471188900562a5854f158a02244268627157a182c1f38c3080270014001830b06a6039c1d888c715790026007846d000227b40038acb001a000c2e3855519e6000c00480c3000a0a6c01083a90b1a0bb2008c4fb0021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26651 : (runProg 6 (evenMask 217) (s26651,get4 s26651 0) p26651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5351 u96 96),Z859,Z859⟩,⟨Z1931,Z6710,Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z7321,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4461 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5454 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2177,Z6828,Z2177,Z2177⟩,⟨(R u121 Z2953 121),Z7638,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R (R Z4839 u36 36) u100 100),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5637 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2415,Z6984,Z2415,Z2415⟩,Z3323⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z5252 u36 36) u100 100),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1591 93),(R Z5738 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2613,Z7172,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3927 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z5371 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2010 71),Z6737,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2840,Z7346,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4502 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5485,Z1121,Z1121⟩,⟨(R u107 Z2233 107),Z6871,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3029 57),(R Z7742 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4892,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1361,(R (R (R Z5653 u36 36) u100 100) u102 102),Z1361,Z1361⟩,⟨Z2451,Z7039,Z2451,Z2451⟩,Z3375⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5271,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1677 1),Z5770,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,Z7202,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5398,Z969,Z969⟩,⟨Z2064,Z6761,Z2064,Z2064⟩,⟨Z2869,Z7397,Z2869,Z2869⟩⟩,⟨⟨Z334,Z4769,Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R (R Z5592 u36 36) u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2274 107),Z6900,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7804,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z5202,Z548,Z548⟩,⟨Z1393,(R (R Z5680 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2501 u128 128),Z7067,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3437⟩,⟨⟨(R u71 Z746 71),Z5298,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5832,Z1732,Z1732⟩,⟨Z2677,Z7234,Z2677,Z2677⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4422 u36 36) u96 96) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5433 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),Z6790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2907,Z7479,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z368 71),Z4794,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),(R Z5612 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,Z6921,Z2336,Z2336⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z583,Z5220,Z583,Z583⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5697 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7120,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩,⟨⟨(R u78 Z797 78),(R Z5316 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1805 107),Z5859,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7270,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R (R Z5356 u36 36) u100 100),Z883,Z883⟩,⟨(R (R Z1949 u46 46) u54 54),Z6719,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2821 u102 102),Z7327,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5463 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,⟨(R u121 Z2961 121),Z7669,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4844 u36 36) u100 100),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1294 30),(R Z5641 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2429,(R Z6995 u28 28),Z2429,Z2429⟩,Z3335⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z5256 u36 36) u100 100),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1597,(R Z5743 u102 102),Z1597,Z1597⟩,⟨Z2623,Z7177,Z2623,Z2623⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4189,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,Z5376,Z910,Z910⟩,⟨(R u71 Z2018 71),Z6747,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,Z7351,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4510 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),Z5492,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2239 107),Z6883,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z3046 121),(R Z7750 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,Z4897,Z496,Z496⟩,⟨(R Z1365 u28 28),(R (R (R Z5658 u36 36) u100 100) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7047,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u7 Z714 7),Z5276,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7211,Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),Z5405,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6767,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2875,Z7440,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z339 7),Z4774,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5596 u36 36) u96 96) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2287,Z6906,Z2287,Z2287⟩,⟨Z3117,Z7822,Z3117,Z3117⟩⟩,⟨⟨Z555,Z5206,Z555,Z555⟩,⟨(R u84 Z1428 84),(R (R Z5684 u36 36) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2506 u128 128),Z7095,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3446⟩,⟨⟨Z754,Z5302,Z754,Z754⟩,⟨Z1758,Z5839,Z1758,Z1758⟩,⟨(R u84 Z2696 84),Z7241,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4428 u96 96) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),(R Z5439 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2126 121),Z6802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2925 u128 128),Z7507,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4811,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),(R Z5616 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2346 u125 125),Z6929,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3255⟩,⟨⟨Z587,(R Z5239 u96 96),Z587,Z587⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5701 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2560,Z7124,Z2560,Z2560⟩,Z3524⟩,⟨⟨(R u1 Z814 1),Z5322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨(R Z2745 u61 61),Z7281,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z5360 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1986 7),Z6726,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,Z7332,Z2828,Z2828⟩⟩,⟨⟨Z270,(R (R Z4486 u36 36) u100 100),Z270,Z270⟩,⟨(R u30 Z1084 30),Z5468,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u107 Z2222 107),(R Z6844 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4848 u36 36) u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5645 u96 96),Z1328,Z1328⟩,⟨(R u107 Z2433 107),Z7016,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3351⟩,⟨⟨(R u78 Z685 78),(R Z5261 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u30 Z1609 30),(R Z5747 u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2635,Z7186,Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4208 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5390,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),Z6751,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2856,Z7381,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z6889,Z2254,Z2254⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7760 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4903,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1375,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1375,Z1375⟩,⟨Z2482,Z7054,Z2482,Z2482⟩,Z3390⟩,⟨⟨(R u7 Z723 7),Z5288,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5787,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z7222,Z2662,Z2662⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z5410,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,Z6774,Z2083,Z2083⟩,⟨Z2884,(R Z7449 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),Z4780,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5603 u96 96) u102 102),Z1182,Z1182⟩,⟨Z2310,Z6912,Z2310,Z2310⟩,⟨Z3121,Z7842,Z3121,Z3121⟩⟩,⟨⟨(R Z571 u28 28),(R Z5211 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1436,(R (R Z5688 u36 36) u100 100),Z1436,Z1436⟩,⟨(R u57 Z2518 57),Z7103,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3471⟩,⟨⟨Z777,Z5307,Z777,Z777⟩,⟨(R Z1762 u100 100),Z5847,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2703,Z7245,Z2703,Z2703⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4437 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1046,(R (R Z5446 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2145,Z6814,Z2145,Z2145⟩,⟨(R Z2930 u128 128),Z7572,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4830 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5628 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2386 126),Z6959,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z591,(R Z5243 u96 96),Z591,Z591⟩,⟨Z1558,(R (R Z5705 u36 36) u100 100),Z1558,Z1558⟩,⟨(R (R Z2585 u54 54) u58 58),Z7147,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3550⟩,⟨⟨(R u65 Z843 65),(R Z5342 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5871,Z1914,Z1914⟩,⟨Z2764,Z7290,Z2764,Z2764⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z5365 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1993 7),Z6731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z7339,Z2836,Z2836⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4494 u36 36) u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1105,Z5481,Z1105,Z1105⟩,⟨(R u107 Z2226 107),Z6863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3018,Z7726,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z478 78),Z4864,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),(R Z5649 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2439 107),Z7030,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3357⟩,⟨⟨(R u78 Z696 78),(R Z5266 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨Z2643,Z7195,Z2643,Z2643⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4221,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),Z5394,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2050,Z6756,Z2050,Z2050⟩,⟨Z2860,Z7387,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z330 71),Z4642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5587 u36 36) u96 96) u100 100) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6896,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7765 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5197 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R (R Z5668 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2489,Z7060,Z2489,Z2489⟩,Z3422⟩,⟨⟨(R u71 Z739 71),Z5292,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨Z2666,Z7227,Z2666,Z2666⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4326 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z5416,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2102 57),(R Z6783 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7463,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4784,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R (R Z5607 u96 96) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6916,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7852,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z576,Z5216,Z576,Z576⟩,⟨(R u93 Z1485 93),(R (R Z5693 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2541 121),Z7114,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3495⟩,⟨⟨(R u78 Z785 78),Z5311,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5855,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2713 u100 100),(R Z7255 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3789⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4445 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1054 93),(R (R Z5450 u36 36) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6822,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7608,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4835 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5632 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2403,Z6974,Z2403,Z2403⟩,Z3318⟩,⟨⟨Z598,(R (R (R Z5247 u36 36) u100 100) u102 102),Z598,Z598⟩,⟨Z1563,(R Z5714 u102 102),Z1563,Z1563⟩,⟨Z2608,Z7161,Z2608,Z2608⟩,Z3574⟩,⟨⟨(R u65 Z851 65),(R Z5347 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u102 102),(R Z6538 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2770 u125 125),Z7314,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R (R Z5352 u36 36) u100 100) u102 102),Z864,Z864⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨(R u126 Z2809 126),Z7324,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5456 u102 102),Z1072,Z1072⟩,⟨Z2183,Z6831,Z2183,Z2183⟩,⟨(R u121 Z2955 121),Z7639,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z455,(R (R Z4841 u36 36) u100 100),Z455,Z455⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5638 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2417,Z6987,Z2417,Z2417⟩,Z3325⟩,⟨⟨(R u78 Z629 78),(R (R Z5253 u36 36) u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1592 93),(R Z5739 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2619,Z7174,Z2619,Z2619⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R Z5372 u102 102),Z907,Z907⟩,⟨(R u71 Z2012 71),Z6741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2843,Z7347,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4504 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z5486,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2236 107),Z6873,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z486,Z4894,Z486,Z486⟩,⟨(R Z1362 u28 28),(R (R (R Z5655 u36 36) u100 100) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,Z7040,Z2454,Z2454⟩,Z3376⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5273,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1680,Z5779,Z1680,Z1680⟩,⟨Z2652,Z7203,Z2652,Z2652⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5399,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2076,Z6763,Z2076,Z2076⟩,⟨Z2872,(R Z7413 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z335 7),(R Z4771 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5593 u36 36) u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2275 107),Z6901,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7808,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z5203,Z550,Z550⟩,⟨(R u84 Z1422 84),(R (R Z5681 u36 36) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2503 u128 128),Z7078,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3441⟩,⟨⟨(R u71 Z748 71),Z5299,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u36 36),Z5834,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7236,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4423 u36 36) u96 96) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5435 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6791,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2908,Z7481,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z369 71),(R Z4800 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5613 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2342 u125 125),Z6926,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z584,(R (R (R Z5235 u36 36) u96 96) u100 100),Z584,Z584⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5698 u36 36) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z7121,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩,⟨⟨(R u78 Z799 78),Z5317,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 Z1808 107),Z5860,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7276,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R Z5357 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1977,Z6720,Z1977,Z1977⟩,⟨Z2825,Z7328,Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4474 u36 36) u100 100),Z247,Z247⟩,⟨Z1079,Z5465,Z1079,Z1079⟩,⟨(R u107 Z2219 107),Z6835,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2962 121),Z7678,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4845 u36 36) u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u30 Z1305 30),(R Z5642 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2430,(R Z6996 u28 28),Z2430,Z2430⟩,Z3337⟩,⟨⟨(R u78 Z679 78),(R (R Z5257 u36 36) u100 100),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1598,(R Z5744 u102 102),Z1598,Z1598⟩,⟨Z2626,Z7182,Z2626,Z2626⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z4191,Z35,Z35⟩,⟨Z915,Z5377,Z915,Z915⟩,⟨(R u71 Z2019 71),Z6748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,Z7352,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4512 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),Z5495,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2240 107),Z6884,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7754 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z499,Z4900,Z499,Z499⟩,⟨Z1370,(R (R (R Z5659 u36 36) u100 100) u102 102),Z1370,Z1370⟩,⟨(R (R Z2478 u46 46) u64 64),Z7048,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3385⟩,⟨⟨(R u7 Z716 7),Z5285,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5783,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7215,Z2659,Z2659⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4268 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1003 84),Z5406,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2080 u102 102),Z6768,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2876,(R Z7444 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z340 7),Z4776,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5597 u36 36) u96 96) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2294 u100 100),Z6909,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3118 u128 128),Z7832,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z561,Z5207,Z561,Z561⟩,⟨(R u84 Z1429 84),(R (R Z5685 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2507,Z7096,Z2507,Z2507⟩,Z3447⟩,⟨⟨Z758,Z5303,Z758,Z758⟩,⟨(R (R Z1759 u100 100) u102 102),Z5841,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2697,Z7242,Z2697,Z2697⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4429 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1022 84),(R Z5440 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2128 121),Z6806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2926 u128 128),(R Z7527 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4826 u36 36) u96 96) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),(R Z5625 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2377 126),Z6930,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3257⟩,⟨⟨Z588,(R Z5240 u96 96),Z588,Z588⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5702 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2576,Z7125,Z2576,Z2576⟩,Z3525⟩,⟨⟨(R u1 Z817 1),Z5323,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5867,Z1893,Z1893⟩,⟨Z2749,Z7284,Z2749,Z2749⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5361 u36 36) u100 100),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6727,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,Z7335,Z2829,Z2829⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4490 u36 36) u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u30 Z1087 30),Z5469,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2223 107),(R Z6847 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7695 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4854 u102 102),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1336 u94 94),(R Z5646 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2434 107),Z7021,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3352⟩,⟨⟨(R u78 Z687 78),(R Z5263 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1614,(R Z5749 u102 102),Z1614,Z1614⟩,⟨Z2637,Z7187,Z2637,Z2637⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4210 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5391,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,Z6752,Z2030,Z2030⟩,⟨Z2857,Z7382,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z327 71),(R Z4546 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5503,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,Z6890,Z2255,Z2255⟩,⟨(R u121 Z3057 121),(R Z7761 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z525,Z5193,Z525,Z525⟩,⟨Z1379,(R (R Z5665 u36 36) u100 100),Z1379,Z1379⟩,⟨Z2484,Z7055,Z2484,Z2484⟩,Z3413⟩,⟨⟨(R u7 Z725 7),Z5289,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5819,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z7223,Z2663,Z2663⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5411,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2089 57),Z6775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,(R Z7450 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),Z4781,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R (R Z5604 u96 96) u102 102),Z1191,Z1191⟩,⟨Z2313,Z6913,Z2313,Z2313⟩,⟨(R Z3123 u128 128),Z7845,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z572 u28 28),Z5212,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1440 84),(R (R Z5690 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2525 57),Z7107,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3488⟩,⟨⟨Z778,Z5308,Z778,Z778⟩,⟨(R Z1763 u102 102),Z5848,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u84 Z2705 84),Z7247,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3778⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4438 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1047 u29 29),(R (R Z5447 u36 36) u100 100),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2151,Z6817,Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z7583,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4831 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5629 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6963,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z593,(R Z5244 u96 96),Z593,Z593⟩,⟨Z1559,(R (R Z5706 u36 36) u100 100),Z1559,Z1559⟩,⟨(R (R Z2586 u54 54) u58 58),Z7150,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3564⟩,⟨⟨(R u65 Z845 65),(R Z5344 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u102 102),Z5872,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2766 u125 125),Z7292,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z5366 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),Z6732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2837,Z7341,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4495 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,Z5482,Z1106,Z1106⟩,⟨(R u107 Z2228 107),Z6868,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3019 57),Z7729,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4879,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1340 u94 94),(R Z5650 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2440 107),Z7033,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3359⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5267 u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z7198,Z2644,Z2644⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4222,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z5395,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2052 u36 36),Z6758,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2862,Z7390,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),Z4686,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5588 u36 36) u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2269 107),Z6897,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3071,(R Z7768 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z538 107),Z5198,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,(R (R Z5669 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2491,Z7062,Z2491,Z2491⟩,Z3424⟩,⟨⟨(R u71 Z740 71),Z5294,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,Z5829,Z1718,Z1718⟩,⟨Z2667,Z7230,Z2667,Z2667⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4327 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1014 84),Z5417,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6784,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7469,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4786 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),(R Z5609 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6918,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z578,Z5217,Z578,Z578⟩,⟨(R u93 Z1487 93),(R (R Z5694 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2542 121),Z7116,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3498⟩,⟨⟨(R u78 Z788 78),Z5312,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1788 u36 36),Z5856,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2719,(R Z7256 u28 28),Z2719,Z2719⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5451 u36 36) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6823,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7612,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4836 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5633 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,Z6977,Z2404,Z2404⟩,Z3319⟩,⟨⟨Z599,(R (R Z5248 u36 36) u100 100),Z599,Z599⟩,⟨Z1571,(R Z5715 u102 102),Z1571,Z1571⟩,⟨Z2610,Z7162,Z2610,Z2610⟩,Z3575⟩,⟨⟨(R u65 Z853 65),(R Z5348 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z6570,Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z7316,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,(R (R Z5353 u36 36) u100 100),Z871,Z871⟩,⟨(R (R Z1945 u46 46) u54 54),Z6714,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z7325,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4463 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5459 u102 102),Z1076,Z1076⟩,⟨Z2185,Z6832,Z2185,Z2185⟩,⟨(R u121 Z2956 121),(R Z7650 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R (R Z4842 u36 36) u100 100),Z456,Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5639 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2427 u43 43),Z6988,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3326⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z5254 u36 36) u100 100),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1594 93),(R Z5740 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2620,Z7175,Z2620,Z2620⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3998 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5374,Z908,Z908⟩,⟨(R u71 Z2013 71),Z6742,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2849,Z7348,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4506 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z5487,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2237 107),Z6875,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 Z3033 57),(R Z7746 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,Z4895,Z490,Z490⟩,⟨(R Z1363 u28 28),(R (R (R Z5656 u36 36) u100 100) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,Z7041,Z2463,Z2463⟩,Z3378⟩,⟨⟨(R u7 Z710 7),Z5274,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7204,Z2655,Z2655⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4261 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z5401,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6765,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2873,Z7418,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4772 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5594 u36 36) u96 96) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2278 107),Z6904,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,Z7811,Z3105,Z3105⟩⟩,⟨⟨Z551,Z5204,Z551,Z551⟩,⟨Z1423,(R (R Z5682 u36 36) u100 100),Z1423,Z1423⟩,⟨(R Z2504 u128 128),Z7079,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3443⟩,⟨⟨(R u71 Z749 71),Z5300,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u36 36),Z5836,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2693,Z7237,Z2693,Z2693⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4424 u36 36) u96 96) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5436 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6794,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2916,Z7484,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4801 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R Z5614 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2344 u125 125),Z6927,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z585,(R (R Z5236 u96 96) u102 102),Z585,Z585⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5699 u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z7122,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩,⟨⟨Z802,Z5320,Z802,Z802⟩,⟨(R Z1814 u100 100),Z5862,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7278,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5358 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z6723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z7330,Z2826,Z2826⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4476 u36 36) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u30 Z1081 30),Z5466,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2220 107),Z6838,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2963 121),Z7684,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4846 u36 36) u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5643 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,(R Z6997 u28 28),Z2431,Z2431⟩,Z3339⟩,⟨⟨(R u78 Z680 78),(R Z5258 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1604 u96 96),(R Z5745 u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2632,Z7183,Z2632,Z2632⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5379,Z917,Z917⟩,⟨(R u71 Z2021 71),Z6749,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,(R Z7358 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z324 71),(R Z4530 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5499,Z1129,Z1129⟩,⟨(R u107 Z2241 107),Z6885,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z3048 121),(R Z7755 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z505,Z4901,Z505,Z505⟩,⟨Z1373,(R (R (R Z5660 u36 36) u100 100) u102 102),Z1373,Z1373⟩,⟨(R (R Z2480 u46 46) u64 64),Z7051,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3386⟩,⟨⟨(R u7 Z719 7),Z5286,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z7216,Z2660,Z2660⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4272 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1005 84),Z5407,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2081 u100 100),Z6771,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2877,(R Z7446 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z341 7),Z4777,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z5598 u96 96) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨(R Z3119 u128 128),Z7837,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z564,(R Z5209 u96 96),Z564,Z564⟩,⟨(R u84 Z1434 84),(R (R Z5686 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),Z7101,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3449⟩,⟨⟨Z765,Z5304,Z765,Z765⟩,⟨(R (R Z1760 u100 100) u102 102),Z5844,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u84 Z2699 84),Z7243,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4430 u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R (R (R Z5443 u36 36) u100 100) u102 102),Z1023,Z1023⟩,⟨Z2136,Z6807,Z2136,Z2136⟩,⟨(R Z2928 u128 128),Z7566,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4827 u96 96) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5626 u96 96),Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6931,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z589,(R Z5241 u96 96),Z589,Z589⟩,⟨(R u30 (R (R Z1521 u14 14) u29 29) 30),(R (R Z5703 u36 36) u100 100),(R u30 (R (R Z1521 u14 14) u29 29) 30),(R u30 (R (R Z1521 u14 14) u29 29) 30)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7127,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5340 u36 36) u96 96) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z5868,Z1894,Z1894⟩,⟨Z2758,Z7286,Z2758,Z2758⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R Z5362 u36 36) u100 100),Z899,Z899⟩,⟨(R u7 Z1990 7),Z6728,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z7337,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4492 u36 36) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1088,Z5470,Z1088,Z1088⟩,⟨(R u107 Z2224 107),Z6858,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7707,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,(R Z4855 u102 102),Z476,Z476⟩,⟨(R Z1337 u94 94),(R Z5647 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2435,Z7022,Z2435,Z2435⟩,Z3353⟩,⟨⟨(R u78 Z689 78),(R Z5264 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u30 Z1620 30),(R Z5750 u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2640,Z7189,Z2640,Z2640⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4213,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z5392,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2038,Z6753,Z2038,Z2038⟩,⟨Z2858,Z7383,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5504,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,Z6893,Z2258,Z2258⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7762 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5195 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,(R (R Z5666 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2485,Z7056,Z2485,Z2485⟩,Z3415⟩,⟨⟨(R u71 Z733 71),Z5290,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5824,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,Z7225,Z2664,Z2664⟩,Z3732⟩⟩,⟨⟨⟨Z87,(R (R Z4322 u36 36) u100 100),Z87,Z87⟩,⟨(R u84 Z1010 84),Z5413,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2091 57),Z6778,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2888,(R Z7451 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),Z4782,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R (R Z5605 u96 96) u102 102),Z1197,Z1197⟩,⟨(R (R Z2316 u46 46) u61 61),Z6914,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),Z7848,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z573,Z5214,Z573,Z573⟩,⟨(R Z1443 u96 96),(R (R Z5691 u36 36) u100 100),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2535 121),Z7111,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3491⟩,⟨⟨(R Z779 u14 14),Z5309,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5851,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u84 Z2707 84),(R Z7252 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4439 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1049 u29 29),(R (R Z5448 u36 36) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6818,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4832 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5630 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6965,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,(R Z3263 u125 125)⟩,⟨⟨Z596,(R Z5245 u96 96),Z596,Z596⟩,⟨Z1560,(R (R Z5707 u36 36) u100 100),Z1560,Z1560⟩,⟨Z2592,Z7158,Z2592,Z2592⟩,Z3566⟩,⟨⟨(R u65 Z847 65),(R Z5345 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u102 102),Z6434,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2767 u125 125),Z7308,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z5367 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1997 7),Z6735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z7342,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4496 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,Z5483,Z1109,Z1109⟩,⟨(R u107 Z2230 107),Z6869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3020 57),Z7732,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4883,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1341,(R Z5651 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2444 107),Z7036,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3372⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5269,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z7199,Z2645,Z2645⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5396,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2053 u36 36),Z6759,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2865,Z7391,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z332 71),Z4714,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5590 u36 36) u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2271 107),Z6898,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7783,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z540,Z5200,Z540,Z540⟩,⟨Z1391,(R (R Z5670 u36 36) u100 100),Z1391,Z1391⟩,⟨Z2495,Z7063,Z2495,Z2495⟩,Z3425⟩,⟨⟨(R u71 Z742 71),Z5295,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5830,Z1720,Z1720⟩,⟨Z2668,Z7232,Z2668,Z2668⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4354,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z5431 u36 36) u96 96) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2115 121),Z6786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7470,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4787 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z5610 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3211⟩,⟨⟨Z579,Z5218,Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R Z5695 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2544 121),Z7117,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3501⟩,⟨⟨Z791,(R Z5314 u96 96),Z791,Z791⟩,⟨(R (R Z1790 u36 36) u43 43),Z5857,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2732,Z7267,Z2732,Z2732⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5452 u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2171,Z6824,Z2171,Z2171⟩,⟨(R u121 Z2951 121),Z7622,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4837 u96 96),Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5634 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2405,Z6979,Z2405,Z2405⟩,Z3321⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5250 u36 36) u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1572,(R Z5728 u102 102),Z1572,Z1572⟩,⟨Z2611,Z7166,Z2611,Z2611⟩,Z3579⟩,⟨⟨(R u65 Z854 65),(R Z5349 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6606,Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z7319,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5355 u36 36) u100 100),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z6715,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7326,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5460 u102 102),Z1077,Z1077⟩,⟨Z2186,Z6833,Z2186,Z2186⟩,⟨(R u121 Z2957 121),Z7662,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,(R (R Z4843 u36 36) u100 100),Z460,Z460⟩,⟨Z1288,(R Z5640 u96 96),Z1288,Z1288⟩,⟨(R u107 Z2428 107),(R Z6993 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3328⟩,⟨⟨(R u78 Z632 78),(R (R Z5255 u36 36) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1595 93),(R Z5741 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2622,Z7176,Z2622,Z2622⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z5375,Z909,Z909⟩,⟨(R u71 Z2016 71),Z6743,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,Z7350,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4508 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),Z5490,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2238 107),Z6880,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3045 121),(R Z7747 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4896,Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R (R Z5657 u36 36) u100 100) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7042,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3382⟩,⟨⟨(R u7 Z713 7),Z5275,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7209,Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),Z5402,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6766,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2874,Z7419,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z338 7),(R Z4773 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5595 u36 36) u96 96) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,Z6905,Z2280,Z2280⟩,⟨Z3107,Z7817,Z3107,Z3107⟩⟩,⟨⟨Z553,Z5205,Z553,Z553⟩,⟨Z1424,(R (R Z5683 u36 36) u100 100),Z1424,Z1424⟩,⟨(R Z2505 u128 128),Z7091,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3445⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5837,Z1746,Z1746⟩,⟨Z2694,Z7240,Z2694,Z2694⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4426 u96 96) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5437 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6795,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2920,Z7488,Z2920,Z2920⟩⟩,⟨⟨Z386,Z4809,Z386,Z386⟩,⟨Z1224,(R Z5615 u96 96),Z1224,Z1224⟩,⟨(R Z2345 u125 125),Z6928,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z586,(R Z5237 u96 96),Z586,Z586⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5700 u36 36) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2556,Z7123,Z2556,Z2556⟩,Z3522⟩,⟨⟨(R Z809 u96 96),Z5321,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z7279,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R Z5359 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),Z6725,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z7331,Z2827,Z2827⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4482 u36 36) u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R u107 Z2221 107),(R Z6843 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7687,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z469,(R (R Z4847 u36 36) u100 100),Z469,Z469⟩,⟨Z1317,(R Z5644 u96 96),Z1317,Z1317⟩,⟨(R u107 Z2432 107),(R Z6999 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3341⟩,⟨⟨(R u78 Z683 78),(R Z5260 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u30 Z1608 30),(R Z5746 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2634,Z7184,Z2634,Z2634⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4206 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5381,Z935,Z935⟩,⟨(R u71 Z2022 71),Z6750,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z7376,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),(R Z4537 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,⟨(R u121 Z3055 121),(R Z7757 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4902,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1374,(R (R (R Z5661 u36 36) u100 100) u102 102),Z1374,Z1374⟩,⟨Z2481,Z7052,Z2481,Z2481⟩,Z3388⟩,⟨⟨(R u7 Z720 7),Z5287,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z7221,Z2661,Z2661⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4273,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),Z5409,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6773,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2878,(R Z7448 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),Z4779,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5600 u96 96) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,Z6911,Z2306,Z2306⟩,⟨(R Z3120 u128 128),Z7839,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5210 u36 36) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1435 84),(R (R Z5687 u36 36) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z7102,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩,⟨⟨Z776,Z5305,Z776,Z776⟩,⟨(R (R Z1761 u100 100) u102 102),Z5846,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u84 Z2701 84),Z7244,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4431 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1044 u29 29),(R (R Z5444 u36 36) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2140,Z6812,Z2140,Z2140⟩,⟨(R Z2929 u128 128),Z7571,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4828 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5627 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6953,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z590,(R Z5242 u96 96),Z590,Z590⟩,⟨Z1553,(R (R Z5704 u36 36) u100 100),Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7133 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3546⟩,⟨⟨(R u65 Z840 65),(R (R Z5341 u96 96) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5869,Z1897,Z1897⟩,⟨Z2761,Z7289,Z2761,Z2761⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z5363 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1992 7),Z6730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z7338,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4493 u36 36) u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1093 30),Z5472,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u107 Z2225 107),Z6859,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7719,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4862,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1338,(R Z5648 u96 96),Z1338,Z1338⟩,⟨(R u107 Z2438 107),Z7026,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3355⟩,⟨⟨(R u78 Z693 78),(R Z5265 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5751 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2642,(R Z7192 u28 28),Z2642,Z2642⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4214,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z5393,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2044,(R Z6754 u28 28),Z2044,Z2044⟩,⟨Z2859,Z7384,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z6895,Z2261,Z2261⟩,⟨(R u121 Z3059 121),(R Z7764 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5196 u36 36) u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1388,(R (R Z5667 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2487,Z7057,Z2487,Z2487⟩,Z3417⟩,⟨⟨(R u71 Z736 71),Z5291,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨Z2665,Z7226,Z2665,Z2665⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4325 u102 102),Z88,Z88⟩,⟨(R u84 Z1011 84),Z5414,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u57 Z2093 57),Z6780,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2897,(R Z7452 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),Z4783,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5606 u96 96) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6915,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z7851,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,Z5215,Z575,Z575⟩,⟨(R u93 Z1484 93),(R (R Z5692 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2538 121),Z7113,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3493⟩,⟨⟨(R Z780 u14 14),Z5310,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u84 Z2710 84),(R Z7253 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3782⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4440 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1051 93),(R (R Z5449 u36 36) u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6821,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7607,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4834 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5631 u96 96),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2401,Z6966,Z2401,Z2401⟩,Z3317⟩,⟨⟨Z597,(R Z5246 u96 96),Z597,Z597⟩,⟨Z1562,(R Z5713 u102 102),Z1562,Z1562⟩,⟨Z2607,Z7159,Z2607,Z2607⟩,Z3572⟩,⟨⟨(R u65 Z849 65),(R Z5346 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u102 102),Z6518,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2769 u125 125),Z7309,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z5370 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2007 71),Z6736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2839,Z7345,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4498 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,Z5484,Z1118,Z1118⟩,⟨(R u107 Z2232 107),Z6870,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3022 57),(R Z7737 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4890,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1358,(R Z5652 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2446 107),Z7037,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3373⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5270,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1672 1),Z5768,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z7200,Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4230,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5397,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2055 u36 36),Z6760,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2868,Z7395,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),Z4768,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5591 u36 36) u96 96) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2272 107),Z6899,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7796,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z5201,Z546,Z546⟩,⟨Z1392,(R (R Z5671 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2498,Z7064,Z2498,Z2498⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5831,Z1729,Z1729⟩,⟨Z2671,Z7233,Z2671,Z2671⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4421 u36 36) u96 96) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z5432 u96 96) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u121 Z2117 121),Z6789,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z7475,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z367 71),Z4793,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5611 u96 96),Z1212,Z1212⟩,⟨Z2332,Z6920,Z2332,Z2332⟩,Z3231⟩,⟨⟨Z582,Z5219,Z582,Z582⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5696 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7118 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3505⟩,⟨⟨(R u78 Z795 78),(R (R Z5315 u36 36) u100 100),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1791 u43 43),Z5858,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,Z7268,Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4456 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R (R Z5453 u36 36) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2173,Z6825,Z2173,Z2173⟩,⟨(R u121 Z2952 121),Z7632,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R (R (R Z4838 u36 36) u100 100) u102 102),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5636 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2409,Z6981,Z2409,Z2409⟩,Z3322⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R Z5251 u36 36) u100 100),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u93 Z1590 93),(R Z5734 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2612,Z7169,Z2612,Z2612⟩,Z3602⟩,⟨⟨(R u65 Z856 65),(R Z5350 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z6658,Z1928,Z1928⟩,⟨(R u126 Z2803 126),Z7320,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26651 ok26651)
