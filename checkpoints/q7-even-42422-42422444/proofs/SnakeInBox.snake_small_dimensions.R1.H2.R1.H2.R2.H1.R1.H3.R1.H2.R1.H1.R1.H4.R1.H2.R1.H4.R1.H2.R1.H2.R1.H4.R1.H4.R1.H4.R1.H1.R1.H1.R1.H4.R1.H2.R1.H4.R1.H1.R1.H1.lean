import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s27846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770966892555) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 1035926877858742324) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012783646) (lf 828753600967917590) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15369781412)) (node (node (lf 112710479126669) (lf 983051) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369347237) (lf 128656551526476) (lf 15369347237) (lf 15369347237)) (node (lf 7046995977) (lf 999900283352629284) (lf 7046995977) (lf 7046995977)) (lf 62129856929839)) (node (node (lf 14161191059) (lf 7822230220953321111580) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 972859992011096072) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 8781695110963702595632) (lf 7583965261) (lf 7583965261)) (lf 3260681)) (node (node (lf 18143619751945) (lf 837764096207568940) (lf 18143619751945) (lf 18143619751945)) (node (lf 6863008549520194945170) (lf 828743704692031500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14564376788) (lf 3490121))) (node (node (node (lf 1335431) (lf 85769423388683) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 963870382258569270) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 972886381230080022) (lf 12416589985) (lf 12416589985)) (lf 131407277777095)) (node (node (lf 647179) (lf 94568200896536) (lf 647179) (lf 647179)) (node (lf 8486322024707295297670) (lf 14362214486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 118759605190694) (lf 129206509461699) (lf 129206509461699)) (lf 62129856716849)) (node (node (lf 83418980732527781374738436) (lf 837755300114546716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634421388) (lf 828753600028393480) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 1071965575314260038) (lf 6107586579) (lf 6107586579)) (lf 3162391)) (node (node (lf 119307817394313) (lf 11543511084) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512784544503578662) (lf 7305631306099873546252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122060489244874) (lf 3359067))) (node (node (node (lf 4630814725) (lf 12214255623) (lf 4630814725) (lf 4630814725)) (node (lf 10805813393) (lf 116560715481146) (lf 10805813393) (lf 10805813393)) (node (lf 1017928978064261315) (lf 891797393312874522) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 9076870067985174806694)) (node (node (lf 927837191354318982) (lf 918817894384107544) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637717129) (lf 1053967664647323748) (lf 15637717129) (lf 15637717129)) (node (lf 13960323274) (lf 7305703380186586021930) (lf 13960323274) (lf 13960323274)) (lf 1859763)) (node (node (lf 117110136283269) (lf 1035913683048071196) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 1044936277747367944) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 7453376422963449479230) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195173)) (node (node (lf 120407194837147) (lf 7822257255745224917044) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 1071957875780075532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610177982622) (lf 3506533))) (node (node (node (lf 1122313) (lf 126452897726560) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 7305766425083811184672) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545429098570)) (node (node (lf 10805715081) (lf 125354526933016) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 828739306377019400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 936849889374634032) (lf 7449862223) (lf 7449862223)) (lf 25233924214)) (node (node (lf 118207768879251) (lf 810742498443296812) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450157) (lf 7674755336560062316552) (lf 1450157) (lf 1450157)) (node (lf 122610110881943) (lf 8560226107782356140102) (lf 122610110881943) (lf 122610110881943)) (lf 3408183)) (node (node (lf 18143888187405) (lf 8634031088580233429044) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 828759098391920660) (lf 105015911276699) (lf 105015911276699)) (lf 15369789603) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 9060483083) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 12080578612) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 7305703369191469744150) (lf 12819325087) (lf 12819325087)) (lf 61029942616103)) (node (node (lf 112711552835717) (lf 8412417942723020161048) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 118758262210596) (lf 1663051) (lf 1663051)) (lf 13503521126143666798638)) (node (node (lf 12013756563) (lf 8633886960198017777692) (lf 12013756563) (lf 12013756563)) (node (lf 24741897609229) (lf 7305604282303086018568) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 1044939579503476798) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244301)) (node (node (lf 119307280507029) (lf 918828890037256236) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387137825643986964) (lf 7453151215494289850380) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14564376728) (lf 3342667))) (node (node (node (lf 1597603) (lf 837764092583575563) (lf 1597603) (lf 1597603)) (node (lf 53328528777233) (lf 12214599734) (lf 53328528777233) (lf 53328528777233)) (node (lf 104465954111648) (lf 999917874599149590) (lf 104465954111648) (lf 104465954111648)) (lf 131407143526599)) (node (node (lf 647215) (lf 8412526029114077249560) (lf 647215) (lf 647215)) (node (lf 15637733541) (lf 128657491050586) (lf 15637733541) (lf 15637733541)) (node (lf 1053955576194228418) (lf 891803990382641190) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1657386792259289136)) (node (node (lf 99516339626131) (lf 8633995046589074866204) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 972868788104249352) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 118761215950928) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 7969714099905612644488) (lf 126455380754476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107957911) (lf 7453232280287582666764) (lf 101717107957911) (lf 101717107957911)) (lf 999919527894007962) (lf 3277151))) (node (node (node (lf 10000375941) (lf 102262098051083) (lf 10000375941) (lf 10000375941)) (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 972867690203217952) (lf 55531042021443) (lf 55531042021443)) (lf 7047274597)) (node (node (lf 3288473613) (lf 8634031073187070640152) (lf 3288473613) (lf 3288473613)) (node (lf 15637880969) (lf 15301738596) (lf 15637880969) (lf 15637880969)) (node (lf 13758972044) (lf 936849888971980842) (lf 13758972044) (lf 13758972044)) (lf 8121147495)) (node (node (lf 7822230218758660702340) (lf 126454307012636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 972881982243979272) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 118760543928388) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 120409073901723) (lf 8486340042399976734772) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974297) (lf 972886380558991372) (lf 101717107974297) (lf 101717107974297)) (lf 53332689952801) (lf 3391851))) (node (node (node (lf 10268844169) (lf 9060679776) (lf 10268844169) (lf 10268844169)) (node (lf 1351717) (lf 112158239883340) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 7453376406470775062560) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411962059)) (node (node (lf 14027071633) (lf 10201530392) (lf 14027071633) (lf 14027071633)) (node (lf 102815948431523) (lf 972854494452875272) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1071957878195994672) (lf 16040730831) (lf 16040730831)) (lf 3219847)) (node (node (lf 100615985488019) (lf 7896026213243641315372) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 8781587002582412951560) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8781695123058330501190) (lf 122609976631495) (lf 122609976631495)) (lf 3211583)) (node (node (lf 86322065875085) (lf 8486466143189543338036) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454618) (lf 999900282278887444) (lf 104466155454618) (lf 104466155454618)) (lf 15772442819) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 83571944194072) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 8412553067204515938358) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 936849887629803542) (lf 105015911309471) (lf 105015911309471)) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10846928735012479320070) (lf 1053958869091172436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 999917875538673700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407344877774)) (node (node (lf 46730922074131) (lf 7822239228152575868956) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390292645) (lf 7305631303900850290696) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027440272) (lf 114361557975108) (lf 14027440272) (lf 14027440272)) (lf 3162383)) (node (node (lf 101715094462601) (lf 8634031084182186917932) (lf 101715094462601) (lf 101715094462601)) (node (lf 101167217918100) (lf 8559955859918876213260) (lf 101167217918100) (lf 101167217918100)) (lf 52232909840411) (lf 3490125))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (node (lf 10625756950164884652056) (lf 12214730806) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5033746499) (lf 828759098794573850) (lf 5033746499) (lf 5033746499)) (lf 135805726941351)) (node (node (lf 1433745) (lf 810731503863889944) (lf 1433745) (lf 1433745)) (node (lf 12416508041) (lf 128650914381920) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 7674737338654227218470) (lf 1679437) (lf 1679437)) (lf 811091)) (node (node (lf 99516339658901) (lf 954848890426392604) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 7305703361494888349704) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 122060287705182) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 7969822190145161560200) (lf 11543642156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642841255) (lf 972874285930905612) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034719) (lf 3408225))) (node (node (node (lf 73735) (lf 13690830855) (lf 73735) (lf 73735)) (node (lf 3422871587) (lf 1026922977138868282) (lf 3422871587) (lf 3422871587)) (node (lf 6778560517) (lf 7305676353091263610912) (lf 6778560517) (lf 6778560517)) (lf 66528037642341)) (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (node (lf 1044936279761125512) (lf 15436021862) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465223) (lf 1071957877793341482) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 30238247673875) (lf 10469965852) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672337) (lf 936823494653018120) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470487) (lf 118761215098948) (lf 52232641470487) (lf 52232641470487)) (lf 3195179)) (node (node (lf 981886983952629915) (lf 102266661453876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515701) (lf 8560226075896518934540) (lf 1515701) (lf 1515701)) (lf 193520556703776) (lf 3260783))) (node (node (node (lf 352267) (lf 15301640199) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 1026932873280389196) (lf 11611185315) (lf 11611185315)) (node (lf 5436399685) (lf 972891879459389472) (lf 5436399685) (lf 5436399685)) (lf 130857656139978)) (node (node (lf 1543675923) (lf 8412490002516081475612) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 7674512142180183867400) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 7674737344151785357360) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 819749697698054188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 8781695088973470040072) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 999917878491463760) (lf 135804116066455) (lf 135804116066455)) (lf 3326271)) (node (node (lf 87971467575436) (lf 981883682330198068) (lf 87971467575436) (lf 87971467575436)) (node (lf 483373) (lf 936830091722784788) (lf 483373) (lf 483373)) (lf 1603338648727339076) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 83571944325144) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 7822338321638029361206) (lf 14966579355) (lf 14966579355)) (node (lf 1564857) (lf 891795194289618966) (lf 1564857) (lf 1564857)) (lf 131407277777123)) (node (node (lf 385041) (lf 8412490000317058220056) (lf 385041) (lf 385041)) (node (lf 12282290339) (lf 14228062292) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 101166210383910) (lf 120410282221763) (lf 120410282221763)) (lf 131407076245678)) (node (node (lf 46732801155093) (lf 7822257242551085383708) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 6272631650169745866760) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 936857586492899398) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 101715631349909) (lf 8634040091381441675308) (lf 101715631349909) (lf 101715631349909)) (node (lf 30239992635415) (lf 972859992279531532) (lf 30239992635415) (lf 30239992635415)) (lf 1558297154224209946) (lf 3473749))) (node (node (node (lf 2483134469) (lf 98963563118603) (lf 2483134469) (lf 2483134469)) (node (lf 10805829789) (lf 918836586081779770) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 936849887898239002) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394278)) (node (node (lf 1695879) (lf 8633913979596758794264) (lf 1695879) (lf 1695879)) (node (lf 11879620745) (lf 983136) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 8560226090190170095654) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 117110136316053) (lf 8634040082585348653084) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 891813890416492552) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 1071978769453793374) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 85232590957989897477251082) (lf 8486322028001467220020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7010591510958326464662) (lf 936849886958714892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122610245099727) (lf 3375461))) (node (node (node (lf 1122439) (lf 14227767307) (lf 1122439) (lf 1122439)) (node (lf 12013838499) (lf 12483231802) (lf 12013838499) (lf 12013838499)) (node (lf 6912860231) (lf 891813892027105312) (lf 6912860231) (lf 6912860231)) (lf 15638257893)) (node (node (lf 9731940489) (lf 1035911484024815640) (lf 9731940489) (lf 9731940489)) (node (lf 58826892337187) (lf 983152) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 972891880130478122) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 8043591158634331406380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369155862660497424) (lf 7674737322161552801800) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441748167) (lf 1044957166320730180) (lf 119311441748167) (lf 119311441748167)) (lf 3244337)) (node (node (lf 18143888236565) (lf 918833287546896436) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 828750302298767380) (lf 1531963) (lf 1531963)) (lf 7181492323) (lf 3408241))) (node (node (node (lf 81000833945388945089052676) (lf 128650377510923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565667) (lf 1035940072535146572) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399625) (lf 972870989006585892) (lf 5436399625) (lf 5436399625)) (lf 1071985919098699946)) (node (node (lf 5570224147) (lf 774704905868115996) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 7010438362724686807048) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712209) (lf 8560226095687728234544) (lf 1712209) (lf 1712209)) (lf 3547567)) (node (node (lf 1253401) (lf 837764095133827116) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 6051198665889813790732) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 8781695128555888640080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260743)) (node (node (lf 2214846491) (lf 98964100350004) (lf 2214846491) (lf 2214846491)) (node (lf 368669) (lf 999917874464931860) (lf 368669) (lf 368669)) (lf 128108474425509) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 100064618266635) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 7305658333195195957270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15571132580)) (node (node (lf 112711552868493) (lf 6346382606463792283672) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056197) (lf 112158240014412) (lf 12148056197) (lf 12148056197)) (node (lf 7047094281) (lf 1044936279626416164) (lf 7047094281) (lf 7047094281)) (lf 62129856897071)) (node (node (lf 10403111059) (lf 7896017197248293535772) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 8191029983444245594120) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192781) (lf 936853188446388286) (lf 62128917192781) (lf 62128917192781)) (lf 3293449)) (node (node (lf 1261025489527668744) (lf 837764096744439852) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1482805) (lf 7010429357724455305228) (lf 1482805) (lf 1482805)) (lf 119311374647448) (lf 3162443))) (node (node (node (lf 1597575) (lf 10469212167) (lf 1597575) (lf 1597575)) (node (lf 53328528793625) (lf 8486466144289054965814) (lf 53328528793625) (lf 53328528793625)) (node (lf 1515697) (lf 8560181045397803286550) (lf 1515697) (lf 1515697)) (lf 131407277777063)) (node (node (lf 385031) (lf 6862999526919656341528) (lf 385031) (lf 385031)) (node (lf 11879637157) (lf 14362280022) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 999900283486847014) (lf 129207314800843) (lf 129207314800843)) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 837755300651417628) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 747672309497905160) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 936859785516154954) (lf 14430150867) (lf 14430150867)) (lf 3211543)) (node (node (lf 119309428072601) (lf 8634103141776224976940) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512784544503578646) (lf 972865489837752332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122060489244826) (lf 3391835))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 8043744288718243676218) (lf 10805780625) (lf 10805780625)) (node (lf 5704818755) (lf 7674737332057157451802) (lf 5704818755) (lf 5704818755)) (lf 1908841)) (node (node (lf 1187857) (lf 918817894920978456) (lf 1187857) (lf 1187857)) (node (lf 12416589961) (lf 1053967665184194660) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 7674638261661448142890) (lf 114362968260748) (lf 114362968260748)) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 10469769244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 1071957875511640072) (lf 12819226795) (lf 12819226795)) (node (lf 186922681532436) (lf 7674737351848366751806) (lf 186922681532436) (lf 186922681532436)) (lf 3162407)) (node (node (lf 102814874558611) (lf 7896044232040197341236) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 936825693676273676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610177917086) (lf 3359079))) (node (node (node (lf 1677795333) (lf 128649974775819) (lf 1677795333) (lf 1677795333)) (node (lf 12013887651) (lf 963882477960216652) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 891800691847757856) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098538)) (node (node (lf 11879456905) (lf 1035911484695953432) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 630578719186059272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 118759605272624) (lf 14027448523) (lf 14027448523)) (lf 25233924200)) (node (node (lf 100615985504407) (lf 810742498980167724) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 972891877848776712) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 999917877820375110) (lf 135804250415303) (lf 135804250415303)) (lf 3522871)) (node (node (lf 2214830101) (lf 954862084565925940) (lf 2214830101) (lf 2214830101)) (node (lf 105015911211163) (lf 909828289731313684) (lf 105015911211163) (lf 105015911211163)) (lf 15772475619) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 126452897726475) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 7527109351664846848054) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 972874286601994262) (lf 12819292335) (lf 12819292335)) (lf 57731273252903)) (node (node (lf 112711552966797) (lf 8633778871607937433624) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565637) (lf 119860995244116) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 7674737337554715590692) (lf 58829979623499) (lf 58829979623499)) (lf 13503516619794991923246)) (node (node (lf 14161240211) (lf 810733702350274588) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 7674539163777948139528) (lf 3288703013) (lf 3288703013)) (node (lf 14027440332) (lf 1071961177267748926) (lf 14027440332) (lf 14027440332)) (lf 3260685)) (node (node (lf 88520954929289) (lf 112161729380396) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740181) (lf 7674512144379207122956) (lf 101716973740181) (lf 101716973740181)) (lf 14564360344) (lf 3391821))) (node (node (node (lf 873787397950718084) (lf 1053936877918584843) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528744465) (lf 125356540198966) (lf 53328528744465) (lf 53328528744465)) (node (lf 1597507) (lf 7305631313796454940698) (lf 1597507) (lf 1597507)) (lf 131407143526567)) (node (node (lf 81605370723245044590002182) (lf 8486313005409049673752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589991) (lf 14630649946) (lf 12416589991) (lf 12416589991)) (node (lf 1053962173398221003) (lf 936839987327434790) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 974947)) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 8560036922513145774088) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 999913478834339920) (lf 14698602707) (lf 14698602707)) (lf 3326231)) (node (node (lf 7969822190145161576596) (lf 1053936878858616876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 828755799320117260) (lf 105015777091751) (lf 105015777091751)) (lf 1826911) (lf 3318163))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 11074117765) (lf 11074117765)) (node (lf 2885984291) (lf 8634058113476532584506) (lf 2885984291) (lf 2885984291)) (node (lf 5704884293) (lf 828753601639006240) (lf 5704884293) (lf 5704884293)) (lf 66528037642343)) (node (node (lf 5435957261) (lf 954846691403137048) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 15301804132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13960323212) (lf 118759605223466) (lf 13960323212) (lf 13960323212)) (lf 8121147479)) (node (node (lf 7822230220957683957892) (lf 1053928082765594652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 8191210127429340741640) (lf 16040583343) (lf 16040583343)) (node (lf 14295908500) (lf 999907975236206660) (lf 14295908500) (lf 14295908500)) (lf 3309863)) (node (node (lf 120409073868947) (lf 8633913994989921583156) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515703) (lf 8560181039900245147660) (lf 1515703) (lf 1515703)) (lf 193520556818512) (lf 3441003))) (node (node (node (lf 684626317392527492) (lf 1106016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357404707) (lf 13690994764) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035945575395639430) (lf 7674737335355692335136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407411962027)) (node (node (lf 14027202705) (lf 6641602571436743295004) (lf 14027202705) (lf 14027202705)) (node (lf 129204227498147) (lf 828743704423596040) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 7305766433879904206896) (lf 13893198023) (lf 13893198023)) (lf 3227907)) (node (node (lf 118209782145171) (lf 8043600165833586163756) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 999917873659625480) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 972891882277961802) (lf 135804653068487) (lf 135804653068487)) (lf 3244351)) (node (node (lf 88521223348365) (lf 963869283820683316) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 1044936278552674324) (lf 104466155389082) (lf 104466155389082)) (lf 15772442787) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 1026904284635267079) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 8486340043499488362550) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 118759605059606) (lf 860289795624386718) (lf 860289795624386718)) (lf 65427854647335)) (node (node (lf 918828892453732493) (lf 6641602569237720039448) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10847144907794593103878) (lf 128657088397396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 828755801064947750) (lf 113813212455107) (lf 113813212455107)) (lf 131407344877742)) (node (node (lf 29139004497941) (lf 7896026204447548293148) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 7674566185375712411656) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027423888) (lf 14497022020) (lf 14027423888) (lf 14027423888)) (lf 3211535)) (node (node (lf 119307280507017) (lf 954857686519414828) (lf 119307280507017) (lf 119307280507017)) (node (lf 99517749035156) (lf 8781316788803793485836) (lf 99517749035156) (lf 99517749035156)) (lf 50033349713947) (lf 3342673))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 2483101701) (lf 2483101701)) (node (lf 10625756950164884619280) (lf 12214796342) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570617411) (lf 101165405077530) (lf 5570617411) (lf 5570617411)) (lf 131407143297191)) (node (node (lf 1695889) (lf 98966247473176) (lf 1695889) (lf 1695889)) (node (lf 15637880999) (lf 15704342624) (lf 15637880999) (lf 15637880999)) (node (lf 44535388921925) (lf 972886382303821862) (lf 44535388921925) (lf 44535388921925)) (lf 811059)) (node (node (lf 117108525703317) (lf 954848890963263516) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 7674638242969750470664) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 127557845844072) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 1269787) (lf 11543707692) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 101164465553420) (lf 105015642841239) (lf 105015642841239)) (lf 52232909938767) (lf 3440993))) (node (node (node (lf 188423) (lf 13690830859) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 125356808634426) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 7305703374689027883040) (lf 55531042086981) (lf 55531042086981)) (lf 7584161893)) (node (node (lf 3288604689) (lf 8486484142194890063896) (lf 3288604689) (lf 3288604689)) (node (lf 1044936280432230536) (lf 128650914431082) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6376005711) (lf 7453376411968333201450) (lf 6376005711) (lf 6376005711)) (lf 7986667575)) (node (node (lf 30238650343447) (lf 6862999537914772619308) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369121227842879504) (lf 118756383162376) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 1044949469739221060) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 981886983818403986) (lf 7896125296833490157620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 999917873928060940) (lf 12416622745) (lf 12416622745)) (lf 1859683) (lf 3285391))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 125358016593996) (lf 12148056227) (lf 12148056227)) (node (lf 7047012421) (lf 999917875270238240) (lf 7047012421) (lf 7047012421)) (lf 130857656139946)) (node (node (lf 1812111379) (lf 8486276978811053899804) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 972858892499451912) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 972886382974910512) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 100067101294636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 5534689831825006821388) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1044953874765250640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 86321998758028) (lf 119858847760436) (lf 86321998758028) (lf 86321998758028)) (node (lf 483357) (lf 7674737328758622568468) (lf 483357) (lf 483357)) (lf 1603338648727339044) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 83571944390680) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 112162400469046) (lf 12819095703) (lf 12819095703)) (node (lf 12819243169) (lf 936831191234412566) (lf 12819243169) (lf 12819243169)) (lf 128108608643271)) (node (node (lf 647185) (lf 8633850929201975492632) (lf 647185) (lf 647185)) (node (lf 12282355879) (lf 119861129461846) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 891813892429758502) (lf 129206375243971) (lf 129206375243971)) (lf 1076488969238724782)) (node (node (lf 46732801187861) (lf 7896044218846057807900) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470564) (lf 7305649318299359805448) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933395) (lf 118760544862278) (lf 5704933395) (lf 5704933395)) (lf 3326223)) (node (node (lf 119307817394325) (lf 117659287601196) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307581975) (lf 828747003226963980) (lf 34638307581975) (lf 34638307581975)) (lf 1558295504352788506) (lf 3490133))) (node (node (node (lf 4630618117) (lf 12080021511) (lf 4630618117) (lf 4630618117)) (node (lf 10805829785) (lf 112162668904506) (lf 10805829785) (lf 10805829785)) (node (lf 15235342531) (lf 118759605092378) (lf 15235342531) (lf 15235342531)) (lf 8781695141208057757862)) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (node (lf 15637815461) (lf 1035953266137808996) (lf 15637815461) (lf 15637815461)) (node (lf 1495239061920104516) (lf 1044953871946678310) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023635)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 936849886690279432) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 1071984267011932264) (lf 186922681647172) (lf 186922681647172)) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 819754095744565300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 118759604977676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245099679) (lf 3391845))) (node (node (node (lf 1237127) (lf 117656804655190) (lf 1237127) (lf 1237127)) (node (lf 15235063971) (lf 8486457149184428113996) (lf 15235063971) (lf 15235063971)) (node (lf 6912925767) (lf 118759605141536) (lf 6912925767) (lf 6912925767)) (lf 15638249700)) (node (node (lf 10805715085) (lf 83570937561112) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 5460866824533992112136) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8560226092389193351210) (lf 7449731147) (lf 7449731147)) (lf 135805122822326)) (node (node (lf 84023517546408279848181766) (lf 810742497369554988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 972886380290555912) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 1071984262045827140) (lf 119311441748119) (lf 119311441748119)) (lf 3309873)) (node (node (lf 18143888236557) (lf 112162266251316) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 7305631310497920057364) (lf 4228341787) (lf 4228341787)) (lf 15504023779) (lf 3441009))) (node (node (node (lf 81000834017446539126980612) (lf 15704342539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436579) (lf 126457528238156) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047012361) (lf 972874287541518372) (lf 7047012361) (lf 7047012361)) (lf 1957999)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 675614715459846152) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223439) (lf 999917876343980080) (lf 6510223439) (lf 6510223439)) (lf 3178761)) (node (node (lf 18143619768341) (lf 8412553061706957799468) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 6124985642184786214924) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1044957173837004894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293511)) (node (node (lf 2214846487) (lf 12080382004) (lf 2214846487) (lf 2214846487)) (node (lf 1423169371576303644) (lf 828750302432985110) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 15571132642) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 828755799991205910) (lf 12819325111) (lf 12819325111)) (lf 1892455)) (node (node (lf 95118293049477) (lf 6715317487938654404632) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369412773) (lf 13691125836) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857080344584) (lf 1071957877390688292) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 61030076833839)) (node (node (lf 12013723795) (lf 8412526031313100505116) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 8781325793804024987656) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 118760007991358) (lf 7584096337) (lf 7584096337)) (lf 3178765)) (node (node (lf 88520954929301) (lf 102266124582956) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187621) (lf 666609715228344332) (lf 3557187621) (lf 3557187621)) (lf 119311374647448) (lf 3195211))) (node (node (node (lf 1335443) (lf 10469212171) (lf 1335443) (lf 1335443)) (node (lf 18143888220177) (lf 117659958689846) (lf 18143888220177) (lf 18143888220177)) (node (lf 1515681) (lf 8781541974282720559126) (lf 1515681) (lf 1515681)) (lf 135805324288199)) (node (node (lf 385055) (lf 7527082313574408159256) (lf 385055) (lf 385055)) (node (lf 12416508069) (lf 125358956118106) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 1044936279760633894) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792662138960)) (node (node (lf 99516071190675) (lf 102265050841116) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 7305658325498614562824) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1044946176573243466) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 119309428007049) (lf 1026915281094344748) (lf 119309428007049) (lf 119309428007049)) (node (lf 11437512784544503480342) (lf 972867688861040652) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 122060489179290) (lf 3440987))) (node (node (node (lf 10000343173) (lf 1026922976333217799) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 8412679170193105797178) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6778560579) (lf 999917874867585050) (lf 6778560579) (lf 6778560579)) (lf 62129454243941)) (node (node (lf 1140957193) (lf 112160387203096) (lf 1140957193) (lf 1140957193)) (node (lf 15637881009) (lf 128658162139236) (lf 15637881009) (lf 15637881009)) (node (lf 114362968260748) (lf 972874287944171562) (lf 114362968260748) (lf 114362968260748)) (lf 135255098540210)) (node (node (lf 7822122132367603810436) (lf 8634103132980131954716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 855758700554993672) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 8560181067388035842110) (lf 119311307530389) (lf 119311307530389)) (lf 3211559)) (node (node (lf 120407060603027) (lf 837768493180338228) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 118756651597836) (lf 12416639157) (lf 12416639157)) (lf 122609909481630) (lf 3457383))) (node (node (node (lf 9739988966106397196292) (lf 9060614240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 119860458373196) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 936836688792551456) (lf 127008023109831) (lf 127008023109831)) (lf 1630363545428901930)) (node (node (lf 14026940553) (lf 1053925883742339096) (lf 14026940553) (lf 14026940553)) (node (lf 102816082665643) (lf 7305541231908302716936) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 999900284157935664) (lf 14027448519) (lf 14027448519)) (lf 3162371)) (node (node (lf 118208171548823) (lf 98967589650476) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 8191291192222633558024) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1044953874094161990) (lf 119311441649815) (lf 119311441649815)) (lf 3178813)) (node (node (lf 88521223397525) (lf 954862085102796852) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 936849887495585812) (lf 102816351084699) (lf 102816351084699)) (lf 15504007363) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 7822257256844736544822) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 891813891356016662) (lf 12819292319) (lf 12819292319)) (lf 56631493189671)) (node (node (lf 774704907479523460) (lf 702645112269930520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229436549) (lf 14227865684) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 972886382169604132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994831)) (node (node (lf 7748434236364146507923) (lf 810733702887145500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 828750301493461000) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 108863999754308) (lf 114912791199888) (lf 114912791199888)) (lf 3293453)) (node (node (lf 101715631349911) (lf 7896161321232462676012) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 972858892767887372) (lf 99517816152213) (lf 99517816152213)) (lf 1794139) (lf 3440973))) (node (node (node (lf 1089541) (lf 94565516541963) (lf 1089541) (lf 1089541)) (node (lf 10625473221738958618640) (lf 126456051843126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 828753601236353050) (lf 4765294659) (lf 4765294659)) (lf 127008828350631)) (node (node (lf 1187975) (lf 8633886957998994522136) (lf 1187975) (lf 1187975)) (node (lf 11879637129) (lf 14630715482) (lf 11879637129) (lf 11879637129)) (node (lf 1053962173263995074) (lf 118758396428326) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 974931)) (node (node (lf 117110136283283) (lf 8412670146501176623132) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 7305676339897124077576) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1044949475108126800) (lf 14430134467) (lf 14430134467)) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 128654404042796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 972870987395973132) (lf 105015777091735) (lf 105015777091735)) (lf 53332690034775) (lf 3342687))) (node (node (node (lf 11074183301) (lf 12482723851) (lf 11074183301) (lf 11074183301)) (node (lf 3422855203) (lf 119859250413626) (lf 3422855203) (lf 3422855203)) (node (lf 6778626117) (lf 7305658338692754096160) (lf 6778626117) (lf 6778626117)) (lf 7584161895)) (node (node (lf 2214731785) (lf 954846691940007960) (lf 2214731785) (lf 2214731785)) (node (lf 1044936280432230564) (lf 1053968764695822438) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695823) (lf 999900283755282474) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 7822230220957885309060) (lf 128653330300956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 8560145008904202862600) (lf 1450033) (lf 1450033)) (node (lf 14497259668) (lf 1044943972181000260) (lf 14497259668) (lf 14497259668)) (lf 3326247)) (node (node (lf 837756402579759250) (lf 837768494254080052) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639129) (lf 972888579582279692) (lf 12416639129) (lf 12416639129)) (lf 193520556818464) (lf 3457387))) (node (node (node (lf 106507) (lf 786443) (lf 106507) (lf 106507)) (node (lf 55528894275589) (lf 8486529206778466173004) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575865442438) (lf 972886381901168672) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407411765419)) (node (node (lf 7674638256168252833928) (lf 6862963500321660567580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167038635) (lf 666607516205088776) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 936845484885573680) (lf 14966972619) (lf 14966972619)) (lf 3260675)) (node (node (lf 118209782210711) (lf 8412535047308448284716) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 1044953869933412360) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 8560226109981379395658) (lf 122609976533143) (lf 122609976533143)) (lf 3277119)) (node (node (lf 720662262378037388) (lf 117659824472116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816283967642) (lf 1071957876316946452) (lf 102816283967642) (lf 102816283967642)) (lf 8634112179769926238370) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286984699928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8633913996089433210934) (lf 10671579287) (lf 10671579287)) (node (lf 12819308721) (lf 1044936278686892054) (lf 12819308721) (lf 12819308721)) (lf 108203214782563847118798918)) (node (node (lf 139275) (lf 7822194189957278826520) (lf 139275) (lf 139275)) (node (lf 10847144912193109417990) (lf 116556286525524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 828759099599880230) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 972865489569316872) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 122058139484228) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 119309428007063) (lf 116559775957036) (lf 119309428007063) (lf 119309428007063)) (node (lf 101167217803412) (lf 828744804203675660) (lf 101167217803412) (lf 101167217803412)) (lf 1558297154224275530) (lf 3391829))) (node (node (node (lf 4630585349) (lf 1035926879402246196) (lf 4630585349) (lf 4630585349)) (node (lf 10625756950164750401552) (lf 918836585008037946) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6644359235) (lf 891813891624452122) (lf 6644359235) (lf 6644359235)) (lf 135805189808295)) (node (node (lf 1302663) (lf 7822257240352062128152) (lf 1302663) (lf 1302663)) (node (lf 15637733513) (lf 8053981280) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 8560181054193896308774) (lf 44535388921869) (lf 44535388921869)) (lf 679987)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468967) (lf 972874285662470152) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 130856380727406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293467)) (node (node (lf 85231410240267290920763402) (lf 7896026217641687826484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 891813890684928012) (lf 105015642742935) (lf 105015642742935)) (lf 105784551419033653416149022) (lf 3490145))) (node (node (node (lf 319495) (lf 1053958868151468043) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 1053944575440011322) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 972874287273082912) (lf 55531042021381) (lf 55531042021381)) (lf 8121032805)) (node (node (lf 5436088337) (lf 119856968712216) (lf 5436088337) (lf 5436088337)) (node (lf 1044936280432214152) (lf 15704391786) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449747535) (lf 7674737340853250474026) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 47832447000599) (lf 7527082324569524437036) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126800) (lf 1044909887320522760) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65427317907479) (lf 122060286967876) (lf 65427317907479) (lf 65427317907479)) (lf 3178801)) (node (node (lf 981886983952621714) (lf 918833286473154612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 1044953870201847820) (lf 12416622745) (lf 12416622745)) (lf 6913040483) (lf 3309935))) (node (node (node (lf 1155085) (lf 126452897874022) (lf 1155085) (lf 1155085)) (node (lf 15369281699) (lf 8634112166567665778764) (lf 15369281699) (lf 15369281699)) (node (lf 4765294601) (lf 1044953871544025120) (lf 4765294601) (lf 4765294601)) (lf 130857655943338)) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 5903633718300100444168) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 8560181059691454447664) (lf 16040845519) (lf 16040845519)) (lf 3482023)) (node (node (lf 7896026205551489900678) (lf 7527109346167288709164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 5682263784414951669772) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1071975472529522768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211591)) (node (node (lf 87971467526284) (lf 1035926877187604532) (lf 87971467526284) (lf 87971467526284)) (node (lf 434221) (lf 972886381095862292) (lf 434221) (lf 434221)) (lf 1603336999258325028) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 1053928081825431559) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 954863184077553718) (lf 14966579351) (lf 14966579351)) (node (lf 1564849) (lf 1071939182068793366) (lf 1564849) (lf 1564849)) (lf 128108608643239)) (node (node (lf 253963) (lf 774702706307989528) (lf 253963) (lf 253963)) (node (lf 15503581351) (lf 125358687682646) (lf 15503581351) (lf 15503581351)) (node (lf 129207314784459) (lf 909828290939273254) (lf 129207314784459) (lf 129207314784459)) (lf 62129856913489)) (node (node (lf 46732801122309) (lf 8412553052910864777244) (lf 46732801122309) (lf 46732801122309)) (node (lf 96768634470540) (lf 7674584199774221926408) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 999907981276201030) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 119307280490633) (lf 119858310889516) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424633159703) (lf 7305604284502109274124) (lf 65424633159703) (lf 65424633159703)) (lf 122610245001371) (lf 3359063))) (node (node (node (lf 2483200005) (lf 12080701492) (lf 2483200005) (lf 2483200005)) (node (lf 88521223381137) (lf 7896161328929044070458) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 1044936278955327514) (lf 14161633475) (lf 14161633475)) (lf 9076843046387410583718)) (node (node (lf 1695903) (lf 7822338305145354944536) (lf 1695903) (lf 1695903)) (node (lf 12416491657) (lf 1035953266674679908) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104460) (lf 8781695105466144456742) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603)) (node (node (lf 117108525670533) (lf 8486484144393913319452) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 118759604944904) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 891817184522174526) (lf 186922681647124) (lf 186922681647124)) (lf 3244321)) (node (node (lf 87421711769747) (lf 100067638165556) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925142) (lf 999900281742016524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610177982670) (lf 3424613))) (node (node (node (lf 1368199) (lf 1053959967663112203) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 8634031101774372962380) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 999900283084193824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925227)) (node (node (lf 11879456909) (lf 10201333784) (lf 11879456909) (lf 11879456909)) (node (lf 58827831894059) (lf 6051162634893771505672) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 999917875941326890) (lf 6375989319) (lf 6375989319)) (lf 206716307161192)) (node (node (lf 84023517546408279781031942) (lf 8412526040109193527340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 8191246156226359771144) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 8560199086184591867974) (lf 122610110881991) (lf 122610110881991)) (lf 3391797)) (node (node (lf 2214830107) (lf 954862083492184116) (lf 2214830107) (lf 2214830107)) (node (lf 34638576050203) (lf 828753600833699860) (lf 34638576050203) (lf 34638576050203)) (lf 15772459235) (lf 3457393))) (node (node (node (lf 81000834017453136196747268) (lf 1106032) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148121765) (lf 1053954470507790412) (lf 12148121765) (lf 12148121765)) (node (lf 7047094341) (lf 936849888569327652) (lf 7047094341) (lf 7047094341)) (lf 62129856929895)) (node (node (lf 10403094675) (lf 6862999529118679597084) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 7305586267904576503816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965263) (lf 1044953872617766960) (lf 7583965263) (lf 7583965263)) (lf 3211529)) (node (node (lf 13745439023113) (lf 8486340038001930223660) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 6272559594774731063308) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1071984269159415912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342663)) (node (node (lf 4228128799) (lf 1026919679140855860) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 7305631311597431685142) (lf 1564735) (lf 1564735)) (lf 127558718603428) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 117656804573195) (lf 548871) (lf 548871)) (node (lf 4228112407) (lf 12080513076) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 828759098526138390) (lf 12819325103) (lf 12819325103)) (lf 61029942616135)) (node (node (lf 112710479093893) (lf 7822122132363240767512) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369281669) (lf 13691191372) (lf 15369281669) (lf 15369281669)) (node (lf 1477237857751449608) (lf 936838887815807012) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 8486313007608072929308) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 828747002958528520) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 999903583229689918) (lf 62128917192721) (lf 62128917192721)) (lf 3195149)) (node (node (lf 84122774184073) (lf 918828889500385324) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 7305577262904345001996) (lf 3557072917) (lf 3557072917)) (lf 119311374647448) (lf 3260747))) (node (node (node (lf 1597587) (lf 810742494416699403) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (node (lf 1450145) (lf 972891878788300822) (lf 1450145) (lf 1450145)) (lf 128108608413863)) (node (node (lf 647199) (lf 7822230218754297856024) (lf 647199) (lf 647199)) (node (lf 11208532105) (lf 126458467762266) (lf 11208532105) (lf 11208532105)) (node (lf 981897982156300482) (lf 1071957877524906022) (lf 981897982156300482) (lf 981897982156300482)) (lf 1657386792662138928)) (node (node (lf 117108257235091) (lf 8486421093999130017820) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 7674593206973476683784) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1071967774337515594) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 6789122479188201341064) (lf 125355869110316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 828753600296828940) (lf 101717107957927) (lf 101717107957927)) (lf 120410617757850) (lf 3473755))) (node (node (node (lf 11074084997) (lf 1053944574500093963) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 8634040099078023069754) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 7305649331493499338784) (lf 55530505150531) (lf 55530505150531)) (lf 66527500755045)) (node (node (lf 2214731789) (lf 8412670144302153367576) (lf 2214731789) (lf 2214731789)) (node (lf 15637815433) (lf 125352379547748) (lf 15637815433) (lf 15637815433)) (node (lf 114362968260748) (lf 909828291207708714) (lf 114362968260748) (lf 114362968260748)) (lf 2023543)) (node (node (lf 7822230220957885309074) (lf 125354795368476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 7305766411889671651336) (lf 12819226791) (lf 12819226791)) (node (lf 14497259730) (lf 936857579513495620) (lf 14497259730) (lf 14497259730)) (lf 3227943)) (node (node (lf 120409073885339) (lf 8412553066105004310580) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 7674737324360576057356) (lf 12416639157) (lf 12416639157)) (lf 1004422578034032798) (lf 3359083))) (node (node (node (lf 10268778629) (lf 7516979211) (lf 10268778629) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 112157703012428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 1044923081460056096) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630361895557480490)) (node (node (lf 11879587985) (lf 83570937692184) (lf 11879587985) (lf 11879587985)) (node (lf 129204361732267) (lf 7674476113383164837896) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 1044936280431722544) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 118209782161559) (lf 7822239236948668891180) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450129) (lf 8560226073697495678984) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 8560289158177139441734) (lf 135804250415255) (lf 135804250415255)) (lf 3162431)) (node (node (lf 88521223397517) (lf 116560312827956) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 118759605043220) (lf 104466155454634) (lf 104466155454634)) (lf 15504007331) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 963853892201398296) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 837769592691966006) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 909828289865531414) (lf 105015911309487) (lf 105015911309487)) (lf 65428391780423)) (node (node (lf 918820095555379332) (lf 702645112806801432) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 972891879727824932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994799)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (node (lf 3288702989) (lf 720650711733633032) (lf 3288702989) (lf 3288702989)) (node (lf 114912791199888) (lf 111063023042628) (lf 114912791199888) (lf 114912791199888)) (lf 3326221)) (node (node (lf 119307817394327) (lf 8412670155297269645356) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167217918116) (lf 8191020978444014092300) (lf 101167217918116) (lf 101167217918116)) (lf 52232909905995) (lf 3457357))) (node (node (node (lf 872488965) (lf 11543085063) (lf 872488965) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 128655075131446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 828755800259641370) (lf 5033730115) (lf 5033730115)) (lf 135805726941383)) (node (node (lf 1302673) (lf 810731503327019032) (lf 1302673) (lf 1302673)) (node (lf 15637815463) (lf 15301640288) (lf 15637815463) (lf 15637815463)) (node (lf 1053962173398212802) (lf 1044926379994939430) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974899)) (node (node (lf 86321931657349) (lf 8634031075386093895708) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243499) (lf 792708305771692040) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1071971072872398928) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 7969822190145161576584) (lf 94566053969964) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 828759097855049740) (lf 101717107859607) (lf 101717107859607)) (lf 53332690034767) (lf 3375457))) (node (node (node (lf 1105927) (lf 112157702848523) (lf 1105927) (lf 1105927)) (node (lf 2886000675) (lf 12483035194) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 828755800662294560) (lf 6778691653) (lf 6778691653)) (lf 8121032807)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881714614408) (lf 126451891175526) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 1044936280029069354) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 1237015) (lf 10469900316) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 891787497708224520) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1044946171204288580) (lf 1761367) (lf 1761367)) (lf 3162411)) (node (node (lf 981871590655615122) (lf 837768494790950964) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639129) (lf 972891878117212172) (lf 12416639129) (lf 12416639129)) (lf 1585320401457250336) (lf 3506539))) (node (node (node (lf 221195) (lf 125351842578443) (lf 221195) (lf 221195)) (node (lf 10773132750418740527108) (lf 1026932872743518284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489704943750) (lf 8560181050895361425440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 129207851638955)) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 7305577260705321746440) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 118759067516976) (lf 16040714443) (lf 16040714443)) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 8633895976193365557292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 8560289124092278980616) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 8781587038866296668234) (lf 135804653068439) (lf 135804653068439)) (lf 3309887)) (node (node (lf 87971467575444) (lf 981883681256456244) (lf 87971467575444) (lf 87971467575444)) (node (lf 483381) (lf 891794094777991188) (lf 483381) (lf 483381)) (lf 1876069) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 837769593765707830) (lf 12819095707) (lf 12819095707)) (node (lf 12819308705) (lf 1071957876451164182) (lf 12819308705) (lf 12819308705)) (lf 108203214782563847118798886)) (node (node (lf 253969) (lf 8043555118842196099096) (lf 253969) (lf 253969)) (node (lf 88859811120685952352403462) (lf 14227996756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 855785095410728998) (lf 129206509478091) (lf 129206509478091)) (lf 131407344681134)) (node (node (lf 46730922074117) (lf 7527109337371195686940) (lf 46730922074117) (lf 46730922074117)) (node (lf 97318390243469) (lf 8560009900915381501960) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 127555697705028) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 88520954912905) (lf 8412679162496524402732) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 7305586270103599759372) (lf 1499191) (lf 1499191)) (lf 1558297154224275482) (lf 3424597))) (node (node (node (lf 1409392645) (lf 1053941275965161483) (lf 1409392645) (lf 1409392645)) (node (lf 88521357631641) (lf 8412634134196832010298) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 909828290133966874) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 8412553050711841521688) (lf 1433735) (lf 1433735)) (node (lf 12416589989) (lf 917600) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 972891879862042662) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770)) (node (node (lf 117108257235077) (lf 8412679153700431380508) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449600047) (lf 101164197117960) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1044957171689521246) (lf 1744981) (lf 1744981)) (lf 3326235)) (node (node (lf 85232590831888008332066826) (lf 819754094670823476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 909828289194442764) (lf 135802505322647) (lf 135802505322647)) (lf 12913153249393756454942) (lf 3514795))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 12483166266) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 101165807730720) (lf 6912794691) (lf 6912794691)) (lf 8121098345)) (node (node (lf 5436219409) (lf 1026904284635856920) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 15704457322) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8560181056392919564330) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 7822230229749414133804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 1071931485487398920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 127557845188676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211569)) (node (node (lf 1286173) (lf 8486421107193269551156) (lf 1286173) (lf 1286173)) (node (lf 1515673) (lf 828744804740546580) (lf 1515673) (lf 1515673)) (lf 7181475939) (lf 3342703))) (node (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499043) (lf 1035940071998275660) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094343) (lf 828753601907441700) (lf 7047094343) (lf 7047094343)) (lf 129207784521898)) (node (node (lf 3422740499) (lf 774704905331245084) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 828744803935240200) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8781650092566125297862) (lf 972891880533131312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 7822257251347178405932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 5903624713299868942348) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 8560289163674697580624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227975)) (node (node (lf 1302559) (lf 98963563479092) (lf 1302559) (lf 1302559)) (node (lf 434205) (lf 972891878654083092) (lf 434205) (lf 434205)) (lf 1603338648727093284) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 1053928081825431563) (lf 1204359) (lf 1204359)) (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 1564833) (lf 7674737329858134196246) (lf 1564833) (lf 1564833)) (lf 135805726957799)) (node (node (lf 385035) (lf 774702706844860440) (lf 385035) (lf 385035)) (node (lf 15503646887) (lf 126458199326806) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439491) (lf 936849888703545382) (lf 120410416439491) (lf 120410416439491)) (lf 62129856913457)) (node (node (lf 83417800140907063963435012) (lf 8633913981795782049820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 972867688592605192) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107586627) (lf 1044943977549987910) (lf 6107586627) (lf 6107586627)) (lf 3227925)) (node (node (lf 119309428007061) (lf 94566053838892) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579116744491030) (lf 828750301761896460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120410684874907) (lf 3424599))) (node (node (node (lf 4630683653) (lf 12080021515) (lf 4630683653) (lf 4630683653)) (node (lf 10805813401) (lf 8634031091878768312378) (lf 10805813401) (lf 10805813401)) (node (lf 15235375299) (lf 1071957876719599642) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266164902)) (node (node (lf 1695919) (lf 8412634115505134338072) (lf 1695919) (lf 1695919)) (node (lf 15637880997) (lf 126459138850916) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082829) (lf 828759099868315690) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 117110136348821) (lf 119857237147676) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 999900281473581064) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 1044939574134472766) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277089)) (node (node (lf 102815008792731) (lf 7527109350565335220276) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 1044936278015803404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1004422578034032798) (lf 3457381))) (node (node (node (lf 1630343) (lf 1053962166686400523) (lf 1630343) (lf 1630343)) (node (lf 12013854883) (lf 954875278705459276) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1044936279357980704) (lf 118211393151171) (lf 118211393151171)) (lf 61030076604459)) (node (node (lf 14026940557) (lf 1026904285441196056) (lf 14026940557) (lf 14026940557)) (node (lf 90067113590792198824411146) (lf 6272523563778688778248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 909828291610361904) (lf 7449731143) (lf 7449731143)) (lf 206716307161192)) (node (node (lf 100615582834835) (lf 8486313016404165951532) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450159) (lf 8560181037701221892104) (lf 1450159) (lf 1450159)) (node (lf 135804653084887) (lf 972891882009526342) (lf 135804653084887) (lf 135804653084887)) (lf 3359031)) (node (node (lf 15944730714125) (lf 8412670159695316156468) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 828755799856988180) (lf 105015911276715) (lf 105015911276715)) (lf 15369789635) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 917515) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 1053954471044661324) (lf 11611185285) (lf 11611185285)) (node (lf 5436383241) (lf 118759605174308) (lf 5436383241) (lf 5436383241)) (lf 62129856929871)) (node (node (lf 12013707411) (lf 7527082315773431414812) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 7674521149379438624776) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1071975470382039088) (lf 6510223437) (lf 6510223437)) (lf 3227913)) (node (node (lf 18143619768329) (lf 8633913990591875072044) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 6493920523659648335884) (lf 12550824083) (lf 12550824083)) (lf 119311441764505) (lf 3457353)) (node (node (lf 6375612447) (lf 125356405981236) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 972867689532129302) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 127558718603428) (lf 83571943604235))))))
set_option maxRecDepth 524288 in
private def p27846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3946cf4eb781d236926c6c05d1b190a8602e82a088d3017c234416f80b605ba0bac05b02e905de02d817682e7016c0b9417180b605c2235c05f08d511b602f846c88cf017c2334db5886e36d26c0c05d1b013ad61a58e648e9f1d3c170418d80b6083c0c6816e9cdb39b40324e1f841e016c0c28e1e836b01bc07981d903693ace2f4802a9ca315942a34e37819e39423a8ce370ea13ac60bc8ddd808601646ee4eaf803e009c23445b38b6639de73b84029d5b084c122446f80be11ba755c0e90a2138a6392876a8edf170c2e2852b0b4d1d2e3d5876e8e6b1cd43a547898ee61e22709ce1305b638a2754c06d01920c3401c80769d4f086474e4ea5841e030238bc3450d350a4e02a829280d7016403540ab8e2e02aa751c055073638ba750c0eb1d3f13940604e9d81d63a6e27380c09d330d7c0604e9780e2395a3bac72f0ee93a561e783ba8e2702ac3c287128f271e4c1194e7f886239fa717ce2f01553a4e1968e129d2303ac74847858ff21e12748c33901813a3e07382449c6302ac71881589d1b0ed42094e8b80ba0cec0604e87840601bc7434e8987363872743c0f50736395a742c02f00f53a0e37f87528e371c6c0554e8180a205fc0ac4e7f8cbe1242464c17f11911c4638880aa9c2b38541494e779cee02aa3f1c7fb0fc61ada73ec0510066019273dc17f019a0c9c70e4e7980a2383270ec0511c761eac3a58291001e001470e4e3b80a21c0c3948e3a9c5f38bc14a4e778e2e1db63e9876c9c4302ac71082329ceb1c9439846e9802a02ac37486e69ce7016c10e856102e139c612b831c8efb1dcc3be47358f561cd2723ce47015539be38980aa9cdb396c1164e6b8dfe1c22727c51d0b5a165a4f0c5ad155d0b7e03882de9193014406681fb045a055c3c9c7250e791c3e3c987730e1d22b606e83171c9d1bce37987929117222c45689e1022a2422445c88b02260464497488b9192046c4454e698afa063c2b94e058a32381237bc6f70f35372618b81f48f471fec3d147ed8fde1fb238cc71901551e563fd87948e9f1d3c6e483529ccf085c2094e2d81b638b2732c4e90181398e27a85c29c8b03647224e0b815e382a730c05b04360eb40b74e5f8fee1d3a72ec24f0c220a5a3a3c7e70e8d396e39e86ff8fce1bfa728c0551ca139660bf822c9caf014c0558e3102b9395605e84129ca71d4471b83549ca300c403247078ff21c1a727c04b011938fe0388055049e38fc17087451c9b1fe43a84e2f9c5e1d1a725c0551c7d39260fc81db015601e4723c7110fee1c12722c0430119390e021804503e51bce05586f30e351c5638a80aa8eef1f9c3bb4e418e961eac3bd4e3f849e0a4a71ec4310aa611726e2c0451b8938ee032800302ad0d5e1ab80aa9c7301dc1a987071c6f1fe43ab4e3589c60302719ce3101551d6e3ad80aa8e4b1f9c3924e318e4a38be3f387148eb71c5c6e0815686af1c641ab86f18de21d6a716c1eb1c151c863fb87209c57014c01980cd02fe383603280ab1c1a1bea399c7d30e6538a66e583529c4f08040ab47438fee1d0a397c7f90e5d389612b82fc8ddf02ac39786e98ff21c4a003c1b70e5e1ccc37486ef0e261e1c05580070919388e069822d0156388670687389c3f03ec0b747278e4e1f4c3a44e1d82ae019470dc7210fee1bea38ec7f90e3938660698e0e9c2f1bc43a547c98ff61f2270ac74b01561bc438c4e13849e0a42708c10303a9383e1a980ab0eaa38363fb87109c1701240464e09815e1f7605884128deb1bd43ee4ddd81b201aa3b1c2851ba11be628286571bb9098637c876284bf097c13086c49c0f0fcc4784e058a7a380e3cd86e10def1bdc3f94e0182ce0efa6ffc08109951d763fd875c9bfb0dbc1c84dfb84b600aa6fcc7970a791d7e3fe875e9bef08f46fac13303dd37ce291857f026615226f8c15507451f963f286b68f2f1fbc3cb4def8216042436247a18ffa1e823cec7fd0f3937b61f483eb06fa0bda6f5c025004e17b26f4c265068a0bda6f3c241010207c26f2c6d302aa155a6f1c34305e937861a082f69bbf12742604ddd8dba144e2e587ed0fde1eca285c50b0166144a677c5170a752f165e2830d19dd376e12c825707d937661f483ed04ae375e1a182f68ad315b42b4810c9bab0e3407f81429b4310dc6d04dd389d610dc2574dd187a20e3a53cc0fb028529de30d86c494e329c453b86450ca229e253bca830c8e29da538ca7114de192c5364dcf96c611dc5ad4dcd86aa372e3a18dc98fee1d523b3c7f70ecd371e05980bd0489371602c80e1032e01aa6e1c7791b831f4c3934dbf88d236f630d86250d8936ee1b8838e9b73084c2e14db7817200aa12dc25904b61b122bac6d50aea017c27584689b6b017c27584669b67068c2c54db189ea03026d7c2130b7d36b6070820f031609126d5c0e100b206840354da98336162a6d3c0fb0289369627385109b470cfc34c4da189d6129a2bdc57b0d7615d22e0c4e70a2202bc2e145bd8b8202f42de4d9f89ca14426cec21309ce170a6cdc4e508cd3666146827b0055365e12e82f49b2b1b7c2f98d938fd61eee3fd87ba9b231b0c35d8215042e0ef26c7c48b0b3536363198d809b17040408581ee9b131b2c3704d878216073a6c2c6cd0dc1360e29385290055360612e8341054135fe2d6851d0b2929a6280850514d1) (q (ReplayFast.packedGroup 6 0x1fac3dd85f09ffb1b2436e4ffb8a463fe636c86c48d671acc1c44ff7889e3fd62eb85f09fe70f246fe4ff1889a19542f84fef8ca617d62278f5c8a731ac429c85f48f73127426447ad8bae1ee43d686609fdb19f42ec86609fd7022c18e4fe996423f9e64c847519353f966498c9d0cbe329a3edc7b70fb53f8e08783889fc309f418c4fdf84fa0e527eec79b0a753f6e2458d7e9fb3175c2f94595891616527ebc5190a7937c63698df08feb122c33346198c321b12130c6cd07461b8413087f49fab1fcc6c24fd39c36055a131c26304ca1b127e8c6c504ca0fb2372c05504921b927e7c4db0862184422e4fcd81ea38c27e5cf69095d3f2603984d90e213f1e1e9813507293f1606e831301213f0e10b83e303993f060738fbf842203027dec0e71f77084c0604fb99a2611fc6944fb789e611b27dac33906223ece12b82f49f6319442fb8faf9b261b7a2b5c52d0ad610ec36246af80b61aba7d6c52b1e913eae2eb85f49f531a9c7d3c6f50fe13e963f587950a791abe02f857a874b03a406d8b8a873f0e7c35783a49f4716442464fa1809a05227cfc63305413e7673580769f370afc5b34f99868603027cbc6731ba53e5607880f516e93e4e08481d49c63014c7184e839d060b7a7c8c3051f1f093c16f4f8d8bca1b5c3624f8b816602c434b4f8986ca020c18e4751864a0d4c3a882de9f0f1a841ac4f85842a040c0bb4f838aba3e06278846c9ecb13ac7b24e3383f638cc0ad4f7f87c6378a7bec0dd01213dee202837707cd3de604581f49eef27441fa89849eeb08842e64f738baa17ca7b8c5170a793dbe13e838e9ed704c47b54f6d82723dae1e983909ed314ac2d1414d81fa07320a3c14d0032051a7b3c5250a8d3d9621b84688f971edc3e54f63897e142a7b0c0df01213d7e36086009ebb1e543dd85f10d6214ea7adc5250a953d6636c857c9eaf1b641de4f55850a0e527a9c6d902ce0ef27a8c2ed07d93d3e2ee86709e9b12742d04f4b8f62172a7a4c1c70b4537e673385191bf21e927a3c7eb0dc13d1609e854a9e8717842ef802a9e8313e42e54f3f8a4a1682332c07300e2199279ec2ed0ce53cee2ee85fc9e730bb41f34f378f1e1e9a79ac37107cd3cce12b82f69e6301cc0368f2a9e5f01cc0388ed09e5b1fb43e54f2b8a0612f2794ce4f0f4a3c9e3f686e09da3175c3334e678a32166a5a5c34307c6399a3bdc0550ef61ddc70b871500160a4a581c0db018108b61168ed100ed2be65a58af904162c0a5a5c20704122d2a792c21301d23a6a6e1c0530aa61f846e1815c9e471c843824f2183c201da78fc32907fd3c762f186709e370ca473b4f198086023a78bc5b91e2b14ac2d04f13842a040c0e64f118ab61682787c1fd1cd93c36103839b02ad3c2e0b781770ac206c2784c0fd041a07940e64f07839a074408585a09e0b022c0f84eb38bd63aca781c02701fe04042378f018c5218bc3624eff8c0a11b277ec5651da93bee2f686c49df310ec21c86c49def13942344ef58a46151a779c7bd0f4a16523b6c76d1d753bc62d6822e9ddf06547394eed86de0e3a775c4f108dd3ba626987109dcf016c10d80c09dcb08740b74ee38bba17ea752c05b1d493b86062802f00c93b7e20480c09dbb0cf410f8e9c9b63087c6d84edb828a053407f838e9db303ec0bb4eb58436016c75a4ed78c0a11a276ac171004e119a769c22f00f23b46383873a9d9f13d475e4ecd876e0ecc3624ecb864e182434f86869b630d2c6d84ec98e4e0a5272dce5b045d3b1e25c8078802b05646e080149d8b13942864ec38b4e171a760c55d08cd373619386090d3e37341494ebf8aa6057275ec34b0d313a86094827300553a1e023806a9d0b086c740c0fb02dd394e1a584f301810b861928e5305c139fe012810507220a3a3a7c0710602092c3a74e7b840a1c4272ec0651c36389a724c3271c7f032401c830d1c5d38f6074850c87830f040b84e3982fe389a1e0c6d907750ee61dc86bd0781384e02a8e12800f01cc003474f864a1d3a717c06d1c71385602a8e149c5701547174dbf818e39223fec05f1b7d1fee022806a8ff307ec71545758aea15da3fbc32906b11fbe0398e7e8fcf0ccc74347e580ae39723f0c4d91c791f7e02f8ea08faf07ec74047d583f639ea3e9c06d1d091f361968e3e80cb0144032429180aa0a4203dc06d00f501f6036807c85c301c417041b780de06da0ddc06f037501de0368076891f01cc247445d80ae11720dcc06f03710a5e02a8296852b015414a415d80a605720acc05302b1056e029815a82af014c0ab448d80e6123203cc06d00f11f1e28184ba85c701c4171449180e612423dec7ef0fc91e7e3f7879e8e5b1fbc39647b78fde1ef23c5c7fb0f151bae3f386ea8e3f1f9c38f47118fee1c42372c7f70dc91e0e3fb87828f6b1edc3da479b8f6e1e6a3c8c7b70f211e063db87808f8b1f7c3e647c38fbe1f123c7c7df0f1d1dfe3ef877e8f7f1f7c3df46b78ffa1ada3d6c7fd0f8d1eae3fe87c28ee71dcc3eb47a98ee61eb23b2c7ab0fa91d063e987a88e7f1f4c39f46e78ff21b9a376c7f90e811ade3f086b687f71d941fd40158dda0052375c6eb00291b9e37380148dcb1b9400a4e6d819a01447364ebb87ba080c19783fe9d2701547494e2781ea014c71341b583f206d26eac04d1ba9366e02f8d9a9d73) (ReplayFast.packedGroup 6 0x5fc407ce5b00c9203636a857c900f0c3403d46f78332018c050805f1a1a2fbc813805f1a8e134c068819f00b630642c4854f0dee1e042e4817f10211bde02f805d1952016c60c80b5015a091420b81e5207514fe2ed85fa87171fc43714199833211e423a805b18560e2c0bf902718350e2e813842518c9066623c80b9015a017c820806308ea11e40cc819f2091066623a8479017202b42888bf108ea11e423d80b9015a0284031853f0aa614446a985ab101e03dc37b805f00b61b542be85450716066440d453f817202b402d851118350e2e0cf801f002e05242c3880d071603dc36a853f0a2a1b123abc3971c551bde32d86f3857e1802357c05b00b207fc1048af488af1bcc284443584920a420ccc6f70dc503de02f805b0d7e1ae42be4063814216ac357805d00b601645b290270eae2bcc03180f709ba2c6459a8b6316022ca406b83270aa6201c15f900d163e385c124829107362d2420b885a81ef017c02c8b5a80c71d5c031805f086610d402d8d5f19e630842698327057e32340cc8c6d0b9220243fc40638eae16ac357805d00b61374585847b08f232dc6138cf7057e08242a980cf179e323c403817900c60924812845701ed2f3e26e804f0412154c4038bc9819e0c9c3888e310df6000c0324af380be2bcc5fa847917ed2bce02c8af296cb02e405684230a221d5e02f87571a362d8623c8d2896332c2c58c4b519a9212046b24b1d88ea11ec6ab485b8b561abc02d8059162a2d8c58085c90aa6216a56ec34d058a2c645858adc9633017c02c8dcf16d92c2e23c847b1ae52bc61278e1495db0cb47254adf805e397256ec05f08660b14679475780b22cf2376c6ed0ead20563a38292900302dc02c802105fe0bd44008add06022b7a400c305061a2c623c0cc6308f23192396cb3b0c7f11c459b40a1814221aa2e7c05f17fe30aa0ccc0b5015a017c0cc824503ae07ac7248bc8886b017c02e8cb28867357c2418d64873b13f443243999c361f5a129caed15e1094612982510d6d004630883350e2a1ddc22e8011086a10cc72b839d0732060e36e86b70fd1028605c80ad00b221f431f80a10a222bc2050c63f10fa02e4056805f00b202842888b58814321f431f80a1030602e405680590a222c745a884731f35066e2398b50830702e405680590c7e21f42888b3a814318fc43e805d00b209a405085cf0f661fb439681830336190c23982d108b21e04305881b102e195437088150d8e40a20cdc63f10fa02842e787b30e5a060c3f6805910021b8c40d819f0335200631f887d017202b402c851116c5066e0cd8b0c8f03067c0cc8b148c27176c2fe445980ba016459141518d7e1ae42bc40a1817202b431f8511014103e63c087f2814321f402c8b6300b221f45b28b3b033e2d44216804108e62d9c07c80a1058a2cca050c05b00b22bfc0fd805d164e092406980a101ed03e602c806d00de1ffc5738b0b044e07a440040f7864e013c7378719204a1b9c70b86130c1a03dc07c82910d6e05443f486dd1035028602e8059164e0c9c02d8aff017202d402780a108b2135c1498b610e8a1b9c07a8b0b178716742e1463f90fa017402d903d209618fc5e7819f190e411c23a8bc3019a409c6558c1b049205fc73e87ff0df60b143a18ced064e1fe422c82929b7f01bc6df4bc3833e02e405a80ad00ba14446328cab058a09140f58ced03ae39245e15047833e02e405a80ad00be01748238511196231ac162824503d633c40eb8e49178d411e32180b9015a017c02d8511183e05fc823881a990f40f431f887d190e11d415f80b9015a017c2888c8a990f21f4643903d057e18fa643c0b9015a14446434bcf8c7e190c43e9047179d41363c2874498e30ccc7444bcf8c7e412c81e887d017202b428882bf191e0b1467b8bcf07ae206a5e7c05d196e0c9c02d8c27016a02b40bc817f18e209140eb81eb1c7e2f3a31fc87d0c7e413424080b9015a017c2888d46a09b02e4056805f0a22358231fc87d017202b423a847b0a22354a31dc63f0d7218ea825c87d017202b402f904b0a222fca825c87d08ea41268138bf0a08f144c3715045805e3832821c5111a3141062888d19207f11d4688503d90fa30ae6158475204e3442615c05f204e34625cecb9d1856077c5d04b9d83c207645ce503b9a7a1f9c6204bdb80be016c5fe817d17b540e6291854aa06f127433850358116132a43ec50510f940ce1249024a06310c42464fcd84023f32624c17b0b992bbe5ff8b3895db017c576847908fe2fba576c05f00b22bbc2388aec82a3054c0a886e897ff11e423f8d0c97f704642a148199022141440c4bd997fe2c7c0bf8c4895ef05ec57b4bd797b205fc0c08bd697b32f640be8bfaa05f0a5c393815ca05b122c25e502b85123d7e7af838e965711d4595502980be01742ed863ca04f02e405685109e3f07f478f5025864e3852811c37707d1408610a901f8aca064c0b8501d8492406e19a8292a033151c0a450179b6e11a280ac4f308d13a361a38e8ca02702cc058869aa02316440dd440384160cdc201500f840203d40ae500d80a6082438c500b8a5a402621f86c4830b06140b85007865a0a5a802c1e90299400e103815c93bf125478b48c78f8a1e9a454c8a9118e222408c892c918f044c08d88c6915322a4482811513bd400602d80c09fff))) (q (q (ReplayFast.packedGroup 6 0x1b3c3658ad090c3237c46084531195216e7b985f30bae29d240cc6530c9a195c55e481788f2110a219c4331b9d20461f683111bb1203e5b68433961610ca396c02f0e59202e0c98ddc901309241998290900b036478c48038a4a168a400c5e700551ffe1f684128f03188480a473d84ba3782396c0c51f3a019237bc4ed17851a4e2f4849b0ce1095612a82a08d231a4405f869281f30bb418d405b9cea06ea027c6c90baa3ffc36f40178c22406a008c011002e02e4056851100b61bdc23a84791835004607c804f002216242c5810f207108be28c853a8347068c3f941e383c608ba129c03704a51b963a282908d5f16342df45cf8b3a073a2aac1fb01a638c207cc3d701f108b60f080c704591086036807317510e761958710809f02e40568511009d06a611085d0809f005c027847908ea35420d1c7b50ba1013e0d1804f204e0164008810f00b606a440c8b62809f03e400b9027002203c40d1805916c6134402e80591652013c2108417166a2d2419380d70736081c3ad87ff079a200a0d1c059002205ec58a842501f301642e79027167618fc00b40638412154c0ac4017817202b402f80f9002e2ffc8214017802e03e4008810f00be409c1ce81a300c636ca221c44308fe12046b044439a8e120c6a6439d9a9211fc6af401781f2017c1ce8c59002e314c02f8555058a31ba00bc01100be016c1ce8bfd01e201746268c59021e03e45ed80b5003e38dc19386fb1cbe1c847868c610886075c00b8ba1173a3f0c0e68c5107b23e4200bc01101f20e7402f8c590886075c0878bdb00ba313471b87030de20c9c06780ad002e023417f83528aab1204631444380be016c5fe80f1021e2f6c02e8c4d1c6e1bec37e871d0e0e033c01881210aaa31ac63184810896110c637807917420afc62386e500e6201425f8c688aab017c27c847f0f010e7600880f900be017402d80cd0302409c1ce85550d5e07ec6018c1f181221f471b87010e7e08d2357c0f900220604018805f00ba016c3578cb1183e33c40788e370df61bf4390871d0fae04842a785370b02357a357c0f900220604066803110fa203a2aac39d01f20334008803100be016c357887d0e5a1554606472d8d5e21f407c8483073a004406680310aaa017c02d82c518451bce0fd8e6c8d5f0e7481380f90022017c68c805b00be307c0788181019a00c456e80650df61bf4390871d0fae04842a785370b010e7681380f90022060406680b5015a017c02e805b003e005c0eb81e103b20e746588c1f178e310c0fd808d039a0bfc1ec86af115a0c4c6458cd51cfa09241968e828d5f007c05a81cd07b2016c02f8c1f00ba32c4678872d1c6e3a2437d8d431cbe3f0c7c78cd4873b00440f081d701f20604066805f015a017402d801708fe120c357839d181a300c5cb8c23011a0bfc1628c090e5a38dc2a8c7030de20d4a1cec0f908fe017c02e8ca90022075c07c847f0d5e03e4008839d0aa2120c23f805f058a35321cec39d0e5a02d400f81cf08fe017c2ce8d4b0b92134c40486f2873b1cb405a801f03f607340c080cd00be1cf437984fb07391cf6038807319a60f8c7448d408e5b017c00f832706660cb46758fc319811bce0fd8181019a00c40278e0c8d5f076402f8c408aab07ec4084551a04e03e40088181021e017c02d80591a32069c40c40f980b2017c02d8afd00222ce407c8425162207ec078817b02b21c9439e902716b2035443e822f03ae078457280d500b2017c02d8afd03f603c40bd81590e521bc46e0805d164a02b40278017011a0bfc2aa8b2d0aa20c4c28284fd1662202419380aa8aab035402c805f00b62bf40fd80f102f60564392873d0e46393402e8b25016a007c038832d049e38c416f84fb07b208bc0e681d9161115460568017011a0bfc02e805f00b22c941898b31064e034c1aa448583c2031c03c44598e3e1cc2129c1e11da503e605c80ad0a2203e2128c6bf0a9503e602c805f16b2004459c825300b62bf45ad81a3162211642e4880909a615442aa80d503f6153c02e8b25021e160443480f908fa200436e87e904a2152c35f86f30cb618141629025166103e607c886488b3017c02c854f017202d42e28b5c81f3195c36e80f90909094e2a7805900be16245ad4011817202b428880108333182c19380d30ef611740068013204902862c58063a0721622008c19900be0164008872d167100460cc88010142017c02c845910b600445ac85c910d500460cc82531002018c0cf80a10b56017c02d85890b1615142be86d515c6116442d854f0d5e190c02e805909ba1bdc00884710b922c8c5ab861110c1004602e8059009e2c9c5b4861110c2205c43a880b04560042571c0b9016e1a6242dc05f00b22c3c58984711621200602f805910022d3c5ac847d16bd20060cd8b5508e22d9a22cc0a10b56016c0cc805904a6018c0cf80b5015a105c57c824503d607940eb842100be01746d985890a8a15f435e83e9057e216c26e8af315c6200422c8471164d2b8e573847115c52bce597847116652006036804f064e03244008e0e90b7017c02e8059164a2cc45728e4916351bde02d805915f611c457f419b88ee066a129c05904a5066681386f7090211fc0cc8063014216ac02f805b1a322fcc6b0819f057e162c2c4854501ee15f430086d50cb5206e1cd87d49023) (ReplayFast.packedGroup 6 0x416283bd06f07d141d6837802b20e7070c6eb5071816616fa837c37d06fe00aa6a1cdd30956350c2be504b8a8e412c2a54df7826607cc6eb8df7003602426a6cd4d099141b626480df0a2141ae19c82f694431b2c3668a20a0d31104015505d8b12151a81dc0a10a992036406852515ce071c2d585a709da3c642e285470abe35bc6eb83771e963d541fa89b112e63d0636686f88a27361427f85129adf0df42f086c4901b3d2c7aa8f9d101a3d041fa89b1133a262c281848b0a16195c6b686590d2226a433e8d6e9e832034264808707ea20c44ce906120ba18042fd897304d2190c1b586e30fd61fcc3ae87b507123d0408785ad20753d067a084c09f8304cc7e050678dae0a7c2ed86590c71419628986e0a0c710141bb83c315ca0f340b850618d7e17842ef8d970a95417e0d98d8ea0bb397c7bd81e91842152c1778d82a0b7190c29f50599cbe3dec20281e720af308419c8428a0ab18f431c904f89e6119a406c80d09da1bdc2e18f198176087c6f64d7f9ffa20361fa8f4b15ce374c7ce8489136626c44ce8f1912e60dac366904f095612b405e8027087a152c09986e102de1fac3d187c91afe3fb44cd880d1351413e4ce8489209e18042fd82690c861b7c3f5875d0f460e246bf810f207740e44cd4f199ef640ec2558f190959413e35f904ea077397c7bd8c21016202fc257843d0a2240ea2cdc1b30b353a362028f7b0db23a32750cf7b080a3a823cfc7a50f3e3792829c79f0f492b0632b8655158141460d98e5e945f1b34517504f8a961b042f0843f1bae12bc07e80bd09c640ec0e74ccd82de15f2627ccc9189e1724666504b82661622824c6d70bce1b12823c04901ba0232821c6d50b11410639e83e6a07b021c265503b899607a42a54dd787da375c1f4502189fe172a80dc3771ff5404636083e6a01b21a448650098daa1b12803c0d320653ffe026854a9ffb0fd44ca4c2198420bda7fbcfaf1fe93fce2278fdd9fee3f743e048f187ee23c27e0c23f03e93ec61fb83f912c93eae08c853c984317846104f9f940a3e761fa89ac9f3723ec7c8c3f5121d3c9e793878d09753d1e1b587e31e8d3e3e2298f5c9cbb0a7c72e4f87860e3b427aac3f513653d2e1fa89a09e430fd44ce4f19817e00a417b4f0d92e6266c0aa88a09e17036c0464f03822a22ca725ce4b0f8114e622983870a7124161fc89048f571eac3f446d186d61b4435b4ed3838e168c35f86c31bb21802763c6d7077d3a8639e8ae49d1b1cf41e58ae49d1319547fb4e8387ea23e273fc43d201123c61fa88f09ceb13bc0604e5f86ee10141f44e5d8dae2b9272dc6471ff9392e3cd85429c6f10fc2f64e3385aa201419045398dc21fac3dd87950a7214ea717c3771f19386e21b84eb095137a636183e89bc30a0418d483787ce085c0e7481f903e20da6e7c4e30a21370e1b082cd059e0f5c0354db39b06151a6cbc12b0055353625784e30995352e1e583b89a8f0c5418982ca9a8702f40b74d41847e3de2686c7a31e9533ce013801d029133c67fe8a0299df00940ea4ced86d60e22655c08b18a1008e0118caa99d70a7c1dd4cd58a5a00aa660c5191981334e11b80c099831b843f587950f4614f4733810f036607ca658c1bf03e132ae05c84ae9953144407481f0830717643648182991f10fc2fd4c8d8c963ff2645c6570db9321e1de8c6d842a040c0e746b58d6a14f2635c6510d4d31a6277869698cb1fac3714c618f921f643524c538a0a1a92628c36117dd31361fb8946988f0fdc4a64bed85a60c441684be597da1a845f24c4387ee24ba448c11b02322242620c02b06fe203e29786c4886710cc4074c2b889e3d743f54b5d9f722cf23d7c32916b91e863d087ae92c7258c0d74c27823222e2610c2570c01307e36e86cb13d92ea62278cee92132ea44844c1b86c20c8260cc6590bf9303610680c09813014c7194c03850218025fecfed14051f2e3e585f297ef113c7d84bf58a0a2b725f9c7eb0db92fc61b0842897df0a041904bdb8ca63fda5e7c25d06820bf25e3c9cd07e6242a5e1c3630641240648089c187de0fdc48c490192020fcc4e04ba987ee0fbc48f4ba1868a1a5a5cec6cd1379272e6c289bc9213272c1f98908972f08747854b6985063a825b2c0fb1cfd2d760648e2e809f191c0274253818e094a5abc0d71f0d2d462bf8ef4969308246e14b3389e63c0a40bc0e50ff5201e27c8816807300e4403419b88f6066a58ecb1d16a12cc61029010965f032c7634b2d867a3f02594c2130b892c9e01b8f208fef034c3fb47ef89ae1fba3f2c3310fc91f8602b87e08def086437b45cf8432173a242c037090906161078184964b086c7464b238206408258fc6451ee52c6e1a48f9e96330f447aa47d3818a1f4a58ac1311fe52c4e3358de896030d046cb4afb95f62c040484b0b80960a3a584c18f1b8d2c0600d801d05ee02fc2544aff8d62166a57ec1c70b492bee05880b305ee00a42544af989ea2bd61a280c095e7140c2e5485d80e621746bf885e903f0fdc40f4ae7838e200a416c3f510592b961bb83ba95c71b0431e4add8d523e9c3714abd8d860efa53ac37107d1258e0ba8ed9036124ee27783450cda1a52465c4f5043e170a460c24f200d21f649d83f3149121d66928d3b0cbe333a435c4531f5521a61fb83f912c521965eb8b3c8d9f)) (q (ReplayFast.packedGroup 6 0x41ce08790589c97114c725886aa0c32b5c55685191e4e2b6282cc3d10721415e2968f8c98433dec20283c50e7a410436c8c2093fb0fd44fe43038ca20c0a7d2c7830e09364e28c8fa504d2364a1c5c7bf07153e961b88393021e3e94371430386061f643dd87c91fb20c1c7ed4d939b261b8a7a3c6cd1e8d3cde36e8d939b263f626f2cde50f3a1fa22abc5570b2d12ee79b84baa0830ddc8208ae4a0a726841fa89faa07b00948395029810e07d2794c1c709323ca4837501b836607ba4d3c9a707ea27fa7f6ca070f970fd44d843038bae1a9c181830b0f963f6a629c65318a53f765558e4f15413f6e2eb86629fa33f446eb4f19838e3d242d38f191bed3ca6097808703e508be227822e9e4f194c7f94ed98b5a393c2abd0530aad3b4e27685be9c07122c25d4df98b5a17323cfc51d0b5a1e7c7274ded88a63f726e9c5770af213c42e14d8b83de07c402481489893071c6248a74817302cc2e24023804602e4660c1c714ea0dc4624cdd9083236ea4f7c6cb1e5127767b88c490aad261e27684aa92e30a142ff40b981720dc43b145138a5a1b12011c513141225c405c81c70046144c76985ab1cbe281c4ed89bd0a061b34832497193f6144e7aa80b9038e3b4c2d58e5f00463d2c1fa851312e61b3437087f30f6a172c281898a8a2725c4289898693ab13b425449b782323f5a432c24b0dd61d4c16f453b84ae41aa29ac3cd1ea50e8e1b583a283070f5c0d840b990ca008c0c180b90a6a26dc4f989db0a3214ec2458a04936f21940c189e68a6b27544db89f913ba14d44f748658172008c432453b889613fc29d84bb0f1e1e6229ac44b0d9a14d2432c1831ffa3d2c1fa89b307ea26741fa886512e626b4366844b09fe122c793486587ea262a29ace03045d02e61e58f7b0e7a397c0e181bf080a2b941dc86d902e208fc82b40b78a32363a011c0b91bce02dc0118fad0a56277c2dd85a70a22126481e8865080e03de00880c0804702e405b853501ee379c76c81830c02008c6ec82bf05761b0c35e906f198237b421480bb017e08fc6c585c30b16374c2b94cc1880e102406084931fd903de76c85fa817302dc0e3853501ee02e42fd4535803a021c6a640b9816e03dc66081c70c020afc15d8275004610a483a81e7017214d26bfc36b0d9a0e82660c3e1080e02dc07b81bf038e180413a802320ea14b436286c71fb617047f684bf083e07d40878489038e060c6bf89e7141233044f94d7f8912071c0d98d7f203637e4556501b87ea33044ce4fed9fb6132422080811d3d3f6e6ff84c10926030207bc1c3037e071c2f085df1b6e03dc83a4ed98d8217846eb486587d20fac1be8864816f02dc0e38ed31e323b642e24f418c22409276cc4e7092a13026fbc4ed0b8935be1f38cf1802241ba60fcd7318ea17246bd42efa0de0f9a010c02104ce0bbc0604865983e41d205cc0e91bfd02de0c18581016e02e42ef85fb0c020afc2de89fb106a34c2011c0ad004514d66c58cf1099502de29a80b7004e177c30085fb003a0afc15482c1030605242c088650482107c6b78d8b899213040f38511017e37b26b7c5df0bf6007430082bf0306009c0a485bd1afe343408c8be690cb009c610817310c928b636686c9145902de6a680870102008c83a80b720de0f9c20f8419030614d47bd802502e605246ee858110cb2194686c3f51141308672f8405037e05c41dc40b99a9a021c040802315ce41d2011c0b9004614442604ae78bc209d430040b7984202dc17790748a6b060c2c0823f0a6a177c2fd8601057e0aec1608429036206bc20284091db114d611f81830b023534043808120b214d457384c10a2202e405f80bd20ea41bc61080250bc20f9c1f681770bf6180420c81e9058206b2573cd4d20b2021c01190750bc235bc2fd86590db514d66c58534936b393c2d68d0c901b176433e86628f431b3436589b48abf172c3d08598830720340c1852515ce071c2a3854b0b56169c78c813f09da17142af8d6f1bae0ddc4fd8a071412274e7a089bc906b27cc187c5ad13d9060e40688350a46152c09f81831412274c1878657140d0c3e18789fa93a7274c80d430f940e28144f989db12ca272c281848b0fd61e2c56e830f09792ff627f86a4830720d4291854b027e203450488350a46152c4e985fb0c86406c6fb880d027e2ff41b48659030533c62498510830733c43f587c9140a281c4f989bd14061b347f686f90b1e060a5fec6430a46152c09f86010d8a376436386d503d21b7426487eb09121f245028bfd140d37de40688350a46152c09f89fa93a7148c2a5813d025617842ef90611b6e02d407bc5c301ed20d66fb81331fb637dc099905d101a37dc09f907b106a190c4e94fdb8d86417260fc0b705ed20d635f88350bfe06cc6ec49d3941227ec60f87eb0f4628144f989db1fb627b241acdf70d7e1aec28a880d027e41ec50489d3183e190c2ff88351b1227aa4e9c9d313f520d6646907d205220d26fbc54d1bee162283ec27520f941e610881ee9bef152c36186bf20f641e46fb49d38fd61e8c50289f31c9e363c4e9507d850e360a83cc601047e07d4025905901223e1405880d9034e308483c507ba0f640ec82e86bf0d86149c3008dd903d2353283dc133047e152c0fa81ef0d7e18042fd82c120b23e1415f81a6a0f310641f35059879a) (ReplayFast.packedGroup 6 0x5c201dc03b165d40f61b883909fe30854081816e9fab085c0ea4fd186e23daa4bcc3f507de25e23b8c3f107de2592344c6890ee61dc27d6c0f102b13e7e1a182fc9f3b0efc1dd8f87843605c22e6c6c30d8217327bac0af20e137de6fb85a69ec30d2c34d4f5589e211a27a5c1d503dd3ca624c84c087830f041dc4f2188e62d6a254c533038a12a44ea85a6895316842d184a9038a36da0e0c1c10b453b966098b3d19c632843ea8c5a9b3336646c48ee49e331b5c66086c49dcb04a41c84edf877e3b6608386c49c9711dc2418b389c031b644074de58bfa1b041c74d93825200aa6c4c37306ea00aa660c3791981350e1d486c499a726840d3816503a9330e2b3855b0d8926860b081a6933726844ce85ad133533061bd802a9913139c2864bc980aa2f22629c4ff0ba12a262d68a88989304fc1ca4c218db214bc1bd86c4978b1b647004a4194820fbc4f34afb82ce0ee2567c1310729234646a85ad11a12a7e0b68f5881ff03fc08086c493fb0dec1dd423d847a334a4e5c4ff139527e603f81f093bb14cc2d149d38d922a7a4e5c44b1aa1269603f831c930f00446d848c78bba300a41ec4071dbd20c60df83ea900301fc1b2831c8aaf155c4f647bd8daa18e23d9c5791dca15ca3d8c5d71fe11e863668a308f3b3e140f7470f85ae1c3a3a9c1c70b4d115e35084568e1f1224333464785320efa2e6c44120dd163e2eb86608a8719245674509945a1b72261c3f513cd0c3e0aa8c12860f28bc1c742df8e1e1422136cbc51911008e4638d8e8043008c1368aaf004600841b882de8043008401182df84da269a010ccc1060e3a341368023134e09b40118a2b05be1b34011826d060e00845478fd515490c1e1368023060e30844d3430784da008c4d38307004609b416f8f6b14561b3454e8a8f154a23842d6851d061e3622183c02304da31244d342df804609b44d289fd06e20b7a136c26d060e3d2a136c30704da0dc44fd4307860e3e74136830706e22812183c26d06ee150c18384c307ea3c844b986cd1b0a1fc43f986f50f6a26c4419882f0ca2141437c8c5315ba17442d885af0a731a0470c44c384da0dc44b283070a8609b41bb837106d2130c4e98a068987281c2eb8651139627cc4de87eb0d9a1f243f18f370b1e3e1a1bec9871a850c1e2a1826d06ee0dfc1be86c3060e152c09e84c3038e169c2eb83f5106225cc0158d8509321fac4c587bb1fe1130e36181c70b4e152c09e85d706ee0dc41bf837d107a272c01587eb09321eec7f889da860f09b42618fad0b7216ec2d58543060e071c36185a709120ddc1b8837f0b9a0fd44b981c70d86169c3668995106214e4794898a8b9b362c110824107ea17343d887c91da20b5c1f5840710620302183c26d06e22594136837f06e20ddc2a181c709863eb42d58647038e08fc0f7812f021e07c436185a706e220f44f38f2913b602447b08afb140e392c1b38503060e0c2c66146479b163dd43d987ed1395130e2a1826d06ee0dc43618f1909860fd44ce85d7133614746c944c384da0dc43618f19106a191c1bb85430bae0da44f987a113da26f428e8de50f7a04cc11f87a50985191e136854306ee0dc41b485d70f4227b44f385170fc61fac36e8651140d150e7aa826d06e2282228fc6d50d8a0c0e2f2880084db0c0c1368f4a860709b455985d7060609b44fd8dd104d22adc3288f9e860709b44fc82df99824182136c26d1f3a0c0a136c3030a8640f476c879d07ea3a34419882f0bae25cc6c986cd1b0a147c29087eb0fd21eec3e4875f04da163c37c89b084db175c1ec86611da20b5c19883e707fa35fc12782df0ea61d1c3758aed04da191c7b9479d8bae0c0c2a1903d1db20fd44cd851d1b2641444f745579be622ca181ced906062812261d01b1c9d0c3e3f587e90fe61e543ce87b513b90c0e1818ed912c90c0e2a1903d1db2155c181823f026607bc0d98df3061d0c0e2a1903d1db20c0c7468e5f03660c3e4f789ec8607155c2a1903d1db20c3c4e587eb0fe21f2437a8a070a46175c32883030cfa3e7c501830706161b5476886a90a963f44244848b09f207a426189da861f3b644de8ed9207a150c1878de593da22cc4e5851d1bc941660d989ee9f3f0e2c2f945438a863e7c0108f208a873b647cf802113e514e637087eb0f2a114c29c85429f3f3b642ab8f9f1e4227ca81eced91fdb3d545044021838e37646eb83ed0e7a00827cfc5251e313b662ab8cc1827e4162517c273050600aa2abd06120ea28bc6608f9f1cbe06fc0d98f7b0e7a101481e8557133a14647468d4b20c6266c0a786c71db1155e7cf8e5f037e06cc7bd873d080a40f41fa89f30a323a346a59063106a27b40a786c70aad3e7e7cf85d71fda19541fa89f30a323fca7f6c99d0a32364a660ca2f20ea071c1f68dd91bae1cf40108f9f1e3214546608ff29b2725947a38972998341843288fec945f41d48308cc11842364c5548a2f1fab41cc7024d939842175c7ea8d93144e1b3483d8d949fab3084328907d0a320f441c8810f0a7a1e6c7ea8a30a0fb19445555075a0c241d47fe89e6a0eb2a4c6108a1f0d9a41d479b907b84d2374283ac651152d41860118acb20c226ca010c1c707da099401483e908123eb429585b90b4e00846f384a8a0c341841fa8a0898430dc47b5903d1841418654c8cc120c1)))) (q (q (ReplayFast.packedGroup 6 0x46261808b7ca30f45fc1d24e9b89ba3a6c5c7518587b2104a8c1c2c716fd46065bf82c3170145fe2388b84a2fb0ebc5c0517b88e62e121d5c3ab170145e66da8b86a2ef015438d8e150f12004c2484af180e22bc20d2cb8d034a2e026e5cdcb05293a6e2688e9b17150be634f8609064e45d4038806f00162df45ba8dcd05260f8c1a182ff0e9a0be43b9865d0d0d45d619380551c2a1c641ab8247049e1d9417f8b7d0d0e3dfc6f1865d07be375a8b9c4eb00be3e645be824f1b9a0c045bc8b8509022b6c8b8c2bd170145b610984f100be18845c8916d1e4a03045c580e109062b6a8b7c417170145b63198b7b064e18141a28b7d00e2093c70a8eb71716133c5c49113171945ae1528b80a2d30acc5c05167843645968af817522c715845c6515f9702450e0ca8b8c9ec30d2c8a18f60831b457c5bb818d02062dd41019161882e2e0a8afc1f916ea0f5c7f8515d802e2e1a8adc2c917010b8635082e0a2b315945c6461f8d3a1a7c5c58b7f067a1f7a216c611085a137c22e46198c3e18628abc07f03e945568aa8b5308f235428aac47108ea2d8a8a9c38f1bfa01340a251518ac6156436242e181ae0b8212ac25505a9453e6c28a2a9cb3033472c514d9122233a8a5c5710d89224e36c85769107220c44988ef023223aa449c113022a255a441c8951106046c449514982fe056a8a3c20f02e14516024814a9de308046e087330e7e056477881b69e070fb410b83e691232244781890ea2871b0433587fea28304240e64b5588f211c45aa513f8a46402289ec29f05a544ee28185d0a2731af436086368887190c23d844295c71af45715137833a01aa3f0c1a500d51dd63f08775166144d60148027070144ce6ee8320a26309f4567512f804e14c487ac5a721ea1682896c23f02663de2177d12d05d20bba896c02b039641da895c41f07d13e861bf8fa0a2530bb407c80dd863e0374047512784fa0c6a892c497098139ae2778ebc8fa739ac3e9512381c23a1a890c6410cb5447e078820902b144762ce8daea2371eec2fb5119838e397a88bc2ed1ef53eb61038fac926724cc08c890c830708fc0c148d191a2237288ac7650d151efe1a687bea22715746da511181fe00aa5f9cf5d17e5443e17483eca10b03841224fbda10a00aa5d6c4f51f792bf624e8afc8ddb08645d6426f819e0c94125803306020d4c376826ea21b0ca471f45518aa239f20b3c5230db2059c2bc50838086420a7d7cfaf1d11165628e8594a1330d1484c510b86660a52884c34505f9441e272846ca20b0a7c16650f1855a43c27d3cfa70d51302e59e817f18252cd659a817f1815440e012814280ef00bc03b510181fe050a87fc26305e943f610b83e31e0d43ee182832506a543e61318de2a1ef25841f78980a1eb08640e650f3843a05d2878c3b5075e10a2877c24b06021d423a7cb7f16f21d3c5be479383f61e4a876c1fb21d61e4e3c98156a1d705ec5c050e98b9a0f9a597c103165d29e60228a78829301140a450e7803201aa872c4eb086e11ba006c00d21c7004c70a50e189c213542e54c198bb6306286fc4e10d1543761b0831aa1b7377416550d9893a169a86bc0fb02e543566c4802b024a0e42869c5e508c618f2868c13f1bf9433e35f85a30b4e10fc4ea47db8d4a1f6c2f84bcb9a8a33d45e58de3060a335a866c23b2197103421450c9850a3f6a863c4a50b4143161e6823f0851430e1e28dfc9fb70f1477647c581ae134c70747bf8bae1efc3e28fdb0be531866308660a1830e1c2a050bf85e20b9401050bd841a03a471a50bb841a073274dc0e500b2087c74d50b981e607e40db50b785f20bd413286708b9f040c2e74ebf84123afa85ac0e519112e863368ba0a167037c27184bf011e007425350b18bba19ca857cca107363412856c5e31e7937a60e38de895bf031456f4d5388ea354a855c3d7035d3e9e7d386dea153326c2a98ca2a14f1b0435c83be9fb73f6c13482d7063509461288600a14b3cf4176901096af0cac5ab4fcf82f6429278dc08b099100e60648038964f031c593418581f606123adc0530eb5384e0fe8f1a85bb0b747094e418c223f3c7208294a14b07ec7d650a38e921c04032800505253f360378fcca1430d941ae80c0a13f19ec352509d82ee426e1ba8390a13303a47324fbd867e3ef284bcbe7167a05f4609509586420c7c1ae82fca12701fc5e15091817602f434b508f8ce62c043204f2199c631fc5dd8e4919412c7658e8b531e422db2846cf651dee1302845c16b077d42260af83bea10f1aec35e810ca10b330470050558dae0a7c82a508381b20242840c5df0bf541fe15583c2a0fb1b0435c83bc84cf0a6413346318c621b1283dc19f033a0b4a78bc5a10b4e3c5c10c80c08a1b138c28650758a4a14a40ea5073841a07526ccc1f503e203f47d04cfb86f60752677c02b038641da4e9c52d088102d60ea80b50055144e36c85128d9f1b3c4e94bd7851a366257bc36f1f192bae5eb8b0d15ee2baa662c45b154531ee293854a901f1b544074c7999de0bd25d8cccb19c60c145dd4bad843e0fa25d2cba5198a2ec41848c7a974b2e94180830d17592e965d2830518f132466488bd3061a33ea838c4e70b891ef631d87bd1b6927760e289dc9ff314ac7fc506386720cfc339506186720bd2828cc7f17760c346714b2f842a) (q (ReplayFast.packedGroup 6 0x15a46cd469b87d20bf2155d17d020e041401282a105562e1c1abc62d0c6a1b12155c107020a0094150810316ea02941ab91c915b61a6c1558205171e139c8de469b819e2dfc15791ae8c5712441ec91a6855718ac8e48adb1726137c02b806f05561a6a1abc01f043a03041ab8adb239a03945c54357803e087406080c3020e041401282a10c562e4c26f805702062dd403780a505560d5c34dce0d08f600cc30ecb9105522de21abc01f043a03040fc8b7708f20e92155c21d02f205d436a86c50c3a46ba052c323003e08741ab869b1726009405282ab05421a34060862317221bac5c38477171603943d4c47b15b50aae05282ab16fe0ca48ef46eb86ae02943758b890f521a6c5c947a9804e009458d86330cd20dec3d4469b8d360292375c0a50dd6477c1bd8357014a009c19b832f17262df4319866b0f5338048e94775803e039474f46eb89120d5c0528323004a0a8458d8f1c86af02941ab8b930d370cac8eb463196622e221abc35709d213cc5c58365a2fe2e1a1abc0a50646007c012821d01820d9417e8b7d0d2a0d5c8d443658646007c0528027003241bc1b286950c5718ac3184365804e0f64052832301de08740838533021614bc5b984af16ea2e2434d86050c662e1c3ba85c7171d02961918b7b066a2e4c375869716f60cb45be833317060d941f18027003e006483786eb066a2e4c012821d0cd602945c785b50a5e31042b7810c8b6b46b429985c6814b2dec1968b7d066a2e4c3368b890cba0ccc5c1836507c62dd41ec832716fe1bac00f8b2d16ee3a445c580a9014a03bc01385c90b222cc439b87890f5212442da84310a9e413c5c3436596f60c9c5bf821d06461bac1998b83003e03041968b7d004a0d946f146eb803e2dec7488b8b065a2df41938b7f06662e0c19a8b9301320c8c0778025043a13d45c786eb0826106c17e839706f62ddc20a866b0b923b7c1db90ed16e51bae19a8b9309de2e242798b87086213d45c7801f1d222e2c1968b7d064e2dfc1998b830152028c04f80ef004e00641ec906f07c62dd42c88b310e621cdc3c484910cba20445bc82490dd600cc8c78ada9d230cd45c9821d09d23a42760d18516613a8e27786691f9539b619a85530c2246fa001c17f03f603bc0018f95233a39b2732cb85059211f45c84c09867e39923f0c0e51b491e4e8c68b850f2611f45c547938f2610dc26490b48f2713c414b846689f7385c460421d83ee47145bd91e7171603448fa8adb238e2ddc3f08b8f043a087c10c8b7317062dd47ca8333073601bc604875b09f61e4a604c7e1171e47d456d91ef170e02f4057817900d62e3400e8ec08fc347d456d91e7171603448f78b87238a2dec0fb80bd015e134c3f081791d0e01ac5bc801d08d22e14302847d23e240cc8c147e1a3ce2e2c8fa8adb238e2ddc2e484d301a247145bd805503ee1f845b9821b042a2e0c5ba833300de38823f0d1e71716134c8fa8adb238e2ddc06891ef170e47145bd80bd0fc2085c5c1833307363a8c302846d1eca153c5c4807318111f868fa8adb238a2dec3f0832723011f865ba91e71716134c8fa8adb01a247bc5c380bd015e3f342a78467171a2e0400e87e0a3eb479c5c591f388fe2e12751d1c516f6479c5c580d123e207dc1998ea2a3e3479c5c580d123de2e1c8e28b7b017a01cc037809f17122dd421b8215042e2dcc5c1800f23c3153c23340d181a203548f051efa3ce47b68bf8b8aa3d70b2487551e989ba2e1c27084d917262e2421b8780a3cf02f40578510a3cb098c17e51e381a6033c8f0cb77238e2b6a8b9c32b22e5477e1d58b82a307460c5c84eff9dfe2e1a8eed1db1719465e3888b810eaa465a8edc4df09c2136c5c38b8f22262e228ecc511171547168e48adb17020acc8e28b90a3af0aac5bf51d5a2d22e428e7cadb17060ca4066916b16f215441808b7d1b1a11ec5c342ab85562e028cbc2ab16fe45ce34f83589d97473c73c4e53a32e39e23b9c05f01823e641918347067a2df45bd8b7f049e394c14980cf0e9a1dcc765865f22e62e228e9c4f308dd474610d8176a39f00cc8d44ea581ce3a92267c4cf085e123a8e6c2b508ee2e428e5c2ad085147261588b80a38f2e340d080a09d930b145c0415b9d92056a8e2c4811709394e3058609170e394c5c951c3971e0a5e2ae8b8c801f081c029839b205e1c5472b8747001e0a5a817c009001640ba812c071049e40928e0c32306760cf45bd8b83049e0e6c8dfc2970e4e403a8d8cb93016213542708b8b1b4a2e3a8c9c1fb03fa2dcc1da8b8286af01c43198b8700ae188c5c880c3016602bc05891b115b6039407091a117162ddc5bf84d10d460c94180835703fe2e3c8c98b8ca36318cc8d84ed9820a3b628dec479171546ee63891b9970246de20a8b82a36b05e40bf816f16e546ce19283010aa146c65c38623235f11ec5c851ad843e19b476143558d420d528d5c415170146a65c082a516f1469e32e82fca34b45c45bc51a3801e0a4a8d0c05901c603028cfc3d9233b075c0e6516d83fa0ca43884bad8136029c26884cf09a613545c38b89171e2e4c8728bad22da2dfa748c327065a2dfc7488b7ca337063c739519980ca465e01a8b84a32b2e041d78b72a32707dc0fd81f916e62dd40c98561020605c28c8c21d02e1463e23b918da2b62e428c5c1931719) (ReplayFast.packedGroup 6 0xede0db8745015605845bf833b16f60ce45be824f22ba02ac05f8eae836f040c5ba80ab02c22dfc19e8b8306722df41ee833b16f6093c0c680bf014a03bc0138e4d0e5e0b8c0dd865d0cbe06962c684af171105860d28b8702c22dec05580bf004e0a7423441a582c22dec0d28adb00a2040c5ba80ab068e2e0c1a08b7d07ba478c0c6806f014a137c38c86f123c643bc8b9861c834b040c5ba80ab02c22dec1a38b8306822df41ee91e321de0a9c5bc4161a3c6063405580bf02062dd40378027034a2e3c270816115b60aac5c38ed723c606da155d1e30c2206de81991a482c3063402a810316ea01bc05287150eee1c6470b821d02c22e1c30880171c56004c002839708ba38342a7817902e9058605580bf043a05848ac8ed482c3009c0b08466834b009c0d284d509be2e2c2b78b86834b478c0c6810316ea01bc05280ab017e009c10e81a5170e1844715839722c9063605580bf0162040c5ba8107020a009c00f80a7040a07e41018b8f16ee2e0c6d891c717262b6c0c68b8708f247620c6c21d0ee615b45c88dbd08dd02ae0818b75004e06342b48b87015608145c781a58ada119a055c01f043a063406080ab16ee0e940d28b931d4a2dfc35084d5018606dc5c182ab16f6040c5ba806f076e45d2055c1a517261bac055456f8ada366a1dbc569170e06340138ed68157040c5ba81f9031a15a45c380271dae0aac5bd805502062dd403780a5003e08740c680c101861c643b280ab0e6615a45c383b7171206945c981b71706041c08280ef004e38ac578839716fa104c1ec81bb0b1a12bc32e866f0d0e1b1430f8571172218942374569876e2e240d28b93003e08740c680c1018606dc5c182ab16f601540818b7500de041c05280270c22137c8c38b7703f21c642b787651612197434543b7834a2e4c26d801f043a063406080c3036e2e0c1558b7b00aa040c5ba806f020a0294077862b170e0edc0b5856908262e3c1ec82050dde2cc21dbc62b170e06945c984db0912007c10e818d0182030c0db8b8305562dec0818b75020e0294077802708de18141db8ec3171d18ae0d28b9305562dec308862a834b063434c821d0206041408381b717061a6c0d28b890c0a3c043158b86834b19a433681a50d891a6e0c686968c57007c10e818d0182030c0db8b8305562dec0818b75014a03bc26b83b7171e15bc0fc85a9a30e2dda2b7c06f1c560e5c8b343b780aa01bc1028e2b01560e5c3998ec0844b19a458441a5876e1ffa0c6c2ab16f606940c68b7d099a01540818b7500de02941128b8709e213ac2798b8f17122e4c10285910cbe1c6c3c4856e844b08945c580190d3508960d2818d16fa133405981b717060aac5bd810316ea02942728eb509ce2e1c5c98b8f0c22081457841a5836e2e0c1558103020e03442db8b8b09ce138c2d481a515b6033c0668b7f08362dda0d2cb7501a22e2c2718b8909ce2e3c2c884e51726471c5bb81ed01a62dfc0d282c70c7506968e38b7716f603445c584e5170e184449e8225034a234a0c6c1b7170618ac5c083ad031918ae00c862b09d6138c5c38b8b0d3702cc23c8adb231601aa315c10316ea01bc05284cd05562dec02a80ab0e661c6c3c48229016606dc5c180ef003200945c4862b05fa0f645988b8f09e2139c5c38b8b08f22b6c8b3815f00d518ae5c48b93099a01bc05280550e361e2438c87650cba15bc2c88b8f09e2139c5c38b8b0c2210c43438501091d15be2668491085e2e12114c4cd01de009427984f509de2e1c5c78b890b222cc4218862a836f0aac5bd805502062dd40378105014a03bc01283fd040606dc2db87410e6615bc26684f309ea13bc38d8b87171e2e243c48591166210c41ee8229092115be3a08733036e16dc0818b7504060ff41558b7b00de041c08280a5004a087459686051e022e1c2e38b7d0d3615bc32e866d171e2e2426e859122ed171e10180a501de009c12783dd15e22bb40dd84d70e8a16345c48e4d095e1974171456f8d3619ac33686c50b4e15bc2e34b2d8d3206da584c5a3095d1f468e98ea322951d5e2b691d28e83009c0828107036e040c5ba820300de02941558b7b00aa16dc05584cd0e920ff40128741170e135c5c486990c0a2bb45be866d0d351d0678090148b6f007c10e80c301a203042748b8a836f040c5ba820307fa0aac5bd8105014a03bc00f8025043a2e4c3ab80c301a203045c584e509ce138c5c38b8f171218442c88b8d036e1f443c390df0fde08a632e869b16f906de0688b8b09ce2e3c2718b890b22026c3998741036e16dc0eb822916122dda3abcb9302062dd410182ab16f6015403780a5165a380438a87770eae153c8ac8b870c222046871845c8eaf040c5ba806f014a080c1558b7b00aa380438c8765004e1d5c5c788110c2211ac5c34811814a437c32e88108eaf38040138eeb170e2e043ab914321e51d5e1558b7b0c22040c5ba806f014a080c3ab4e01820a040c27084df09b62e3c5c38b890ad24392596cb9305562dec02a8103004e181459686d51022380426a84df1716366c5c34e018cba18145c98b75040601bc05291150e3120460818b7504060ff41558b7b020a02940128810965b18145c9810316ea080c1fe82ab16f6041c08280a5004a1b142f188118d362df457886eb820a040c01384e109aa137c5c78b8b170e))) (q (q (ReplayFast.packedGroup 6 0x2e1c0db82ab89d247b20dbcb7f01562dcc0ac8b7b036e0e6c5c18397031a06cc0138019003e087411480ab16e608740d9908700262e4c5bf818d036e0e5c0ac8b7b07362e0c1db8b8f003e03048f18201014a01bc02982ab1cde1cbc077821d2026104c33683d90c610ede00f80c1004e006401290131ec2104c8378c410b6a0fb2155c0ab16e605645bd81b707362e0c1cb8b7f031a004c5c981b302162e1c0138019003e087426684d701822e24809866d0453104c83787fe836f2dfc0c6815916f6042c5c380ab16e6007c10e815b170606dc26684d11d3603041d28adb0faa2dda0dbcb7f23c6004c5c980ab16e60804037810b170e0294077821d1cae153c2a98b8f09ea17120adc18d23c6004c5c9815916f602ac5b9820100de042c5c38053014a007c012821d055639bc3f3815b036e1cbc3c2854f0aa62df41ec8b8f04520bf4060865d0cda2e2421884910b1a3dd2155c10b170e02ac5b9801f043a133426880c1171603941d28adb10362dda0c6d1e300262e4c0ac8b7b01562dcc100810b170e0294077821d06960d145c18b7d07360f740c6815b037613742c68e63171d004e0ac8b7b01562dcc100810b170e029430884df00260aac5bf91e3076e0e6c2b48b828557004c05f810b170e05645bd861101562dcc10080ef043a0ce419e8b7d1706093c8e083dd073639b42a787e5171e1d1439786af0375004e0858b8702b22dec30880ab16e6004c8f1835716fe05561cd91b88027042c5c384df02b22dec30880ab16e608040378053014a1c6438d8e170efa0edc20a8b7f0556005c56d8013000a11740aa8e0c882b02ac5b9815916f62e040858b8709be0804052806f00a61c6470b8611056e40745bc43b782162e1c26f80ab16e60804052806f02b22dec3088e2a86af042c5c380ab16e603bc00f821d018603440608b8b09ce138c5c78b4917110b262978f7482b305648ea41b781562dcc0378201014a014c73b415b81562dcc0378201014a014c38c874b1d7505660858b8717020ac43d4410b81562dcc02980a5036e05640ad8b7b0c66189c5c98b9102162dd40378201232e06dc0ad8b7b053a007c10e80c301a203042728b8a82170424085835682b7056c0558b7307360b245c18b8103f60d6620b8b76859302ac5b9815b07362e0c5c082c905f310545bf42c981562dcc0ad8b8107362e0c1648adb036e181405280ef004e478c17c84f3082e2ddc0bf90a31b820eda17cc0a523c605640db860501562dcc0ad839b170615a45c982f917220d640db86250c362e4c0ad8397004e006400f8025043a1a845c58d9b1882104a1acd1e322ea0d6400588150eb115a619e834316fe2df48f18af08593056c0558b730ae215bc10e81b702b202ac5b991c716ee07ec2b48775171603443028b8105860af41648b7f16f22e4481982f900de2e4c5ba862f0c5237ba2b4c605067a0a741a18b7f16f62df48f1902482b3056456d815b01562dcc2b4857197060e6c2b7d1c916f515a60ac8adb099a007c10e856901820d2c8d8456981ca1e4c5c584d3171d05660ad839701562dcc0128159171a05fc8ed8b8116ee2e4c58d8b7b073645820acc09b014e13340db860501562dcc05280ef004e119c2a781591b82428c5bd863323ba2e4a1dbd1e102b10b8e0558b73003e087417141b7804e06dc23442e39dba03ac5c18e8b07362dea0dbc15b072e02ac5b980a501de006401280bf0166133427884eb09ca0a845c78b8917162dec104807301a20e6c5c18b81036e38c40bc806b082e2b6c0bf8b76836f009c2a7846a82b702ac5b980a501de009c0ad84cd09e213ac2728b8f17122e2c104807301a2395c2a7846b02b613c45c780ab16e6133410484e51716034407780a509d62e24039875b02f2014c38c8e1701660064302806b15b6120c5c88627052a2dea0adc0ab16e602940138019043a119c234854f0c0a0b8c5c581b715b6471c3ba80e516ee01ac0fd829d02f2056c5bd41b7836e2dfc01384670a5e153c23480ab16e603bc5c6855d171e08240ae8dc1076e05fc5c0842516ed0ede8f1860501562dcc05290a316f60d5c319810917262dd42708fcc836f0b8c5c5801f043a06dc07587df181246c2171c02708ce470c068802708d21814233852f0a9e02ac5b980a501de08242698e5700de40bc5ba8b7b02120d5a0dbc0ab16e603bc01381b706760cf419c8b7b17062df423384690a9e181480182918e4e23020dbc0ab16e602940778027003e087406087df2342030c0738b8b15b62ddc0bf81fb0eb601bc5ba81090216120c3fe8b90834b039c5bb817f1c3906363988747049e05861cd8290815702940778027020604140838b7500de02ac0c6816117260cfc1a5834506922dfc5c18b7d16f6478c1ee8055036e06945c38757171e1f445c48b3109b21bba0d2c0ab02c22e4c1a48b7b034a0d145be824f014a0cfc5bf82930c162e441a58b831702040c5ba83dd23c60afc8778b78834b02ac0b08b9306922dec02a810316ea0d2c5c1834516fa0f74127833f16fe478c0c680bf00de029407780270e8a1d1c726872f0e2a0b8c0dd84d70cba06920dbc0ab02c22e4c1a48b7b068a2df4127833f16fe478c1a58b83017e040c5ba8107020a02943028f01170e171c39a829282c302ac0b08b7f06720cec5be8b7b036e1d141db860515d9) (ReplayFast.packedGroup 6 0x2e4402f8b7f170202941598b7b057e2e340728adb16f202c40548b7709d202ac07780d1170d03be31087810cb610ec30040d1864e478c007821d01a2181422d86950cb617740778b7302fe1fe473e8009073103be0ca817102de156c2b38d4281a3092419391e3001e087414987430df639f40bc817f236a2dcc1d681711706153c0fe800c8157003c8f48b8f00263bbc5b940a981d2029627485108137409c84c405f9d922e4202dc1ff1f91007e0758c0880272ddc56d817f003e004c5bf8b81236e026c053805d18e22dea00fc21d00b60cfc74e40138026087402e805f16f62e1c3ea881b09ae0e5c5c18b890dee104c7ca8b7507b2007a02dcb7715b62dfc02d8b7b014a2e0c054839716ee2b6c00980a7099a08742e285c30156153c36c858d0a563e545ba914904be1c8c394872f0e9606ec75d83d916fa0bf43358ff9074e2e02054cadb02fe026c05491cf22d62e445bc86230aa236048c440ab899a1bdc5c484d7170e18cc34c40a596ee2b6c02d8b7b099a029437b8b8909ae2e1c3198ebc814b08740098f9516ea007c1ec83ab0825016e40d8b8108322e0a00fc0a7099a1714465854f0b1a016c3eb401386920d2c5bd881b1705003e0858b8700262dd400784dd09ae2e3c37b8b88801f004c5ba80ab16e60294077801f043a04345c78199001e03445c9815b09ea03040aa8b8b074a3a9c0728b7716fe2b6c0bf855482ab042c1b240d182162e1c0c68b7b0c2204345c7800f02aa06640558b73014a007c00681fb16ee471c79291bd15b5003e0cc818d16f6042c5c380ab16e6029406881b7172618440078b8306862df4576874d0efa10b45c240d1817e06640c68b7b021a2e3c0858b8701562dcc077809701a2478c5c58b7f05c60cfc19c815d17262df4394861109f506de0cc818d16f602ac5b980a501de0d2c1a28b8316fa081c1cd8e96833306345bd810d171e042c5c3821d0a9e066406891e302aa2e2c5bf80bf05c60cfc19c85bf17262df430888c1209a08a20ccc10b170e02ac5b9854f021a2e3c00f819903f62ddc8e38adb036e3c948de41b7817e2ca20ccc18d16f6042c5c38199170606dc19e834306962dfc5be8b9300e2093c7a041b78a9e06dc0cc8b8302162e1c22d818d16f6004c5ba80ab16e6014c052802515e238545be824907c63dfc5bc8fb505fe383c5bf419982162e1c0558b730a9e06345bd839b03320a445c9815b08b602940c68e2b16f50a460cc818d16f6042c5c380a50c2238ac0dbc10d171e004c5ba801f043a01cc5c484ed0b3a3dd40604199821a2e3c0098b75043a02fc0db807303322e220dbc18d16f602ac5b98053014a1c543a381b717260d147498b7c836f042c5c380a50c220a520c6c10d171e06341a08b7d06922e4c03880a506762dfc8f180ab16e6014c1a38b83040e1c6c3c482290e2a1c9405f80ef043a06dc5bb82911c621f5c87582b115b50a462a785be8453004c5ba810b170e16342ce87ef171106de0c6834116fa01c4052833b16fe478c0558b7300a60d1c5c182070e361e241a48b93017e04345c7801316ea042c5c382290a9e06dc6d78b890b1a1fba114d1c715b6063419d8b7f23c602ac5b983471706081c1a08b7d00e202c40868b8f00262dd40858b87014a03bc71881791d5a11e40e28d9d171506360c6822915b6042c8e68b868453042c5c38479031906de276911c833316742df418d821a2e3c00f821d1716139c06080e515b6042c5c3815988ea2e120aac01f043a030c06880c109ce2e2a086c10d02b22dea086c10d16fe042c5c3818d172618440aa810b170e02ac5b980ef06720cf45be8b8307360a4475f415581562dcc0cc815506ad06660858b87031a2e4c30880ab16e608242a980a5001906360868b7f01562dcc104810b170e154c05280ef067e16dc0ad8e57031a0e6c5bb841b1705056e0098b75004e0094038807316fa056c5c4418d821a2dfc19f85b701562dcc104810b170e154c05280ef1c6205fc87582c315b504360558b730412042c5c38553014a03bc8f1810d15b6471c5bb8199172206dc5c9818d23d638c20c6c02500e201cc5be8b89031a19b488441b7a3c602ac5b9820902162e1c2a980a50c2200320c6c01316ea042c5c380ab16e603bc1ec83e317060e6c75f8e291e3d04368f180ab16e608240858b870aa6004c5ba80a5004e0094006861117260434038807316fa2e241a2815b89de19b417e81cb095d04360558b73014a08245c0810b170e154c0778e311cae05fc1cd916116ed00363bd800d08b9004e0858b8701562dcc02980a500de08040ac8b7b076e2dfc0db91e30c0a004c5c7855309ba1c6c3be88108027056c5c183b716fe063400f821d055603040098b9302b22dec05581b302162e1c5b980270032043426b84d11d362e241d28adb16ee1f541cb8ba1045104360ad8b83076e2dfc0c6801f043a478c15580c101562dcc100806f0366014c05280ef004e0064737872f082a0e5c20983d920de06ec086858d05911056037815916f602ac5b98201076e2dfc8f181b70c0a0294715415b876e2dfc0ac8b7b01562dcc1cd815a876f004c5c9815916f602ac5b9820100de042c5c380a501de007c10e833f0b6e0aac06091a101ce03ac56d8b77171605fc2688b810eb60e6c8db42ab80262e4c08582ab170d06de0098b930216)) (q (ReplayFast.packedGroup 6 0xee421480fd00ba087414c82a300563f6c21b90191eb21622149c3b9056207948e5400b85260ee415891cb001608340dd8f5685630ee48e581a5841a4212005c291034a0a4c46881b309120ee402e907d2396083412081e703760ef436386d7055a0a6c15390bd01820c842fe88d50586070c01082b1092e16646bd8bd31ae2002c25c8a708587439c0ea4293852e0a4a005c7a700161e3c46d88e70f8e230a005c7a50f4e1fb43c786dd001629c432587c711b10ac60ea837705573d5c2c44297843a152c2c5429384ba069414888d116d635542408d7a85230864769425d843a1b647ab857706ee0dec114c21903a906ee1bb8cfa834b0ee40d2837706f606ec0ea421d8d761b0c1de41bb841a0abc21441a5837631b47ab83bd07721aec1578429041a073c07e85890a9206ec6368f570b7a161c1dc805d034a0abc15482b5053610a47ed820d1b8e051c581909711a2196c5fc8c9117de220a0ddc1d703763d5c1dc82af05520ad421481e503ce16242de909711a22dac5e98c910e5906ee0d2865b042a2cbc0818e110db20f0415482af0852079c60d80ab208106de5dd8d2918fe346c6828d311a6a338c036830d00ae0cdc10587c4834b1b5c6754199a2aa11fc5ad41958bc6177432d418d841a09120b0c6450baa1f6a0aec48b097616520adc32d15e105666058c5a82ab19f432686a4821b0fc44e2410b8f3a069a073c3ef149d034632a85f6815b087c2e240a785da19da046c49d0ced021e26084c901be023202fc6c10d720eea01ac2811831004e1a58fbe801f0354774400b91c6239c72d88de800b1a4434c84ef0ced000e0438cee800300048e28b7a80032e04000833317060c9c17c400182b202b4000800b170e000c1d28bad09a6470a001c00102aa003c0ac80ed000a2e245bb800b170e017c5b98adb00262dec00186fb0e421d0c6da8f650a9e18148d187d6800b017c5b9815509b613640024003800600d2009d1a900be2dcc0aa8adb02fe003c5bf8159018639f406887030de2003c5bf80030002002c5c38159018636046c68627172645cc5c8400f8002029c02f8b7302b2030c0aa8adb01d6039c5c58b77001e05fc8dd8b7a80070004053805f16e60564061815515b60e5c0018b7b034a00041cb800316f6004c2698b8f09f2002c5c38159015a055407682971759004e02f8b7302b2055456d8b8b074a03ac5bb87d516fd000e0ac815515b6003c5c583a501d6000c5bb400f80162e1c26984d5171e2e4c319810c8017017c5b9815902aa134426f84dd17160e94002cb9300262e3a000c00b00be2dcc0aa8adb000a017c5b9815d036e05640ae805f16e608045ba800b00022dec0ad810b16fe030c0aa8adb001e05845be91b3235105861208fc282bb002c0008b7b02b6056406181551d962b6a0adc159001e01c40378b7d16ea09747e18f7f083e455a000c00b02aa2b6c02f8b73000200165c0817f06b10006005805f16e60564061815515b6056c5bf80010e021c0c8b7873f0de22ddc1a981fb07f23962000c1590186055456d806502ba0004002415d82b2017c5b981fb16ee06ec1d2400582b62dfc02f8b7302b2030c059815515b6014438a8e0d17921d1c002854f0526116c77f415ba356002a085c05f16e605640738b7703f6030c0aa8e5315b5002e0ac80c302aa2b6c028805f16e62e0c103800b0e221bec0858035970a055456d803502b5002e0858b8300be2dcc000800b02ba2de45c2815b0df61d0c0b0916b16f5056e0ac80c302aa2b6c007821d08fe01941d2815a82bb01cc5c4800900be2dcc5c1815902ba2ddc0c68b7b073620243a48dc12006461c2a79178831b05645c1815d16ee06341d2415d82aa2b6c0378b750002017c5b9820702b2030c007821d02fe3c3c73e81d70df607343b383d90801042e5c1819516f62e140ac815515b6042c5bf80eb08fe2e2a085c15d00de2dd4004839700be2dcc103815902aa2b6c007821d03320e945bb817f02ae232439481d70e96042a0aec39700be2dcc10381590186055456d80510e221c5439c872502ba017c5b9820702b2030c0aa8adb00a2003c10e8b8b074a03ac5bb8b7f1c72384c5ba919f1cb1065602f8b731706081c0ac80c302aa2b6c638805f16e605640aa8adb02fe2ddc8f983a480bf05641b3819504522dfc1488b7b032a153c02f9163171d017e193815909ba017c0ff85a880bf0564061815515b6017c0064291801e08748af917d02dd017e02f91bc832b003c10e8194845345645c3415982b22e2c0ddc15523e62b6a0dbc1fb16ed05660ac8d9f170d06660aa847f15b506568af81708323063c0b8405f8c22182c02f8b9282b305540ac8ada831b055456d815da2d2120c5c8415ba36a2dda0aad18122e205745c9805902aa2e2c072821d02b613940608b790ade456c5c8869f0646478c8e38b770c1209241498dcd0e8e0c043ac8b7d0fee0d0c5c1415da2b601640aa8b8b01ca08740ad84e50182478c1a6800f06920d141a58b7b16fa2e0c8b88b79059a1d3c87782dd072e0e6c5b9819102dd042e08581cc82b72e1c8ad917b172105567328b80821b3e0c5c6410b87b23c7a001c10b23260e5c5bf91e3043a0eac5c1810d17020ebc5b9919900063f4a086c10b072e478c1ec8f1f0ed61bfc8cc410b82fe4652068d1b316f902ae2ee860080bf) (ReplayFast.packedGroup 6 0x431c01549838d8a25de0088eb2860f0044183496980fe1fda0f6c1c303d924f683981f4927700446d991449267004409d8d92851303ec0b842359db205c2118c2891bc9054e0a9820b04c1025e11a80970461247609f854a8c97192c364867d0c3d244e0458320921b42bc6094905827e152c3618390920719f435248e7a06e1afc7a648e38baa19142f848dd848227e246dc8f1120a257246cc5251b0d235647b83f712c1234e36586cd12d20fe448947418e822d9c6a98d60919b0aa489043458ce219dc1a290fe900f0d0c3ad41399eda1b0c09c854a8e83201c3a08b5e9197004401548c992f60fe448e455f9f0a157a27ec67f09fa1a92461cd1f1a5a11e45a046a38d3a1a8c67f48b195822b0c3298ad2906b20d44fd48918b0234ca0cbc1970851220e6ab8d6508e235ca23bcd631ae211dc6bd48199b2220541cc41518db215e40a886c304051d36365874c8ed3360c2a542038a263ef20dcc2031d760f743b4872f03710f2640483c8902b1b14408c5330a6200aa406cd350d42338a404c43d15ed1ffe1e984288ffb16ac579421d8f2a08723fcc0a709de3cf2170c3f307de2432127c24f05c11fde176831c8b6b05f42da47ef80de39ea3f6ca5b089e29b23f3cc8d1e5a203202cc059008a44420f6c12303d91f9619f865b1a6514f629e8a6e8fb736d432047d787e60fe44bb44af895e248c1f888f88fab336c5e8830519f11a7e6ba869f19ed1f4625185a50b4e36c435f867880cb00c4066818100c91f1e0758510802f34d463f8d291a36005c65047c581163532133c2eb0bd6099a3d4c5470d7e18023cfc5030d5115fe2bf85468f3b13bc25341139122453449a811313cd1e4e3478f1c8ef709c413f802a822b1dec4998115022627923bdc8cd111e046c45847758a561dd42d04777855e2f3c18c432f86660cbc64947758a563da478985748ee73604150834921611d962b08f131ed11d6e35e86c323c91d5e5e383ef07ee2482082c10523a118e636086bd0d86098c5e791090c711d3e3a789c307e6240a3a7c3f707de246a3a6c6cd14491b4e3698a3282bb16b427f815c8e8b049c09b802a802703a400942e386f60b8a3a0c47716a91cfe24c912e8e6b032487d44a9804a12a2399c4d72061133e25984ce8e6303ac05242ab8daa0aaa396c19d0ff5064610781908e4f0f54898471b830e29e20b3c57f02cd1c0e36a90d28dff13bc5d046f383b242e2377c3cd21990d660f5835886cb07941b246eb842a3842363c52b1e2d1ace1bd8ede866b0cd472044a9803212a2357c01916c91a6e1bc90488d2f139471e44f38ce219dc2798af484ab095416942918b3a0a42345c04d1bf51a1e7b38146849308ec2144077860a01da00bc249002e1d1c3ac868716ae338a343c47908ee2cf41638d328cd30f8c05780b11faa31e407e91568cc30d143368f328c931aec55e4199a2aa06646a4463795de34621abc6b90d820d5a318c13d02560c0a317c45317e518ae33d90668c5342042fd86bf0bc2152c7a28d9683bb393c0ee8df886db0db46f8461f9f521b7a30ec4f50d2d165e28c8fd70b2e043c80d45ff88e217fa30ac29f1a95004e274801280bb01741dc45ff8baa192430a41998332357a2e3c3611bc116fe2b38d8107cd16de5688ad90cfa2b5a2dac06d00a2031482243b584360ed474043c98792435409a8dfc81833c5c25180c1038316ec0e045a98bc6179c17e4599820a0e022cac6770aef19c41a286988ae344d477c456f8af203ec3d94569989630040bf8b208acf0d1c15040238916008c330455fa106069a2aac40506ee3d4a2a4c36d0fc5150e2b08b2e8a7b113c2268a5e89f704f483444df82fe2ba2268c17f0de512ee0dd85ed1bd6006c0a144af87f20fcc4c14491839a074c10c85a088d73be4233445b803600940a2442d827604a4181441587a60e3a1e0c4d91f450ef60f8804903dd0ede026804b03e50eae14c8bc485b70b6c40643a5820233521cdc3cf0536102c57d439981fa073a1b2c0fd041a073a1acc0db011f012404743579df211aa1a0c8b3137a27ec4f6879f13e50cfe40c833d0caa193c55d433d90322b1c2f788190a850bee01482f505f60d14349433b833a205a19cc3d5159d0cb67a185fe86030bb418f42f98f761d7435985f285c7101472f810307960ef2164c5230a4e4152161c4530be10ac67ed804d21850aae2f284630c6d0a4e1b783c917890876356853c837b09f47ed41bb804e00740a141b7935e267c281898880bb01741a48e74816b13b47dd400b8772002c05a8293212e0ab40de80b500160a4c84b821d07720174214820d0376073c0ea83bd03ce3dec36b8291068224ec87290bd054e06da0dec21d06f60ef436b90e5016a002c14990970772017414882b1239606f412081e7055a0a6c15390bd018213bc0db4297866e38fa149c21d0b1109762d68aa0843b02d414b825c816b002c10e83b901fa0a4c15581e502b21bdc16186d91eae3d6412f8377086e02d409e858a85870aac0f2800b052616240ac42ab852603f400581cf03a608341bb82ab02b1002e00580fd036612241dc82c3039e074c05e820d06ee10a47ab88d105460d847ed8e0b11aa050c00e84a7099613e42af88dc8587002c161813d003a1bdc1dc829f059242346d042c9843a3d6446885851a610b0e00581e50dee))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc449c43c78dae0dbc14f83c71bfa0eec1df81291f0d0f5632c8612832f0f547b78fdf154209f41b0831b179e201c0cb82ca9787020c5e14d19803a02246a6463d88821aec31e4a5d889a29725b7cd591ace11d45b74b4d9a8a2d3423a8d3e9a1f09f41e88b7906c21ddc67f8edb0b16343a3bbc049008a1ddc1654cff86c22de41e8814119fd33e636a86c119f22bb267fc27d06362f3c67f4d0f9ede1b043618fdf04fa24cc09d8cff0eee189c15a84411ec6066267fcf6f04fa0b2c6ee806b1fc202c43ad4cfb88c6274a67cc4630c8133de1b786d7078e0a7c1df816b20ae28ba66acba1145e0e52666c3731742152a4c7c3d515da3352351c3d10d8614a429383068d3f1a8c34f48c991920fc4703492d931e0fe449649818d1e008230ed0910c3a3332490c98112420fc447b498187e60fe44c0410b87ae08fc085427b84f60e4a66acaf5004a0c1a43cc8791e5e21ba643c3171ef918e61e8827d06c21a3c7b78639063506be0d78c6523a131ce1418fc6926f24b47b8893698e3089c2e84c65836203ec0d74a9b9fae3dc454d48fd839223f42d286c30dd923f60e485a6916f1b2447e4899916e0fc444c4c5587ee280a4a0c9f507ee25023b8c7711eed24ce5a7828304e624ca5acc21f0af92d3e1c7839502762bb2499c93315da0e4255dc21f043615ea4aec97b12b9288e1b88dbb1e660f9a327c0bb05ee193a1c9c3730725193e2048f348bfb17f4327833f0c860a141e88de491fb1b2c3668a228c9f23f42fe86430caa195c3278c87157525f61f783f512f9110e1eb8442942f0a1419c455f93760fbc50b44439be604cc11f81f50abe07ba0cdc44303362d3c23e8b58971b392c59d847b1a3125864de895387ea25ca2fecb8d006a23f45c682850bf9184e142861291fb195c63948ed98aa31c44b048d591aa335463248eb91da0fc41f983ef11d523b647e895307ee23b247ec3f907ea23f25c3c3d506e236ec81e8273050604941818b8692f70fbc1fa897a99df03ec8c84ceb81fe051266dc04b009a07d211ec23d03e9144e4658b290a2533561c183f511a932362948c2898f3195c5c690c9171a323482d8c78991b195c6464cc1880a10a2648c3f5132532366468c45171932361c18b8d0c863154643c2810c0531e63278a0092bf257c1f883f91392008448348f387ea0fbc1fb897d004223ca639cc5512c23194638c02107e22732632c3f9121531561fa83ef11aa00844c04c458c863b8a614c28704ea232a35ac6e10fd61e543ae86b50711308620583b897a7177c2f08ba08bfb176c32185fc97933e2c0524b6b98aa190c84085fb0d7e1ae45e44adf8bba3082208c15911a22f4c5b58c2915be31120edcbd3188a076c639416382c610441dc4c558c86180a620c26306353036291857c830b06141dc41c18a5607025ebcbd7077d302e05780b30b8502e605780b882d305a48004c098a4a1b125fcc0450a9516a61a185a897e701241904bef881e104407b4bd786de0eb40b880fb07212e860a08ba08a9b151c29387450a992f4649981f497931a2c2a54bc789121d4a5c6c65517192eb607e81d288b70ddc2028c871cbd05468a9845b02d605425d0c12d11952e4e1e5836708512e461fb89fe971f0dec8444b8d8cae2b225c5c12b1195271e095801092bb271c1f8895c971310141e58e5c8d671acc7ce442d87a240f41b88dd104e60a0c34783a5170e147c21685e3025a04945c04b87874a40225c2c52d0a3d2e0e3618f4497030dc46e883d10506376481e8b7f81fa0512406c80d1a512df61f588dd107920c60a98e188d1f0dc41e88f6e8d1b42b4346868f107a20c407b45758af615d42318f6496f70d8486d8c1a96f30f447ef4b7787a21c9c7ef827d06c204ec16a909300d52dd6346868f01ed1f6e3ed8f1c96e731b41e14b698a46147a5b3c1bf16052d965b284b596ce12d42598bb296cf343c25c8bb696cb2ee469184b71a2124f649e81f296b70cac1118b578456383a59ac4930f8d08de59a8c5482ef06c40d6823702ed2d5609f90c285931afc1644b1b842e41e21c9c45b07251da61b38b1a802300443b44af980222be25a4c0111819054600881509033004440c481580222052408c0111021080e0088202879300441e4468b80221a2a3bdc0110ef51d1600887448fa300443e844f3802213ca318c0110c61030600880c0802700440094629802218a227dc01109f50cb6008832c816b004405a43a580220e92181c0110605147e008851e885b004421640038022000a598c0111c69007e008801e85df00441774b2d80223c62594c0111e852c6e0088e98961300448744b038022428257bc01121792bd600890d495e30044677423d802208f22e6c0110b991b1e00886c695df00445eb483d802220f2576c0111b112ba60088cc0945f00445174adb802241da563c0111b652b0e0088f98958300445b44abd8022360a550c37107aa3dba53cc9771e7929c678385a494df00440458f79206a3c6c85e81f2944b09a45124a6d8f8e0c8252fc6511389166e0458f1b03e612242cd4a5b8bc6423a512c361122527e6045831e8f7f1bd43df86a693cb03ac6e749c59f1e31924e1c2ed2022029a4d7cde90ea519d633a83e321b11dbe27a876e8ceb127404686750bc63b3a4c4cf4d15fa1afc24e808d21fa1692015c0111022) (q (ReplayFast.packedGroup 6 0xcfc59d41b18b020d7c15183c904fa31cc1e88197215606c4632838d083a14ec4b18f8512ee479c53a8fb3086622466da86768a770a1429d87ad867e2e021e9c50b0e621a4a1e4c27d04e60a1463983d1032e0aec0ca865b0b02285c1e4823b11221eb40cc43c9885206bc1e983c9152b378c33b4a1787a21604142865b04fa09cc63981970a16479c50b8243131e2dd434947ed9af6307c5ea8cfd1ae632ec63a81ff09a601b419380550fd92a0e6948d1b08e2344a4e5ca6915062a544e58ab4911f32cc6568471196d223668d8b61167911e664d8479193d0f4e1e98cc1035d22260028672910f36d43108f4e910b2234444888f110a221c3668bf6966f25dc33948b19b8a0e52241cd571aa2120c5a948919bfa2e1a3f6c0c71c41160e25c827b8c221fb20cbc5831162065c1e8858704f62cda0cbc3d3032e22446f283d30b06065c2c08b8a9123160c0cb827d1122268a548ca91089629fa458c19707a2160c4588fdb1ba236ec16a82d106e60d7c1508105125d22c62c18581032e0a144588b80832f065c1e88dbb0b062e8447a83d120552e86558892e832f0e0c2c18285032d09ee2fe827a971b1f742144613878a184a5c5c8b11a652e1e84e81ac832f2ac40cb47ad871a04943d64b37966e37441ca86bd0d8201146754b3787a21ffe1608d328b07160c3ff85870bfa2cdc5c0c3d11a652cee6ab8b6d163a11fc8838d72966f160c5588aef87a22b4e1428f5e959b02c456647dd9296479c3ee8510959b02ec12247ff8b062b3444841af87a61ffc2c081ae959b160c5588acd07a63d7a566c2850b062ac4448c3d30bfa2242558c1050cb524e6550836f127129561af82a301ee118431d8731086514ee36b8e9486230c4429d4a4589ca1f1a51ec36f0dae0eec206836f0dae2f5a50bc9630792021a1e3c0b1015e038c1e347ad8c4a3be46db846a8e831eb47ec419b83361d024c8cd691aba197c66b48c39322230c241847d166d230e5a0847f1a2d18fe5c688c28c6f18dc31f903f167528466978d230cbe3322506c6a30a8d1a7e34f8d7d19fa1a846b9425d84ba2ada4fcc6c10bca179c4c6cba10721160e4c685828c27430c30986d701fd23964728d128b070f4456c8583141a27e462d4a0d8b06371c7558d290a0a2ae24fcc8e91572089c4a849ab8cb634ea4c6c98d15b20f5454c8aa31596145c793499989fe2a0a4c6c3d30b0208c24a4c67d1291097612e8aaa8c7f2ffc31f494b817e39520cbc197140924e61c78391009a369a497c98d129508c62db8938832f08c44a581971331239659e84751a3508c61e8823084f72b4c458864d07aa2b32118c27b129623945698ab10a0a089c4d18231116234b44cb8c5e84f7252c13d892f1331268e4a5899987f226aa4c6c3f314a909ee13d865b0c72263213dd02b04f623d24cbcdc71d5526466968b3b090234424c6cb8111e925c660b8c110d42301a4b7cb2915d23fea3d5c7ab0dbd25b67c683031659155e365855692d712cc25c8bcc826f0fbc502412784a218040938137165122e62818bfd22762bcc35490e1065607fc711459b8a323f5c087859a90cb175c45c8fd88da31464368458f9e5e163c768833110c90a3625481c71b1509ee13d83711b7640f46eb828d16fd15262ec854890fb00d4140887c928b259c7eb896a92731a4469a49378cfa2ff2496c817120b11d45a048d387de43ba45cc269055522d6140889b8c02094444ccae70bbe04f45c5487d86360c846c090da900f18045e982508bff19f42ff81548faf1b0c66646d38d961b4a03bc0c500ed089635f82248953009c254470f87be201a27dc54509f51ab617f8bca8c270dbc8a940f581ea3bc2060c52b01811546069916c801f07fc0074225887e089229fc0cf0aa10ce65778b4e861f196429f42ab93f21c3c78d41779a2e347c2388d2c820b17f41e8830f027204141b7829f037a43247ed8dfd162a2f145c48269021e1f5c47a88c91fb21f043cd8f7110f904161878c73131e179408286d5170e118c0bb8a1702620ce411f82ab057623343ff834b1636104a155c23f06722e1c639898f0e060aac14e82a321220f1e20987fe82ef0c3c0828b87027217f430988f50fae1ab41ea88c8820b0c3c639898f004e04e41e883c71ed604c419c823f0b0205dc0d582b9020a1ffa1e3c30f18e6263c2f281390bfa0f1c30988f50fae1ab4464865912e1184e0cb830e878f0f442fe83710d1e36ec81e876311a609a408786dd0fd61e543098f37078d184e49689371ee20fe44cb43c78f2a17f4309894507f217d44c8430f861e33fc7ed8cf7078d0c3e1e88cff1266009c482830f0daa14b423187b38b161eca187c9a312720f4448285fd1542161c44d88b50d5a34cc32c889911720fc4522830f142122e64cb830f12d922d645c83f1141a22d41878a3c917326344b3830f1129226e44d83f11172291c1878a149137226c4b7830f1331241667f88ef87a224123ebc7d712320fc44774cff934624e467f83f307f2261267fc92507e223ea550d0d7213605ca47ac8f507f20fc448f48f592fe0fcc47a49a392720084550494593460fe44a24aa1885a24e45c086a320b924e631c868f1a1e2dda31cc68f06c20f447ef827d0c721ddc76d892f8d1e33fa356cfaf0d5a3fca29cc50509fa1be435286a90ba207fc29c4613925e) (ReplayFast.packedGroup 6 0xa82304c1970a160f44056860908c6194c32f866104e60a0c57a860a8cc30f441ca838f15da04d4305465f815a118c329835f085a1b541b0850b0576186c15780ef072a0e3c67c86c3026a43fc2c58673020a386c4e58d751aa233646b5865f1521194e4fc913f06ea0dcc66a460987a2142c31b41978a160f440cb86090ca62c6432d88c28a7728b429d46538a160f4432782850cb609541698347085236a4241464f87a20b5431ecf5f0cb518260cb850b07a202b4304839507220a0c31e8aec8c13142c056864f009a0e3413983a50a3e04942c586090c0d193e05686d507a20e3c16a82cb0d860a74313864f033210a42c581890afa087c29e464f9b52387c2bc4635831215ca0cbc0ad207204e41e8863506e60e34165864f0ace065c150464f8c6a0f440a08aed015a142c31ec4630c6d18d6096814102720f44056838f0ec62da4139865b098d05461b7858b02a118ce31183910d861af473446239c3e36a42bd46138daa0c0c32044ad895a182e2c58482895b148c48e437d86fa009c25646098daa29dc2b746078a16120a219c80f170a232a19cc5e3227d09762608f65033506be89188b0815b06bc12e83d1067202b4861839507220ae41ba8433085207d48e881ab1bb910ce11f912284bb06bc1e88339015a04c4094813b1b8a205c6ee806b016202bc0598367085207c429e82c1050a10cc12e833f08da220a219c3d1015a0ce40358933005202c4057853d04fa3dfc14282c1017206bc20981c7130210cc4bb88908a7b3f6c6dd841286730ce40d7c1af0b01137e5cc84df17450ce629e80ad07a20ce42ef82850c0114f629e8483015a14f458e850b1b6a139426480810a2114f6056853d0b0704c40c1453d8a7a0f445ae453d8cb60f44056825d12661794550850b23ce14f4154827d0b06008455887dd121a28ca2c1c49b0d2613240408b748a7b142c1e88dd11b761b0c29e84c9088202046cf453da3ce142c01384991ec6124c0ea8ca88907120c29e847d08fe2db229ecb63090235ca29dc8f51e6e2322287c3711bae193c1cc44f39f6619da263c2d304aa159c0cb449f9cbe101423ccb2f0771076e31182ca815b02b435181db0a8d11de6da8fb71e9d118624f80f6878f11e4590427b96ca29fa12ec29f1479076e05681af827216220cbcacd08510566576898c815b065c1e88159035e3f6c1c78dbb072a1b0c35e86c106e601146e28ceb00b20f1c0ce825d015a0d146da849b094202ac287833f0cb6220a056c15904ba39141e881af072a0e3c3608045032e1af4675819d1fb636ec6e283c706e60164087865d0c0a09ec6da849b09421294055850f08c210a46f180ad08662e9432182b51a52223c0ed87cd19b9118616382ad15c509ee12e83d1035e0e3c36081970d7a36ec361834484bb0f440d7839502b20e3c3608045032e1af46758fdb1b7637141e38c1b100a0e4c1e484c083b709742828ab914421b743f58a8d0f2a2a6a0d7c15907a2065c02382b9054e0b04142827d1c8a06bc7439123016202bc05980e50852161c26581db1b6a09ec19f869919762f546b98d571aca160c6be427b8bc6184c3de8ae3082619841c88b7f07d9076e0ac81af1d0e039413e8e45032e0a1426582c10b0e02cc05882a708c2076c19f8699197635cc6ab8d651afa25ac13d446182b206bc74383d10572448c05c82c10b0e10a407280af0162065c13e8285008e09cc2f186131e3a19dc2098f7f207a16940a28b33086711dc12e88830ca6195c56541af82b209f472281af032d105626383c98936263a0d7c2b90b020b0414281af067e2f541e4850b1ae6355c25c84711aca3edc34f853c87930b0414281af067e16040348047072635cc6ab84c508e236d46b243938a2213a4349898e835f0ae41e88581058201a413e8273054e011c4c781af0a160e4c6da8a828727178c31e8461069209242794349907a2a520d7c5e309361a4c3c9867716ea0bd4204824882b30d241e8819702b206bc16a80ab0cb506be0ac828507a206bc3f241db9b6a3edc1ab8670835f06bc2c34159869206bc1e8819702b20e3c6dd839505aa0b2c35e8edb0c4e188c0248c1b14b505660ac827d050606bc2c383d5032e178c1a483d1127206646da808707260b4c31a81db19d6425a1c9c6211e39076e0cc82a90c66120c34f886082b309f41418269035e161c0cb85e30c260f541a483d11272265c285842902b21f74442903d19d6051435d80fd21b2021c85985bd03b50d261e881af032e0d841af83c91fb60e4c1c78dbb072a02ac36090611db6007420a83490542196c168434986be0d9c2c38349033110566da904f0cf10f261e881af050a161c3f28197035e0d7c1b383d10692161c5ae41db91a2076a1a4d1e70e622cc478e41b1836218243058d208363326c3038ca6835f31cc0d88fdb082a2bb41b983d1032e0d2416a82cb035e090c11d853b0ee6196a1a4cc7303623f6c20a8aed06e61b041e88dbb032e0d841af906106920b44150858107a606646da86330cf10d260cb8c7303621054360837307a236ec1b0906101562bb432d858107a606646da86210cf106c663983d1032e0f240d882d30b0210cc0d782430476263c013853b04aa36041a48b368a772dd414e8f1d094203da219c3d1050a44f43d641b187920a146398581036208ec4c7836714aa))) (q (q (ReplayFast.packedGroup 6 0x4e409d845f1eca0d2419f8124827704ec6d68dab0af104ee6f183fd067e39145c6894b1d7a19cc29d89b30b6e1ab43ea84711ab504e621482491b5a36ac2bc8dd31eca43d209ac0870572011c0d7806b1c1210a2094c0ad010e04141608273054e0ae40238e451b8a0e341d281290daa0cfc09a817900d2067457a818702723ae42b587ec827302b42bd8da5110504d636a881700d602cc09a856308d2009c2a38144826b0cfc0bb4129810e041402380ad04e60e941c68129033a2bd40c38ef90af104a60438105008e02b413983a5071a0ae46e284290582205c0358e85016202bc0598413085a0cfc094815908d2162c2bc41299df205da082c38f010e0e540228aed06e61af43618dc51b7602b40488105059a10a42b38347164a104c2318b58820b02441c78087072a011457680ad01c60ab40358703033a0cfc6994091871e021c1ca804515da37146dd80ad056a0b1c32d8cf90852118c1a58413015e44dc55d40878122432404882b106de02b436c808707a243448618129162a24cc77c858b026a2c72048c3d1012240ac04880870e4e024404383d1015a24cc13e8f6f06c22ddc013852d18921af409c409187a22b4c082808707a202441c8814102760794895413b815a0f440438391025204ec09a838f0852101c0a8851f04a905462968ac08283021c1e88091072204fc7b58105015a05042c58483171a3aac75b84e50c45050604383d101220e4409d8129015a04d632d8b8512650246082808707a202b41b88135047e04c45678583034e10a40fa81650ac2012c0f7841315da334c0588f150932024209ac37306ea1af43618087015a04d40a8858b0f66181c25684e502821444755846301be2f420a8c13506ea1af4361808707a202b449987b308c6196a09cc2cb0f66189c32d4105826a041404383d1072204ec0948f6b015a24cc5c2812d8b161f92082c12d026a0e341b88375010e0f44056893306be0d9c1418105047e069c0b281f501ee321c4ef8f4a826b23bc043412d87a2021c1c780ad18922b3c5a783950252041635e86c30b161ecc52284630cb6120a043c105037a04d408280ad06de0ac47ed819707a24324139812d010e04e41014087815a0ac486180871eca0f240a8412d826a04148648fdb04e602b41b782b12186065c7fd812d12ee04e671b8086826b08ec08241258a7612ba082c105032e049409a813882833d94272906c82733d94327827d0506021a09ac10507a202b42318135072a0e441ba8a2e826b02b4082812507a204d4026838d04e610cc30d862d05a504d616a862705950496082819707a229140928395072222b41ba84c5086e28ba092c197020a04947b2835f06c2411c26291e70fbd049608280ad08ca1f1c08280ad08ca04e41e8835f06ce0d8407b9047024a0e3c13982830576197a092c0ad085a065c08284630daa04e436186c115da43fc2628c730b16120c3108f970b761dd2082c139020a065c1e880ad024a0e441c78763009a09cc19f865b026a263c0a082d304aa16fc2b380bf0e7e10a46dc8632828302b41e88125071e0e440268763067e196c09a898f04e63dbc1af8367115a050410f83d30829087e511850f13be20f20a0c36706be196c19f8269009a0f447da814123ce1cc41c98b310a7621d44d141358b1634ca092c3d1015a1b0c35e837506e20dcc3d98c73131e1cfc09a82850cb6087c16982550ace02ec05f8124843f0dc405683750d7a1b0c3d98c73026a09f4142865b067e09a41e88367043e1cc41c9853b0b6e34ea10fc28507a2050632d863e826b0f443278f5f06be196c16841258852170c3194105815a1b5409c819707a210b409a827d04e60a0c09283910d861b041ba8aed0f6604145719139053a066c5e483c909e50416056842d04fa0bec13483d50daa190c466867b020a19dc5e484c0820b10b41ea8489093604145658741125d049636a838d074a147c092858b0add04d6056842d0daa0f441ca838f0d860dd43d98135131e182c39f85c10c6d04e60a080ad0a4604e41e88a0d0ac60284096821f04f61a2c1c68ef884f704e41e8838f100e0dcc32d84c706be0b4210fc4630ca505060cb813907a202b450680a1025a050410f828504e628bc32d84c706be0d9c0cd91e71b4a05bc5988c0d0d72274a10fc3d1015a148c09c838f100e1b041b987d70cb611042638b350335050609c819707a22834050812d028202b4291842d0a3e194c4fc838d0882126c249863904f6087c3e382af0335087e14e86d5043e265c5c6421f88760ed4606821f082510ee2148e2d099509ee36a852302720b2c309835f0c39065e0cb83d104f60dbc05686d91df20ac48618fdb219206f4139823b202e3d54096852f0d5e10ec449427b832e432411d865b0a16066a11dcfdb19ee02b20cbc50b07a202b40cb835f06ce182431a827b0c7a09cc14182bb0476197e241843b8b16454421d8af484770f44056838d15da117c24180f70b16159411d81a68c7b0f4431e82d084f7065c1e8827b0576142c461427b815a148c30486351eca065c1b0836701260d7c1a6850b07a236ec1c782d10d7a190c32d80ef21fe02ac32f827b0b6e28446428cd117820c240db465f8a121fc437a89210d521414280894307e628d231ac50b033618240cb83d1057618f2305c6350af90b461c782d106e6) (ReplayFast.packedGroup 6 0xd844fd89db140e0dcc18d8c1b05ae20143f382cb14060a7c5ce844d1fed17161958e1886e701641eb86e306e622ca2c2c585021a31342c28059021a27fa2c2c5c507ee253c2c2892a8b8b17142bcc5fd0ca215e22e2c0590af517062c58be68b0b297c49a458386da27322bdc9e7138a276a2bcc05911aa0d8407c87568adf37cc825422589de089209cc5e9027115ae29385468acf1b0c40c455f809a1dda27dc12b09f5155e024893a8a9319d44c4453d81661f42124c3d7049114ee28186e315ba1fc43f986f50f6a22e45fe8af322761a0433f81ff16ad14be4e28a928a3f0fdc28bc3ef1249131e07c830121260214263883d0ff21b044bb81c31ea10d1e1769129068e006400e8f5b094e1b0441b8f50894f029c3fc84a68a1f1b3450f44f583ae20ec41f81790aae1b7c3f887f30dea1ed445c8a0689e71bb42e244c785da270c1f590a509de2d9a257c2ed1e7a3c0c5ba8888895319ec852449387e626fa241cb91128d0a764b9898b053a265223cc4530bed115e195845688d3175436843b39ff214ac1d9408f8092023a1d9c3b30af911961e78d32831306240cf907c88c31afc44c854a866b1b6419a4433879a120a0ccc019027a24f2086c19906c2306408641a388ca2812086c1a3015604321abc377080a3dec39e8334834706641b084128333068c0cc84690cb24412128c43311961b0c231857c8333066444d81990156068c2548321100a0c6c1288bcf08f109461908405079610a41ac8250833302ac0d1819906ae0c6c19083cb08c243142148ddd03ce0b2c72f8bce88c3102c202849286af02ac0cc810d80b20e5401086e30fe21bd408688ec833311842c084a906422014285860106ae0662256c4051f3d12a623080ab03460164234877106ee10147bd873d066a120e22082ca88d30f2c0d144618156068c230846906360c845e7880508f30f2c1654469834602ac02c877108c30ddc2028e5f1d1a0c841e58f530852063606d818c88830f34214818b1a950dd611c90ca8347068c44d8059088202ac1ca84610abe1b8c4de87f107de1bd460c837488c3110405581a308f228c40eb8059072a1b8c3f587f10fe61e5437a87b51452287c4de8a1b1086210451389b7117111060d1889b090611a405584410d9a01641ca80350b8e0b5c36f87eb0f92118430085d309521f9c3338a7b09162a9a254ca0507de3d1c51f8519149511861ca86cd0dbe1fac01a805914ae0fbc2308a0489272b9c17e4483834611042e3836118360ba404286010bbe2ca457881c30832107c43e812303dd11a622081a3015612a423c84690c0111e60e390cf0c0111060d180ab00421b3402c8395183223b436f87f10dea043608683ef07ea25e4479897f126e25d2086ca05021a110449b895e88cb0fd423244698bc22ca4042909488cb0fbc4bf446193c627c44e68a010a321522220c95507e226fa086c10d12b510ee06981ff1c1d10564f18fd713e1068e2098c1b100a0d8401a85c71b020b2c02c8395082a0f5c0d1842d87ee253a0d1c90b13b227dc45786e309fe089c0d144158826306c4028361006a171c6c082cb07ae01641ca80ab05ae105417f8a2d07ee250c21689290fce249a216c6e30fe61ed43f886f50fd61e2c2818f3117fa44ec5798fa721c20cac4a481ff01a620747074415940a1f9c45589f5120e275c1b986e288270164208cfb11f350f561fb892a87a7127481b80a70b2a13d405e8a7087a31f4c77043c9893a40dc2ca83bf89d213021dac3f711ed023e06e808f01620bf21d2cb7307d10e563218f3b0bf90e4e2f187da8723125c07b438f84b63bea1c6c50b1a510dd650a8a0f141624dc5094373844e1fcc3da913a86e3145c6f6435f8c863b8c2fe434b9a3e345c496817686930a6414d8144868f44a40248300866b11e41f443078b0a34ca17dc5bd08210b4627a8594853b1b343174293912e3f5c44a42859eca3cfc7aa856b1f010a0e46289c5119d09f660e8c2508ea2c1213dc4df17b20c3411b4273969a09cc5a2847b1a7909ce2408473168d09566e784c8849f117c2ca423b9022168a0c2cb0d030a315a10fc1c70a6212942d341db9fba2ada0dec6450f7d06be2f482fb0271065e05880b30d31061e0ed82d481bb037418d418588ea31620bfc37d08810596071832082b316dc69c415193c22a920a2c2f5111104a62de812882830614214413b855234ca09cc49b0ced04d633e8abe826337dc2d14129810e34c2092c1c108c21b1a082c42703e102b65a08c5f02fe3052043cab9155a16b4551405987a2021c056854f00b20e5c7ed90c305620dbc36c82b9054e37142148293077e0ff42028ddd00d60b0440b816b219206f413980b3060e378c67b8ebd1df2402c19f8105024a264466b8cb51ad233d4356824e824b11c46578d4f066a356a082cd79197235b419a8d6080b301640438933004e041411f8fd102622b3c39382b908522e340fa908303de3ca47ea4105926600740138087015a37740d7806b016202bc1b384290a7a104c0f8827d004210b40e38669012325dc444405995de041404380ad04fa3dbc1b0868f16f21af436083731b8a01642148091059a38cc19091271296159c5e18ddd1586118c0ce8aba820b021c08282a70572011c13480ad058209cc094903d07221b0c35e86c106ea2bb4381813500d2)) (q (ReplayFast.packedGroup 6 0x1624563404f87fa02043a686dd04f6013c3a681a30db9020600f80d1027204cc7e0811103de2c6c040826d046e00840e18977025909b60688139003e04cc0f78b4b022208dc01081c3080e024211bc0d1003e04cc0f78b1b04d9068e45b87f10dea1f0c0d185ff0fd21d7c3f590f707ea08dc4dd858313d509ee3f4875f12fa22ac4dc89e906da2722136d0750a9508de3e483f5140a228c45782db1155007e0688139003e08dc135823f01160d8460d8feb04d21b8c3f587bb1fb2281417c810f04da42fc537426d8f763f6450282f907de309c51f426b848208e41b08feb05ce03dc24b8f1a846f034409c801f011607c411b8b4b04930d847f5423781a204e400f808b046d08f66798d4c846f0d8460d842907ae366200fc01f03db03440108770830f03946ff412f8d2619cc17988ca825b2dd408b4111825e40a200fc13901a217bc3b8801f047e04b42f18110825b08fc11c8241022e2dd4088c4250259026e33b809b0981007e3b8813901a217bc00f86c10bd6178c2df8003083210740888cdb051d04460ca82cc800717ac2f486c107ce000c33784c880d312743a9401f8ee2034409c83f10222007c20481bf049207bc1de8adb069a043c349867b0dc61fac3f887950dea31ac3e58414803f04441eb80d102721dc41f886e30fd61e5400f8237016202cc0408de706ce01a411e81ed0852043c0978b4b166e22240c3835107e508de3b88111003e1b8c3f480d102720fc408b8b7512ca25844ce89a908d2265200fc6e30fe21bd43f5879501a20f5c09c83f107ea007c05880b30102379c1b38069047a07b421480ed021e04bc5a584f9082a427c59b401f822e2dd400f8429107a39ac1df401f9b46007c89241118ee203440888409037e0a72088c0d102721dc41f881d70dc61fac3f487950ebe04440408de706ce07d46cc81c31fe2043c0a4858b04d60a4c4a283f317b2137c11b86cd06d638fc7248329074109ae1fa826d04f6113c45341118dc61fac3ca80d102721dc41f8811716ea04444ce8965132a26dc45041178ce619c485f839082230fd45ce813901a21dc41f883f50dc61fc437a87eb0f461e543dd905313e6280c45984c3140e20fc41d88e31ee63f5c2cb811708920c2c13581110b6216bc354861f0a0e1a0c37443f1893a40dc57e81c711fa1dba1cfc3f507e22742141c3ef1309054e400883c827304e417f80d10dc61fac3dd81530506214453589db150a286c42986cd07de28ec22a8a810dc61fcc3da87f10dea14e2141c1530dc61fcc3da87e90ebe1fc437a87eb0f1604e417f80d1050612a427a83d90a362bcc89d879f1e622ff427081ff0656034c1a98e0f0eaa014c02a88410ece10041cf451b81a21b8c3f587bb08aa1ec455944f58272054c068828309521b8c3f987b50fe21bd43f5878b05fe13d4579913b0f3e3cc45fe83ef09c207fc19580d31096383a27ac13902a60344073828289531b8c3f587bb01a20fbc52b84550f622b5222ac4c705da15241348801107a12a42f942838dc61fcc3da87f10dea0bfc41f883b13f6281c27a8af322761e7c5fe88b309c22d6a0a9c6e30fd61f2409c82ff01a215ec0a9885114c22a1450d8f5d0d9a112422a83ef14760a0c29785d71e6e3d1c28a85190a3629945e3858e850729843dd8361098e0bb41348801163e17cc17c8a7b0ba6046485687f905062dd441e824882a71b8c3f987b50fe21bd406881d7138a2a5c42b8859151a287c579913b0f3e2ff445c836b09c2054c2e2454986c2131c17687f704fe09c41f581e900210d4613482f8869f1fcc3da87f10dea1fac3c58f31117104e60688139088603444b086cd0dbe1fac3f887f30dea1ed48298771004219741a783f506d620bc4d88833131622845fe85030f3e0cac87085cb106217421a7c7bb13b620fc41d89651166281c3cf8bfd22760d3c1a8830b21c2088c38c8b1f222907760ee8af0853b0fa41bf8d8a82731b8c3f58139053914be2978a808953174c3fc443b8a4a3d346ef8da501be1ee21f9c957045e25620eec2f31add04e61fa85f513cd034632a805903ba0344366857881a30344208813903ba0bfc2eb86df1b2a1fac3f887f304d21f2437a87b51e5e0fdc4a18823129e0d843df831b0cfe1a0416b8ed10912130427c85d10d5210ec2e541dd81a210442a481390bae27ec4878b9d0dbe36543f587f10fe609a41f987a30dea1ed44e88a07095207744f945858a0a31c2254ca071eb6141437c85d10d5216ac113834d1e7e22cc18d849905d21d121eac51f0a8104e609c838b988e281209cc549082203441ea858507ee24544a786cd0dbe1fc437a8139069a107425486a682730bb409c87f701f202241348cf11b2a174c1c545858822152428f83d581a2243c5ce89fb0dbe1fac3f987a307e61ed44e883d513e6281c0eec1dd13da14142e8822716a222ca2a4c5490af21b3436f87eb07ee253c7f789348af30fdc48a4549973a279c61586de8a83243c1f989d087ab127405389c30d7e15221c5c2ed1e721fe47c4883c81a301641c580d107a90e2e4ed80d18caa0d1c134844d0716034229dc7eb0f76120e22685f6811f023c84a437388a615021a3c10d068e016424143478af216141b983f707ea147c4a1894f1256208c41288fb068e14ec4a6437380b2161448783f912ca0fcc4e88347140a) (ReplayFast.packedGroup 6 0xc1e1ef900c85c70d8414082e285f712943a28f5a84f30a2c13c88ca85b71ae4360907f20f90b3612c85988597015c03984d70e2905260fa81f101fa05220b9c56502e50b26318854a82a3054454e419183222392118c23108e61204588428f84ae016414740238bae363c01187a50f4e1edc3c785f10d3a380a0dec67d03790a763108fb6852b0f841c0426f87c23e4a118cc6308f62c3a0fccbb515c211d45d941dd80a2015c59c413197ca2f82094c20f061504562748698811b023463c83cb0066127c00985891a6604546ee82c70582314479081d711d504561e58013011a162459e81150a163ee208ac3cb0b1231e4699865908d22392046c3cb002600cc0ee858907960c3c0fc8129046217740464033802600cc15a82a70c0500ce08a801307960a542c38147167a075c098826f18f20c1c15782a906ea338c63f82890066304c2688c5b083e07ac6828bbb053341443d7426f87960a7c0948231223217741a441f984320e3208ac01307960a542c38b3d17ce045463c8d33055e0aa4671810d18fe033c089891303f244645808ccb11a609ba08ac587053e0a6c14c83cb022a07e411891190bba0514098ccab02610a5600985890829089e1608bea83f316f469888d1106a04645458a891519077635d82da83470d1c14e41598d2216f4043815882b734246738b411a3e34dc5df8c1517d60ca426e820b0b6904be64d84dd1945004e1e585890026075c0d1840d080a1f9430286d7053e04bc0ee815b1bba0efc763837b03ea052409e806b05920d9c1608f2082b70f2c62d81f919422cf411380cd06c241843b48ccb099a056a0fcc1fb03f2304c5978c3a844f0e5c1a88ee483bb0f2c650840508160e5c20d8ce3064e0a543a3875903ba37748918f2083bb32846718327167a0b2c067835305fe3ecc5858bb083470f2c0ee40138b120f2c1cb80131bba2eec166840b081a10148428c5b018e0bec30286d7053e04bc650822705fe0d8467183270345089e1e5839705ea332c46087470eb21cd467182b9058e31fc699830918f2089a17dc5890fc90b361e5858903bb07743f240138b120f2c3f283cb072e1b5c14f8b89025e0774205840d059a332c6f18bed0b520bf41b0823507263b94310801311190b360ee840d07960a7c6508b89167a0e5c74987470e861d6437d849d18b601945f382cd051205340a1868700920bea24ece8f048a036c6718735177507761e5829f19421b5c0978b890c0a0e5c682861503ba442c597836120c21d2461d876d1995103e5fc806a87e314b44e9857d09da170a1a8cb2f081d0716140836118a202240e28b7b06820b2c12e8b290939071662880890b8e1b6414c829b118e071417e8b2906ee3fe422d43198ef60c621a0c6d906a10b8e489810c838b171c17182fc82630a04086803506c2171c6288b7b06820dd4042829905364464408813105fa07142ee83f11195127603388cb210211be160860088d3439488384c088ab00842084449869230840a2443b80963c2a204c499081106be0d78c29015510562b587a9191a151a207c28903dd10262988f2920e216821f9c69107e5098636b826087e716dc68043f1894a045c01543df90d23a0a12ac2550a150efe14481f48777156c76643ab86ee3ce47a8840f06da12bc1b1896886db17a40e189770ef6021418043579d421b641ab435186f6422a1a1c1bb18f5089e4cf889f044e23e205cc37901710d062de80870a1608642c48d7086172cbc09842e187ee282216dc6bf0d861aca168c51d1de50b261648546859b0dec07d826a853b0b844e783f712450a4e7cf8afa84f70ddc79c426d950e114c54c42678a16086419f865b1aed086653489991569037613180dc817309c4133408d9e9a40dc04690d90172086457c426b853e3b1a0d6cc6d21560d940d642619d8e03ec7ce425d86f20eaa0c3c525030e3d6c717869b0e8909261bb896c846f2e3c4654199810a06620f6cf9f179e0eea0eec29f0dae10a430a89fd228d068e6e58352830f149439f869b0e8a152a09cc40515c904be012837905323e72096c31b179e0b2a091c1c307d9045e16886708223126c465406980d21afc1f8401780b2005a015c9dd0055026e0458c1b04d6366200bc655002d02460fa81f102463f5200fc497077d005e068801f0272005c027cf1b010240d200fc0d1003e04e400b8f790256013c37187eb1e36024424d88cb05d60922048d0351e36138c2448f79021e022c0f887c9012206fc5818feb12260b5c1348ed105f22812048d0351e36138c3e385111fd6244c0588e24802f034400b801f02721dc4010841f01221afc2f48f4503b9024620f82410472045c04d86ff09360f9c5c18d6e8103138c755401781a204e400f804f0bde005c0f687711be640e4040812b12ee04bc048833919e2126c67d40918122065c05240918cb60972040c18700d5005e0688139003e013c00b877100420774293904a809f04f48144017803e034409c83fd0102005c3b88021087610242f1812d1bce06cc4b0834106d609841fa8f0c802f007c06881390db6005c0108407009e40a40f78b4b03860242027c12b027a25dc44482f307be2af44c140178db6020400f80d10272252c02781af08323af423781111602378c5a590f90686095c0f781f10a8a42dc25f8016822319cc35f85eb1e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1840c0856917ba328407d80771fce15940b9817104c202f4236407b810e327203bc0610442328403b8ca303022f742b480cd02f201ec5d380af06de326401780611fd211fc2b28db5193e366c5978c9d037630b40eb8086815f01841108ca103022f742b480fb02f2038a03dc0610442328403b818117ba15a407d80cd00a205e403d80af01c705cc7f440af842a30b410d8c970176012465181ff01f60e5c1bb837906de2ba40b6814303ae08ec0578c93065e0f740718a430b22327421b8fe881c70f7403785b3037102be6a382f480f71b0435e856902f204ec11a4077989601ec590400f994201dc64f800f194a11f464c400f82be01dc64f80b3015e0a743108c990aca15740948f651802328c07180d901c2327425a842100a632545d38c4b01ca1c143c1800f099e0c9432e8717192502be6538c99015e328c03b8c9f09aa030c23f8b2101c603640708c95174e312c35084b901ca172416f40af80ee327c26a815f018602cc05791130aba326464e846708fe01cc2598027003a2c846d580e301b2407c6258c95174e3004072832b00a607ec723415f80ee327c64d815b88e23262074c1931801039601c82c118ed01de06f80e5174e2c840748ee100ee329c0728b2101be2e9c05980b10df61e0c0ad8ca31fd232642408ca50c421e047b286950856327432e84b709b2123a0adcb211fd232842ae8c99053a120465241458962142a074c0e5164203a46258ca10ad202bc0bc818117ba0a2409dc5651fd101de07280771fd101ee0bc8569030215846778bdc80ef328409d8ca3193203ac64a832b01ca2c8402880df174e00bc0748c4b0aba01ec6da8c9d09b612dc6df8c2d00ee3b8209dcca101d6325419580e51642037c5d3802f00da03a462580c309c207fc7f48e7900f7039407480b3015e05e477e856880ef1bf438386fb193203ac64a832b01ca2c8402880df174e00bc03680e91896030c09d85510e22325c0fd8c01020601ec25b8c9d0b3a173c37581d700ee0f8c649407b80f601e418281d71f86324a09dc4db193a167460541299642327c08bc47f1931045611f806a815b149c294877a81271c2c1fa8b26810f10bc25b83c11f4a01e202fc01b220500860018020806716043f2402d918e177402c80030066023436c8adf015630a4296802d068900ce573803307960c3c23b85dd000611241a4814502be102c831842908820642019c5dd0796000c1cd825d061e0512016c003035e0c3c7b280ab1852323c1e580ab0a160b0431b400b91962ba43234003806600b472f800b07961014001842903ce1322001c0331cbe06fc3b4802d0066002c2028003003f007c338402d9cbe00cc88c800b07962e2402c81b3222e10140168429069a04a404380930d9e1b7c3f587f10f461bd405682af00be19c433d86a703b502b62de8d37106a0fd44cd4093a22e0ddc7bd82f117120f2c00580331cbe06fc202802d172610a41ec80f70252021c32e85351eae04e415786e31a661fc466185650ac21bd458980ad09f213da043c377080a3dec1788b890796002c0199119005a10a409480930bba3d3c08b8115043234b469582af010e14d409c4093971200cc88c802d0252024c04385bd04cd024e20283cb08520ddc29a8f57027243c41578b411a66159468f84751a2d00b672f803303ae0f2c5c48405047e079c09c802d012604a6622833e8127142c094809305520a9c46140938432340c0498bb882530abc10c8d2c805b142c01640ad872e0d3415786a91a6e34241848d3a812731f48868ce0805b31e41bb83cb080a0164019823f011a3d5c7bd82f11cbe09045a4813903ce002c5c4911701262c4c7fd858b00b20ddc019823f011a445c7bd840505e62e241e5800b1cbe079c09c82f104822d247ab8c7901262c4c0eb813b084e080c0168d0517760a6467140939e9e024c27b85650fc9024e0eb856d0ac204ec04982af055a18fa049c093056a2232049cd091a762efc6738297190500ce88b841280170f2c5c48f7b222e397c20283d90cde1bfc37b815b001600cc2138093015a00cc00583cb1cbe10140b140ad80b20e5c15782ad1fda31e41a38d3b1a12317c5a083c90416100c0668c6d0e9602b471d8c1481270e5c6838d39190231740fe833707fe1dac3a3843519460abc79d8d3718f20cf2019c00b02b6397c1bb86f7079601647bd82f1222e10142148af70252352c7ab803304862d2424b84a301260d1c0438c811a5633945de830d036d002e72f83770dee3dec37f866f07960164178840507b2197488c8307218a10a4046800b15ee330c1cb8d35101a34c41848d04860f397c0df8f7b07960bc41b38769166213ac1838335858e18da183ce5f03863dec1798377037e1da425088cb09d60bc41b38b310cde44640ad8b89080a3cec1e58059060e02343f28cc300150c1e1e580670c7d056e7bd911702b60c1c21382bb19b63b8c14743079ef60bcc72f815b223219bc1e583771712016420290c5011a002c1018cc3050e1f920adce5f06ee1bdc1e58b8900b23dec1789117080a0cd4214843b0252352c7ab82a9054e439401982431692128c1b2815b18f20c1a094cf7b0cde0ddc1788e5f18da3fe42cf84a30252090c5a443358796397c20282a302c704e41dc816318da128c3b44309866e13843448402827310141bb83350271) (ReplayFast.packedGroup 6 0x300464d803f1896154c6518eb7078d010e0218145193d010e01c8c9d0966326201fcc99007e021c5d38081193e172406a8039193a13640ff8073096611fc5908ddd08fa11c46508ca51936064c16382c118023254029845701de329a01fcca10086326404081ff007232740178bdd000e019401f8093174e031c25b8485014a1c2438287070b5a1c9402d80a31f9e014464d8c01164213940978215015d024e0328ca1008602040ff8039193a00bc5ee80cb1936024c165872501323fa201fc03f0072327464c842f010213640658c9b01461e14225848c8197003c6cf40a3808600e464e808109b207fc0398057012639ba032c03f0072327464c842f010200bc5ee8c2d0b221bcc39b878908960f0201fc02f17ba326401f80810072327400380a3185a03cc0ec859100ca0482052c4b704a5028e6508043007232740178bdd010213640ff8073001e142c28884b109ca326c02b80930e2a39bc3928707090a3fa45d38099901603940744093993203340698b2101263252032c4590de5010e65080651642010c00780a519360c8c27280f7013230b410b8c9706520cdc0518c948133019459080810086003c2a780a51936366c00e806b0326300404c8039193a3264217802f17ba001c0ec80f50f0e0f042588106814b020401780e50aa6032c0718ca080cb0184021854f193200e42408fe9194a139423686210c4a329c78e846b066e0cc464b870f1925010e64c8043180201945908ca11fd20c8c00784e50aca11b42408ee7194a325c3108337194d028e3988ca680cb010c6008065192a0c8c64c8731194e0cdc64b821b0fbe326c049c2c708e63292032c00f06520cac64b8eb5194d010e05183230072327464c842f005e2f7401f808109b207fc039800701e23f3c00a87230f0a01945908093174e010c0528c948087010c1238039193a0ae463b824b19260c4c7e282f70962197424740a5801e0cac0528ca680cb37043808064810332846518081193604a403b8ca2810f00bc5ee81e1007502062ae84f108ce10e4017854b0b0100e601c8ba70102312c0178bdd03c200ec2718102807302046258087194607fc01c84bf193e020462580871946172409d80d5000e08ca043c087022e326a043c139007300e464f8c991942057c043855d01f5021e01c8087193d057e0408c4b0072327c06a802f17ba001c65181ff0b92078c09dc73902be021a071c0e31801021e64c8471027502060408ba7010e138c25f8e3c810f327c64c8ca108fe2c840d0808682bf3264650872108e2326c2ae812f1945021e0408ddd174d0206650802f17ba057c0d08081010e00ea0afc15f0a9e01b464c8ca1005e2f74003800f164203140b181df185a3fa427584370aba15945a48ca318020c8c07882091c6213842408ca70f0232920b1cb21018a3fa401d815f005e2f7464c803f19421a5c2ae84b1194601e4791812e82bf32840ad8db51fd1056e0d08588827736d464d4139897e04a60ad8c9e823f107c64b403b993e00bc5ee8037000e326423f803b16421c2438f847d1942329409482c1023e0e1c63b4129805e2f7407880f3180204a4616412f805e2f74003854f0aca447c6004117a2263282083c00f1d8a32248544093805e2f7407881e1006e001c7e787231b821c74049811e8207003c28840e99f9e3002032c02f00ca2f72072c54f0aa6032c5978c008197154c0748ca0815f064c76a408d80b2050a03dcd9f193d01de0078da4805f328464c802f193e003c396847f164100e6007850c805f3284007833b1b3e3fa2003c0771896003c0bc8039193e02bc0eb8077189602340f28c2d1932001c5d380cb164200bc0628039193e003c6d285111946138c03d408d80ee312c01c8c9f1d5601dc62580cb16422f740be8c01041e001c01c8c9f02f2139c271808d1e2a07cc08181d502723fc2065c039193e05e4650833b014102be8f38244800f05e40838039193e045c25f8c9d096201dc62580e503ce30b40f58bdd01e6075c0bc817d1802328406580af083e109c6518c97192a13642c88329019e001a08bc0390a16327a083cddd1641039603b8c4b02f2003c1228eb11642014401c8c9f193201dc62581f7041a084c108820f185a328c64b8c0100de05f45ee842706b2325425884bf019e0ca464e842f09b21c4c1e040af841e02ba065c077189605e41078205194602be8cd8561020e0c2c2de4039807205e46ee8117164102360ba8059011900e664c8ba7019605e400784b908e211fc23e8c9b16423294160806b058e31dc00e8c95061a00e43c0870d194e1bc41958354810f075c0ef81a5185901de0bc800f00ee2c840438c0102f60392043c0771642021c0578c9f19423264094cb2301f711c464d40af815e32940438077164205e400782c1102e37741638c7717ba2e9c64a806d018e07848868ea91942325c3828b230a863ad464d8ca3025e329c02b81ff073902be0438077164202bc65040e58ff62f72057cb23193611cc64c408780ee2c840bc800f015e021c65040e3801e021e8738e7319462f740078c99007e30b40ec8e871bba31dc5d380c7010e32740718ca5058e32548868ea9192e1c1410d816f02e2407c1dd8c9b025e089402b87ef0656329a071cc9901ca36d407140e58aca038e2398c9a815f01dc5908179001e1fea03bc22102f2)) (q (ReplayFast.packedGroup 6 0x3d409e816b01420074291896d0cb503d60b680e501ea0e6407d801b0092397c84a40fb82d6023207ac16b003a1b642918f670ac21d942d08e7f01ea050c17783ad1dd903d636c801d0a46168473f880318120284072801b009217b418f832100a60b1472e40a18796148c14080a10a9603760248c1a814300747fd85df12de05ac7ab80e501de0a042f08093895a0c6a021c01b01b900763608c030a4615fc81c801d00860dec1bc8093027a232c07a80a101f602c414d806b07960b4a07dc043012640e409e837906f6232c07a80a106ee03943ad89a501f5040e19f834a81f7010c0499039027a0de41bd88cb01ea028400e806b07960b4c1d8842881430ddc15b82a3062e0d6c1b181f1024a028437583b881eb00741b09133059e0e9c16a4093a0720dbc1bd837906ee03940a18dd50206068a00ec5230a962d4400e80e506ee0f2c1b0855e803b0dbc1bc837b003a1b0429190190aca157404c865a803b024c1e5801c8127059c021837b06f20ddc1b786c101ca148c08190391196050c4e98f05093203d200ec37906ee1b0407286d90a46142c32d829f0c82442407d801d0a960de436086d90cb60a7c320816700860dec1b785232032050c0f884fb01ea167427781c101262c0c214401d86f6007419a831881f7142c0b38ddd0c6d010e072837706f2010c07d81038a4602242a5804d212903ee021837706de03ea021cae906de010c291854b084a109c1bc841f06ee1b0407286d90a4607ac784831d23ca2f3c05f83b91d5640d408181050ac22b1a082c5231ed212ac27d85728207148c72840e58db2148c02c80e50d820de41bd90390206041c08488cb094a10dc25081051b8a38f408a857d04260fc208ac3a90c6d0416082810301ca0de41bd810900b240e4465843702ce050c29184a501ea1b040f8831500fe19cc08a86d91d9a261c2be411581ca0414291810902060de41bd88cb086e129407a80592072059c0a181f1062e04541d48428822b039408285230212040c1bc837b119610dc25280f500b240e40b3814303e20c5c6a583a708510416291810301ca0dec02c903906f20424465843702ce050c25280f509421b0408a867305ce0f2c082832100fe0dd407b41058626041208ac66d21b9042608180e506f20dec36086771196274c22f84630aed041e08888cb16a23c6c0dd4103a072013402481030992132c24b8a6c82070164072837701f740e4026813d034503e6339879d0ced03d61bd837704522a7c0ea40e99bba059403540e5a0721b6402c8ffb0bd617a407283610a461d144c1813d01d103967fd833901fa05ac2ee854f05fe065419f80e501de0e5c20c841f19ce305462f8c3d01a6403c39486f106a60c941958ccf0cd634ea077c41d05b503a60dd868b17e6050a072c3cb1ead038e3698aa281b7096412b88371bb5033e41e83e8819b112c5fd40cb85861ac41b940c991660fbc45d40c780b2281a062ca050bfa3f6203bc23100ed02be36683a28153042414a40a580060d5a051c3cf04b9028610b826e81331b5412840938db20eca043c281006d02063ca87a30b3501f60cc8abc80f700b4502403786c203e472f8f7b171210141e582e90852306c0f380db041a01ec1228555086601f41a385fd079615545c48e5f0b0200cc2328037056a06b203ec17901f21a4417f85b702b232146748d0b03960ca429f8b4300ce0ad4196803280f7036c0f3820d048a1a4403d83470a1608642db8d2e80f70224093854d0cb636ac16a4079944a0be203bcc6f18ce11d458b40658006005a031c3770749016e2ef860080af33d465a8c2318de351440d8b5e80a32cbc2a18f1080872d441a1403f96960c7201ecb75215900ee6ee814880730b9420383ea806f0ddc72f8f7b080a072c0e482e9006e0bbc2898408806f0a2c0448c1a806328142fe8ff6805f012407e81e90285005636487ab0c2d003e042831c800f001c5908015001e326423f807a800f3284018803f189600e40178bdd000e003c0d08ddd174e2d942628059007622940eb81df023630b445e820d11b2103a018ceb9002b00fc625802f002a3fa4650818b0141005600a80310a9e328401f815b189500c600a8043005e2f7460080f10072327464d843109ae015c01f8c4b00e600c439187850e0e1ccc247858d0cba00f46518591185a01440eb81e7174e00dc03c80c900fa1b9c64a82ff048e0b648358c9280a300fc625820d039e00646d58ca0807b326c01c8c9d0862135c600804300a2117401887230f0a123c32e803d0c0a1a4201ecc9b0072327421884d71802010c028845d00621c8c3c2848f0bb2197439987290e9600540178bdd01e2015c0398ca703623f94342860f0cfa32941608c77007a1b9c123824d00b630b410085930fc61d8403183fd095a0e845184063992e0f6c200405b80ae00e464e8073005e2f740788431007a1b9c123803f1896084c26b8785091e1974399858d001e014c64b820708020f6483981d100320452029c3e31f3d00c6600802f17ba00fc6258007006101460178bdd007e312c00387791b8200c67d6811e802b01440178bdd164200c40218c0101e200e464e8c9b0862135c02b803f189601cc00383c70152329c03b8ca30412018c00a87230e56091c3c2877d091e117432e8fe50d0a38c406780c5192a2e9c189906a80a3) (ReplayFast.packedGroup 6 0x1c402f834680e301bc0398c371e26303a035c06f00e230bc7898c0480bf032400084bf0106022402e80bb0dfe00444b8888b05ce125c0b4811080bb2204039807117be2f8c18983150dfe0d1c25f8130809b053c0be804d031a3774583404d9bba2baa000c06f00da00045cd8f13172a05f40bd8ae1173e038487390ba80131fac03d87c91e5e02343dd80a1072e1fc437a80950012027404f806d02f20134789805d172a055c39486f106c20d4c5d7405d86c201344408c7900e601c437781d1039a14cc02e806b011e1a8466f8cbf0dee017a035c07300e23d8c06f8cc700d6168417384e701ed01760e6802503a214cc8a0888118f201cc038805d198e349469383150c3244241a3866b07a501760e681d10a664504789888118f201c437b805f199e334430c81971cd6017202fc881062a1bfc02f408f910201cc03886a51992348c33d83150dee017e1a388e700d50136037807300da01c461b8c2f17361bfc05e402f8fd601ec017804d01b900be3dd80a10f923cbc2f780b10166017c1e5808f005e02fe001881e811f051c03bc01d002500be01786ff110201bc036808f004e03f40808b9b187e2cb4189831510ee1bbc1a3807717860b9c1c8408f80de01b4465814b011e2e6c05ecc3f06263d8c61886a11871023e7e18bad21760bec39f84290622023a017c06f00da01c47bd8bab185e401401783610ddd017e037806d00e2009402f814b079a007405d8f7b175630bc01f8f63052242ec62740bb85d60ba403540b3814217bc4408c7900e202cc2f3805f04ca0f3432d8cce816710fc35c86c100de01c446580fd1cbe0f2c617866f03d902c605080b301620f2c037807300da01c461b8bb7198e03f401785571f860622059c06f00e601b4038805f079a30dc5db8cc706260ba4377814c816302842f7888118f201cc05883cb0cb63492058c6d701620f3488040b18dae01bc0398c3701fe159c12484908143220463c806f00e601b415883c506de3f6c861827704d23dcc2f988770ba61b5c36280a1186e2edc0f4856681431b5c07f8809119502362f7888100de01b4038882b00ca20a41f7882705620f147ed90c3051e2eac617900503d2382a03dc0590fd621cc046807b10e60fbc050802d108d0286001887a811b1f2444080710fce1994315887680ef19f443d406b826e211a02bc2ed02a5014635f85290a4a149c02884a70332232a029c059002e0fe417f805300423e42029c059073d00fe07389fa800b40e477a80530256148c0028f4500ae00fc031c04f1e09015e4bb82ed0ff22df201fc0530256148c0028f450092015c10c850b00a637cc00285231e8a04ac00e806300d61a4401f85b71af22dac19f406b8daa0c0c231817e80c7237401c812480af014c1ec813f1be6075c17f85fd0dc61fc43f986f50f6a015c45989fb140a281c1fd850515ba1a9433f85d10656088c115883b107e1c4202bc063000a014c03583e907fa015a035c005003a2374029803900c6049401485fd1be61b8c3f5875d021e148c7a283690d7a1b041c4837d04d213ec30084630cb60a846e1406380a604ac29180051e8a012202bc5fd003a1b8c3f5875d00a6001401c88dd021e049402b85fd0dc61fcc3da87e90ebe1fc437a87eb0eba005c4398a73158a2b245158aa5155e018c810850109fa2b740aa8ced1afe16c480340578256043c2918f45113611842fd8269007e0e241b48b6880a7148c7a2813f0256014c181836100d5014e00288dd00ae142c6f985231e8a014c09f812b003a00fc0cd85630ae2232c345825f1b8501ae00e85230daa44fc1c082591881015e04582552069014e6e2806b01b207c201fc8b50cb500360758254800b0d8481c800503ca07a400e803f0851001681c81e906c20c746f9801d207207a46288361000a04fc0f2812b1fe20b5c5a58c1b00a61dec15282bd057e1c0c04681c7037e0f94172805701ee03b42858f1b087e003473f4057a07204ac0f48c1b0ef6117c05982bf057a09540cd400d8e060cfc291854f01ee170c06180ed09f2151c2b184fb0912015c139807716de07f405085090fd61fc43e486f5001a2cac657400d89ba0ccc006860d0c22199c3528ad481431a442db83f304fa32f440d8b70811b00741c082fd016202ec05f851103aa0a140cd4005a07204fc0f281e9025604f44bb80050846014c18e83210fee1dec08382e7054a0af415f850b01da1c0c06081d5017a165421b819a800b40e4095813d12ee07a46f9801d1fe2148c046831d0cee0c7c59b835d0dee00142ba904304b60262046d03903ca00745a58bf080c729cc6298aae80a739c41904051805217ac17580f88093232c678910e8087036c465401d96a2010c050801d01ca1b642918049071e3be42a583cb0cb6040a024c04304fe0a7c00e86d9009205ac0288340809300745b4404396a2148c2a5801d1ff6010c36c8049214e014620c83c2809300740218ffb01ca00dc5e780ef0635010e07d816b01ca1b6429180490086151c3b28d190119010e021808e809300747fd80fb01ea05ac05080e500a23bb402f81430976012418f80e50db2148c2a3856108b6200c0298e5c80a300747fd816b0142039436c8523075e3984031902307ce3d9c02882630aca38dc37f863a81f703d40b580a1003a148c2a3813d0aca25b41e5810281eb))) (q (q (ReplayFast.packedGroup 6 0x1942a04015802a014c4d8401580a6005c05e8015016626a45c48282802b014c00b808f0fd61eec63c8f73002a26b205ec0b300ca014c14140b380b2014c4b240af838e3d243a980970072237405a828c814f0db40534097838e0bb41f588010a7a20f203dc08b00ba039c0e3803911ba3c1407b841f092a26ba039c53700e600745578acb153a29cc2fe808f0d96140c3f890650dea05443528e5f2232149409a81cb068e3ffc124407380de2a3c00e8e5f036601cc02e91191ece16241e6818701b604d434889aa80e72abc56589ef153901be0438ac880c301bc0308aca80df32ac4a8805905c1018603080591411018654c8061021e046c6a0895080c32a6403087c10f363f5c7b8805d1546277c1fb89510116039c05e406195322f6c56c404b95e62ff43cf84e1065601ca00ac5d9011e1fc437a83970fce19f4481864b0496005406b82dd0ea1000603580cd0002012c0d087fe80970004066806b0096064c3ff404b819a002403580010dc61fc43bf806109f20a9c00382b902f2012c6998c1518be05dc673907b0b0207ec06a832717d6153c2ae80f100f6134c69b404b80960002030c061090e1ffc0c9819d044e043c15c8179035616042a7806f058234b2037c2a7000e1f841608d37182a317c67384dd03fe03c4069832700f5012e16080cc800300044728b3d1f72139403581790a16144425880df17760fd41e8400180d605e400480cd04d2031c02580ed0fd61fc43f487f30eba1bd43af87b5012e077454683f507ee00041b58ced00de043c0a7818f015e0ff4214834d17ea264c6e48930800328744b38911000232ac50c40978012012c07687f30f6a1fac3ae806b019a09a454685810aca025c1fb806e812f0dac50f406f8712043c0d38221047e174428289308097033413480c70dc61fac059804b0bf6230c03685df0bb63bda025c0c7019a17e400486e30fe61ed42c083f700d60164087811d00de012c2e880dd0a0a08fc1fa82810769012e0878179044226840d38b970aca330c31b80e5059a07fc1fa822d03f2012c7b185cc80df043c06380cd0bf200241f7858100d605e452780f5034e03742b28cc3012e18dc39d850b0e5e1c1c25881b5090a01bc0fc83e507c2012c7b18b0881eb01ac11f894281bb069c2b2818480d70024066826900b2031c035865701ba281a035c009019a09a4063803b05023ff403586cd12a501ae0358d0c81bb1e841408c9100d60fd444e403b80b200244f380dd00b200244de86cd019a031c13a8287140e1b8c3f987b50fe21bd4459858b13f61be42c285050b56243c2e886a50056088433d805d1b3200ec7a78e051ec606045b140dd818e01645038a0501ba19f41878a0281bb281c37187f10dea1a9428289fa817f0464059c21d0d69026614080cc8013033406382810826031c04c8009019a0a0422140998012031c05f850b0bba033402c8ee320760afc09e812b058218dc5ae80f50aca15642ae91510ac609641c080b30d1602646d0824e817f031c17180ee8013031c31480dd0cb2118400480bf0936165207ac88708ed037607a80c6819b0374063810d019a03d665580ef80b20252076c50f0dbd033606680dd8156031a066c0c700b203342168a06819b306451683950dba1fc437a80950b8e0b5c1c587e7019a31544a440cd8d4a14144a040c7818e005c02c89a6818f033400b8c4d018d03360638361019a244c134808b002e28ac5578d850fd61fcc3ae87b519da2b240878505035207d2066c0c703ae005c5158aaf10e229cc36684ff0dc241943f58795019a05e45648657069d033653988e1019a2a3c00285891ece0542039caf3227603740ff807281d7204c45f834f11ad031e00b80e08187031c180409186c20164061809b011608fc04890c4801b022c81a800d0fed039e11c8cb081cb345459f84751a39038602c89fe81bb035c11585d081b7193432b8ad081b30b9c831831c8193043c53740c780fe021413d837717de3d443fc81c312ed030e896802e81830f2c2e040bf8c020a1c13a89c71851015e02b85e30ff102f60e3803911ba03da05dc2870c0102ce10f8cf11029027e15f809e816311bc77140a180b2257204fc2bb0851027636183691fc6152a04ac4550ee1023e63c86e2811b01dc3724001800222e203dc0011c6101de00086e680e7000470740718b1200742c5406f986a30cc23a8b0680db345c4828d1e80d7046435a405d80ba2ab202fc281024d017602e8aab00b227cc1f78a4d00d6005c02f406b9ef62e24001806a80bb016402e89f280d70b5c55387e71551017e1fa8aa505c6267202ec3f7127d00be02c8076803f0bb43464009892e007a000c87f11020004645800911021b3442183ef11021b2443b8b89109900063f587c9000200bc440886f10f20194424804d87de031a017c0590fd61e2c41c882d00e601b41fb88211956213c43384ff09790006000802f0fd6220400b878b00e601b44398059107e21b4795885319560fdc412402f90660fd4004c059107d0006440807b00a61fac3e4807b1e5e1e8c0378073011a000400480032232217c7338855000a2174431400980120fbc42640098fd61eec03d80a1107d00063f587bb00f61f24797808d014202fc1e587eb00f61f24797808d005e1eec050888100de0024064800100ba01340358313062a) (ReplayFast.packedGroup 6 0x960038a53003b0fbc0084019800e005c02c81471152005c060806a802f000400b82e30502026408683cf038a000400b803505020434234809918062b9c301805b0d72160401240178022001c1fb894700220fbc000800706c20f5c11f8429018e10145294001803200441cb801700d60d7c1eb80008033007400c4025879e239403382b5046d007600b801b805a03ba00cc9530021005e06380170022001c010897a802f004400388f0802b2f3c5bd4011802201642088011000e038414080990027016401b83d4802301644f3801105c6281c04a805905c617743b8802d137a1b3437087eb0fe61e543da801300ba3f5c087835f01622b9c77180ab00760afc085823f0306069c04f81ef0152330a009c05913f601a400987fd13b5004e2ee80bb15ce00aa008c00701c1002e003805d15922b1404787eb07de1e8c5298e5f00e606cc54780b7010229ca003c0070032005c63c808f0fd61eec005834704d2120a005c015000e00440098051002e149435d85ef015a002c01440138022001c00a85ef00b2006c1a38005002e15bc009401b802e00641348c790a76023a00cc011000e00542f780190ca2005c04787eb0f761d740138b550066006c012802904d2216c06286d7013a0072014c361005e024c86240258036009c00b8011002a149c29285290ef600dc03e401b802e004401380150bde00c435d8525001700a4012801b005e0f2c138800b047e37d401b86ea80630054013801700620042019c011004e00540038051002e00c62f7856f005d009e00b808f0fd61eec00c8651000e0d1c1348fd9004e0fbc1fb891700ca24a2013c059000e0d1c1348017011e1fac3dd88ff018a0194249401d85921b1200cc00700320074068834718f2023c13487eb0f763f640328a7c803b00640088007002a001453180172232397c533905900b90066003804d1471004600b8011011e1fac3ca87bb18f2007400c80cb08a60b0c23c810f0d560e1c8618030803300640038015004e00dc51d4027800e31e404787eb0f7600741348fd91501007600880070032019463c89c51472023c7f787ea8033004402c808f0fd60fbc7f78a06802300440038a608023006400e801122320172008c019003a009c1bb83d9011e1fac3e487a30f7631e400a82ff0022215c54985d71fea122c3fa8041088e0b5c2c783ed0a42417a008c019003a0044013c377002a023c3f587a30f7631e47a880c3012e06cc053826900ba122457f85f2803b0164520401980b2240463c8007011e1fac3dd834704d23f6402c806518860312008c08f0fd631e4003911b089e1eec7ec8a5d2235001e00880070172014c1c18017002a17bc72f8f7b05ca0064048808b016629ba00cc40506ee14d41e68b890065004600a8007002e00640038053002e023c3f58c79002a00444898feb04d20b9406482f88023005400380170172014c04787eb18f2004413482f9021e31ec7ad854b1a9a14a40448042802300540038017003a0ddc029838318f217bc190831b0112020c1748abd0022151c39680270e8a01c2013c1bb1f1a067c234865b00d9006600c83131ef5006626489e50995001e05c8053002e023c3f58c79002a001c00c80cd07de291c0028a25147e113c88d401980a60fdc00b808f0fd61f242eb801518f21eec7ec826905563a2400380191232007448d401987de014a003c053002e023c3f587c90f7631e400a8019000e175c7ec82690556145a003c0190172014c00b808f0fd631e400a800705f20fbc0134007802e023c3f587951752001c05c8053021e0fbc7ad8a3e804f289448f401987ee014a003c05307de014c00b808f0fd631e400c810f05f209a405c8015000e0f2c05e401980a600fc00c8015002e31e404787eb0172009c1c1854b1212175c0298017002a00741c1874f0a2a014c00b808f0fd21b2c1c286b6807f005400b8c79011e1fac02980b90032009c1c187bb1fb22422013c08b004e31ec6a64027821e01e2003c053002e023c3f58c79002a001c087804505f20fbc1348019004e04cc0744027802e005404787eb00a6001c08783ef003231e417c826907061c6c02280e9079e06742328547056a192200cc017011e1fac3ca805d045e02e402987c90f7631e400a8a3f10ca2702003c019002e023c3f5879500ba08bc02980b9000e009c00a87c5138100660038019004a0042003c017011e1fac3ca805d045e02e402987bb18f200540038269008e09c47ec83ef002228fa003c01500a60e0c05c805d002e034c044808b010637740e983cf06c20c6c5e780771b8611042de8f9f0e1e0fbc01f8247000e2fa42d68a48800f0f3c00383970bde01540c9826b0cb501566898c3b01e6015203bcbcf079e028c149405580aa05e4222845100ee023439183271c4e338c0c98c0681a7005405c8d4d0052425205cc0d3002a09fc00b80b918f2023c3f5805304d20be408787bb00ca17cc2e980d50116036453740d5802e31e404787eb00a6446c22782f9021e00444e040d3802a0d844898065019b147c02940bd86c200dc09640b3838e08f2048c0530706044c00b808f0fd631e402982f904d20fbc00a83f7006e2492029c059002e023c3f587bb002a17bc1b080530116244c13480c500ca1ee4048405380b2005400b808f0fd61eec02980c504d200dc2a0405380b2)) (q (ReplayFast.packedGroup 5 0xf43fc807f16060c7200bc04b0366003400e8021002e001c00080090046001401d801880470074009802d0045003600b808b001a008402c807b00c606cc02781f5004e001428289b50031009e004808b006e02ca007c0070066012c007801d0116003478281f300b2009c348823f083e109c01583e91f42244a007c033009600bc00380010962008402a800f0012009c01481610912017c016403380660024007c0070002003400e802f002e008402a833f001e1f643dd8b1f04d2131a007c2ed007e1a943cf867b069a003c53c4033805e001c000865d009a007401080270d2201640de80110f3200ac0098037136e00ca015c02f000a11a40158040809b001c24580298cba000401785d500420154013833f18c1001e014804b000e013427680530d86011c02283e904f2012420e808506410136025803911ba03dc067883d01ce1b041f583150c0100d6026805101ed00a601a88c70c0a009c00485d91956171c62882d700ea00a433187cf003a1e4481640558042140c00b400780960154003805b0d7e10f413c860080ab012c02a405f8006014a005c3f7001500961fa802480bb005c2d6801880471464011405b8b46017202ac5a500b9014e2d3805c80a316e402e404d8b760172025c1c700b9011e298805c808b14cc02e40438a560172020c65b067e35a201fc37f0245006e1f7801a80770024226815d00ba14948254035806a00ba000c001159500de00080608067000447440318002038a017c00115a100b6000826c80570004662402980020862013c0010b6d009600089b28043000456c401d80022a1a00dc00114b100660008aa2802f000455c4015800228ca009c001153100460008a08801700044a8400980022b5a003c9dd00b9000e292805c80030004005800700060b8c0084003800e002c00080090796021c00184051ef6397c1bb80a51ea61cf409383b9062231b40a08f5a800f0004004801300160004003800300de01cc5624013800e016446d800b0002004601080088017001c008800b01410046008800b00350046004800080170004004800b000e00441f780e08023002c0038a5280170f2c000805f0502171c016801480030004005828101320b8c009400b802e00040088059000e0d8400c800b122609a404d85fd0dc61fac00e80bf151d007600b800711c1002e00c81d7000e005c0128c79011e002c07588de8017009400e801900020bfc0088027075644640054027811e1fcc3da87f10dea31e40038a4f146e21140258a50804b00940038017229e1fac00c8029004e2382014c007151d009e3ca8001002e004402c81191f563f5c28a80af00b9) (ReplayFast.packedGroup 3 0x300160014000801a800b0e0c3b880010049000e02c80108003001400b800d003a003c00380010072237400f8009002a006401086c30006011c02283e9002601241b883b7077a390c321841708360b52010c03911ba005400f805300b6386c63489d5016a13b42f281f1107a13cc1f586bd22720c4c32082b308510056021803500b5001600b800d003a01540038001004200242eb848b1cbe005402c801106d6008c0028013005a1464701878d0f6e1e5c860886a8047017400c803105a1008600b800f05da015c1f54017801e06fc00b82ed0bc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27846 : (runProg 6 (evenMask 217) (s27846,get4 s27846 0) p27846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h63 h64 h69 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s27846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3899,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z5409 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z7217 u28 28),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨⟨Z288,(R (R (R Z4731 u63 63) u124 124) u127 127),Z288,Z288⟩,⟨(R u84 Z903 84),(R (R Z5749 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1834 36),(R Z7528 u28 28),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2829⟩,⟨⟨(R u65 Z422 65),Z4942,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,(R Z6760 u44 44),Z1077,Z1077⟩,⟨(R u36 Z2042 36),Z7732,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3355⟩,⟨⟨Z557,(R Z5232 u120 120),Z557,Z557⟩,⟨Z1282,(R Z6891 u28 28),Z1282,Z1282⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3658⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4111 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R Z5474 u112 112),Z758,Z758⟩,⟨(R u96 Z1649 96),(R Z7274 u44 44),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2645⟩,⟨⟨(R u7 Z310 7),(R (R Z4783 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z969,(R (R (R Z5815 u63 63) u120 120) u127 127),Z969,Z969⟩,⟨Z1909,(R (R Z7593 u28 28) u44 44),Z1909,Z1909⟩,Z2888⟩,⟨⟨Z462,(R Z4976 u120 120),Z462,Z462⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6808 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),(R Z7753 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3422⟩,⟨⟨Z590,(R (R (R Z5297 u63 63) u112 112) u127 127),Z590,Z590⟩,⟨(R Z1363 u28 28),Z6939,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2342 u110 110) u125 125),Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4365 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z798 96),(R (R Z5550 u63 63) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1706 u98 98),(R Z7370 u98 98),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2665⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4856 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1012 84),(R Z5857 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z7636,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨Z486,(R Z5037 u112 112),Z486,Z486⟩,⟨(R u71 Z1167 71),(R Z6846 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7776,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3489⟩,⟨⟨Z629,Z5330,Z629,Z629⟩,⟨Z1392,(R Z7000 u28 28),Z1392,Z1392⟩,(R (R Z2450 u112 112) u127 127),Z3782⟩⟩,⟨⟨⟨Z141,(R Z4654 u112 112),Z141,Z141⟩,⟨(R u65 Z853 65),(R (R Z5716 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,Z7454,Z1803,Z1803⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z365 71),(R (R Z4893 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,(R Z6721 u28 28),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z7692 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z523,(R Z5205 u120 120),Z523,Z523⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6869,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2222,Z7825,Z2222,Z2222⟩,Z3574⟩,⟨⟨Z663,Z5378,Z663,Z663⟩,⟨Z1485,(R Z7118 u28 28),Z1485,Z1485⟩,(R u121 Z2542 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3947 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1582 96),Z7241,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2620⟩,⟨⟨Z292,Z4745,Z292,Z292⟩,⟨Z908,(R (R Z5760 u63 63) u127 127),Z908,Z908⟩,⟨Z1871,(R (R Z7542 u44 44) u98 98),Z1871,Z1871⟩,(R Z2849 u63 63)⟩,⟨⟨(R u65 Z430 65),Z4948,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1082,Z6772,Z1082,Z1082⟩,⟨Z2054,(R Z7739 u28 28),Z2054,Z2054⟩,Z3375⟩,⟨⟨Z576,(R Z5266 u124 124),Z576,Z576⟩,⟨(R (R Z1312 u28 28) u58 58),Z6895,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z773,(R (R (R Z5493 u63 63) u112 112) u127 127),Z773,Z773⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7287 u44 44),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2651⟩,⟨⟨(R u7 Z316 7),Z4793,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1000 84),(R (R Z5834 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1920 u69 69),(R Z7605 u98 98),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z472,Z5008,Z472,Z472⟩,⟨(R u7 Z1137 7),(R Z6814 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z7759 u28 28) u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨Z594,(R (R Z5306 u63 63) u127 127),Z594,Z594⟩,⟨Z1370,Z6965,Z1370,Z1370⟩,(R Z2347 u125 125),Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4411 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R (R Z5558 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z7407 u44 44),Z1720,Z1720⟩,(R u36 Z2669 36)⟩,⟨⟨(R u7 Z337 7),Z4864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7647 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z490,(R (R Z5050 u63 63) u127 127),Z490,Z490⟩,⟨(R u71 Z1174 71),(R Z6852 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7799 u44 44) u98 98),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3503⟩,⟨⟨Z641,Z5335,Z641,Z641⟩,⟨Z1423,(R Z7018 u44 44),Z1423,Z1423⟩,Z2463,Z3803⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4666 u112 112) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z864,(R (R Z5736 u112 112) u124 124),Z864,Z864⟩,⟨(R Z1814 u100 100),Z7468,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2757⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1054,(R Z6727 u44 44),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z7696 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3320⟩,⟨⟨Z531,Z5213,Z531,Z531⟩,⟨Z1235,Z6877,Z1235,Z1235⟩,⟨Z2226,Z7832,Z2226,Z2226⟩,Z3608⟩,⟨⟨Z683,Z5385,Z683,Z683⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7134 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4022 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z5425,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R Z7252 u28 28),Z1591,Z1591⟩,Z2632⟩,⟨⟨(R Z296 u69 69),(R (R Z4750 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z938 u20 20),(R Z5784 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z7561 u44 44),Z1897,Z1897⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z444,Z4956,Z444,Z444⟩,⟨Z1103,Z6786,Z1103,Z1103⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z7743 u28 28) u98 98),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3382⟩,⟨⟨Z580,Z5273,Z580,Z580⟩,⟨(R (R Z1337 u94 94) u122 122),Z6899,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2310,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4250 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z781 u32 32),(R (R (R Z5507 u63 63) u120 120) u127 127),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u1 Z1672 1),(R Z7343 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2657⟩,⟨⟨(R u71 Z321 71),(R Z4797 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1004 84),(R (R Z5848 u112 112) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1924,Z7613,Z1924,Z1924⟩,(R u57 Z2945 57)⟩,⟨⟨Z478,(R Z5018 u120 120),Z478,Z478⟩,⟨(R u7 Z1145 7),Z6832,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨Z598,(R (R (R Z5311 u63 63) u120 120) u127 127),Z598,Z598⟩,⟨Z1378,(R Z6988 u44 44),Z1378,Z1378⟩,Z2405,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4549 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R Z5574 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1728 36),Z7427,(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2677⟩,⟨⟨(R u7 Z341 7),(R (R Z4875 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1020 84),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1984 7),(R Z7651 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z496,(R (R (R Z5056 u63 63) u124 124) u127 127),Z496,Z496⟩,⟨Z1198,(R Z6858 u98 98),Z1198,Z1198⟩,⟨Z2202,(R (R Z7808 u44 44) u98 98),Z2202,Z2202⟩,Z3519⟩,⟨⟨(R Z649 u69 69),(R (R Z5339 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z7029,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4689 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),(R Z5741 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1819 36),(R Z7479 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4931,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1064,Z6743,Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z7713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z541,(R Z5219 u120 120),Z541,Z541⟩,⟨(R u121 Z1268 121),Z6883,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z7843 u44 44),Z2235,Z2235⟩,Z3612⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5394 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7147 u98 98),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2581 u54 54) u58 58),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4038 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z5454,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z7265 u98 98),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2640⟩,⟨⟨(R u7 Z305 7),Z4778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R (R Z7589 u28 28) u98 98),Z1902,Z1902⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z456,Z4969,Z456,Z456⟩,⟨(R Z1123 u94 94),Z6794,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z7749 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨Z584,Z5281,Z584,Z584⟩,⟨Z1355,(R Z6913 u44 44),Z1355,Z1355⟩,(R (R Z2319 u46 46) u61 61),Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4303 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z787 96),(R Z5539 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1700 65),(R Z7357 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2661⟩,⟨⟨(R u71 Z329 71),Z4822,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,Z7625,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨Z482,Z5025,Z482,Z482⟩,⟨(R u71 Z1158 71),(R Z6841 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z7767 u28 28),Z2145,Z2145⟩,Z3469⟩,⟨⟨Z623,Z5322,Z623,Z623⟩,⟨Z1388,(R Z6996 u28 28),Z1388,Z1388⟩,Z2438,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4587 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1771 36),(R Z7446 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u71 Z361 71),(R Z4884 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1030,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z7678 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z515,Z5200,Z515,Z515⟩,⟨(R (R Z1207 u20 20) u32 32),Z6864,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2217,(R Z7815 u98 98),Z2217,Z2217⟩,Z3547⟩,⟨⟨Z653,(R Z5370 u120 120),Z653,Z653⟩,⟨Z1447,(R Z7072 u28 28),Z1447,Z1447⟩,(R u57 Z2518 57),Z3827⟩⟩,⟨⟨⟨Z269,(R Z4711 u120 120),Z269,Z269⟩,⟨Z897,(R Z5745 u124 124),Z897,Z897⟩,⟨(R u36 Z1825 36),(R Z7508 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z402 1),(R Z4935 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1073 u69 69),Z6755,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2030,Z7725,Z2030,Z2030⟩,Z3339⟩,⟨⟨Z546,(R Z5228 u112 112),Z546,Z546⟩,⟨(R u121 Z1276 121),Z6887,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z7848,Z2239,Z2239⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R (R Z5401 u112 112) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7167 u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2590,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R (R Z5411 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),Z7220,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨⟨Z289,Z4734,Z289,Z289⟩,⟨(R u84 Z904 84),(R (R Z5750 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1837 36),(R Z7529 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2832⟩,⟨⟨(R u65 Z424 65),Z4943,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1078 30),Z6761,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2044,(R Z7736 u28 28),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5233 u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1288,Z6892,Z1288,Z1288⟩,(R (R Z2290 u100 100) u112 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4117 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z765,Z5476,Z765,Z765⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7276,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2646⟩,⟨⟨(R u7 Z312 7),Z4785,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z997 84),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,(R Z7594 u28 28),Z1911,Z1911⟩,Z2897⟩,⟨⟨Z467,(R Z4977 u124 124),Z467,Z467⟩,⟨Z1129,(R Z6810 u98 98),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R Z7754 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424⟩,⟨⟨Z591,Z5299,Z591,Z591⟩,⟨(R Z1364 u28 28),(R Z6942 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2344 u110 110) u125 125),Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4367 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z801 96),Z5551,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u36 Z1714 36),Z7378,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2666⟩,⟨⟨Z334,(R Z4857 u124 124),Z334,Z334⟩,⟨(R u84 Z1013 84),(R Z5858 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1972 u98 98) u110 110),Z7638,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨Z487,(R (R (R Z5041 u63 63) u112 112) u127 127),Z487,Z487⟩,⟨(R u71 Z1169 71),(R Z6847 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7777,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z631,Z5331,Z631,Z631⟩,⟨Z1393,(R Z7011 u98 98),Z1393,Z1393⟩,(R (R Z2451 u112 112) u127 127),Z3784⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4659 u112 112),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u65 Z854 65),(R Z5722 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z7461 u98 98),Z1805,Z1805⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z366 71),(R Z4895 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,(R Z6723 u98 98),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R (R Z7693 u28 28) u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z525,(R Z5206 u124 124),Z525,Z525⟩,⟨(R u84 Z1220 84),(R Z6874 u44 44),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2223,(R Z7827 u44 44),Z2223,Z2223⟩,Z3579⟩,⟨⟨(R u30 Z664 30),(R Z5379 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1487,(R Z7131 u28 28),Z1487,Z1487⟩,(R u121 Z2544 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3955,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z5420,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1584 96),(R Z7244 u44 44),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2623⟩,⟨⟨Z293,Z4747,Z293,Z293⟩,⟨Z909,(R (R Z5767 u63 63) u127 127),Z909,Z909⟩,⟨Z1879,Z7547,Z1879,Z1879⟩,(R Z2851 u63 63)⟩,⟨⟨(R u65 Z431 65),(R Z4949 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1087 30),Z6774,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7740 u28 28),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3376⟩,⟨⟨Z577,(R (R Z5267 u63 63) u127 127),Z577,Z577⟩,⟨Z1317,Z6896,Z1317,Z1317⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3672⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4239,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z776,(R (R Z5498 u63 63) u127 127),Z776,Z776⟩,⟨Z1659,Z7300,Z1659,Z1659⟩,Z2652⟩,⟨⟨(R u7 Z317 7),Z4794,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u69 69),(R Z7607 u98 98),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2939 57)⟩,⟨⟨Z473,(R (R Z5011 u63 63) u127 127),Z473,Z473⟩,⟨(R u7 Z1139 7),Z6816,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z7760 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430⟩,⟨⟨Z595,(R Z5308 u124 124),Z595,Z595⟩,⟨Z1372,(R Z6972 u28 28),Z1372,Z1372⟩,Z2401,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4417 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z5562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1723 36),(R Z7413 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2671⟩,⟨⟨(R u7 Z338 7),(R Z4865 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z7648 u28 28) u44 44),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨Z491,(R Z5052 u124 124),Z491,Z491⟩,⟨(R u71 Z1175 71),Z6853,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7800 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z644,Z5336,Z644,Z644⟩,⟨(R u96 (R u84 Z1425 84) 96),Z7020,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3805⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z871,(R (R (R Z5737 u63 63) u112 112) u127 127),Z871,Z871⟩,⟨(R Z1815 u100 100),Z7469,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2758⟩,⟨⟨(R u71 Z370 71),Z4921,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1056,(R Z6738 u28 28),Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z7698,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3321⟩,⟨⟨Z535,Z5214,Z535,Z535⟩,⟨(R u57 Z1239 57),(R Z6878 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,(R Z7833 u44 44),Z2232,Z2232⟩,Z3609⟩,⟨⟨Z689,(R Z5387 u120 120),Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7135 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2551 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4025,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z5426,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),(R (R Z7253 u28 28) u44 44),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2633⟩,⟨⟨(R Z297 u69 69),Z4768,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z940 u20 20),(R (R Z5785 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R Z7568 u28 28),Z1898,Z1898⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨Z452,Z4957,Z452,Z452⟩,⟨Z1105,Z6788,Z1105,Z1105⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z7744 u28 28) u44 44) u98 98),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3384⟩,⟨⟨Z581,(R Z5274 u120 120),Z581,Z581⟩,⟨(R (R Z1339 u94 94) u122 122),Z6900,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2313,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4251 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z783 u32 32),(R (R (R Z5508 u63 63) u124 124) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1674 1),(R (R Z7354 u28 28) u98 98),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2658⟩,⟨⟨(R u71 Z322 71),(R (R Z4798 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1005 84),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1925,(R Z7614 u44 44),Z1925,Z1925⟩,(R u57 Z2946 57)⟩,⟨⟨Z479,(R Z5019 u124 124),Z479,Z479⟩,⟨(R u7 Z1146 7),Z6834,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R (R Z7764 u28 28) u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨Z599,(R (R (R Z5312 u63 63) u124 124) u127 127),Z599,Z599⟩,⟨Z1379,(R (R Z6993 u28 28) u98 98),Z1379,Z1379⟩,Z2412,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R (R Z5576 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z7437,Z1729,Z1729⟩,(R u36 Z2678 36)⟩,⟨⟨(R u7 Z342 7),Z4878,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1021 84),(R (R Z5869 u120 120) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1986 7),Z7667,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z499,Z5194,Z499,Z499⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z6859 u44 44) u98 98),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,(R Z7810 u98 98),Z2207,Z2207⟩,Z3521⟩,⟨⟨(R Z650 u69 69),Z5364,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1432 96),(R Z7031 u44 44),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2507,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5742 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1821 36),(R Z7483 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u1 Z392 1),Z4932,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1067,(R Z6744 u44 44),Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z7714 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨Z543,(R (R Z5221 u63 63) u127 127),Z543,Z543⟩,⟨(R u121 Z1270 121),Z6884,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,(R Z7844 u44 44),Z2236,Z2236⟩,Z3613⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5396 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z7153,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2582 u54 54) u58 58),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R (R Z5463 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1640 96),(R Z7267 u98 98),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2642⟩,⟨⟨(R u7 Z306 7),Z4780,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z948 84),(R (R Z5795 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,(R Z7590 u28 28),Z1903,Z1903⟩,(R Z2877 u127 127)⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨(R (R Z1124 u94 94) u118 118),Z6799,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3390⟩,⟨⟨Z585,(R (R Z5284 u63 63) u127 127),Z585,Z585⟩,⟨Z1358,(R Z6922 u28 28),Z1358,Z1358⟩,(R (R Z2320 u46 46) u61 61),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4309 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z790 96),(R (R Z5541 u63 63) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1701 65),(R (R Z7358 u28 28) u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2662⟩,⟨⟨(R u71 Z330 71),(R (R Z4825 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1009 84),(R Z5854 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7628 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨Z483,(R (R Z5028 u63 63) u127 127),Z483,Z483⟩,⟨(R u71 Z1161 71),(R Z6843 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7768 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3470⟩,⟨⟨Z625,(R Z5324 u120 120),Z625,Z625⟩,⟨Z1389,(R (R Z6997 u28 28) u44 44),Z1389,Z1389⟩,Z2440,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),Z5712,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1773 36),(R (R Z7449 u28 28) u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨(R u71 Z362 71),(R (R Z4887 u112 112) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,Z6713,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z7680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z518,(R Z5201 u112 112),Z518,Z518⟩,⟨(R u84 Z1209 84),(R Z6865 u44 44),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2219,(R Z7817 u98 98),Z2219,Z2219⟩,Z3550⟩,⟨⟨Z654,(R (R Z5372 u63 63) u127 127),Z654,Z654⟩,⟨(R u30 Z1450 30),Z7075,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u121 Z2535 121),Z3828⟩⟩,⟨⟨⟨Z270,(R (R Z4719 u63 63) u127 127),Z270,Z270⟩,⟨Z899,(R (R Z5746 u63 63) u127 127),Z899,Z899⟩,⟨(R u36 Z1828 36),(R Z7518 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2825⟩,⟨⟨(R u65 Z415 65),(R (R Z4936 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1074 u69 69),(R Z6756 u98 98),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2035 36),(R Z7727 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3351⟩,⟨⟨Z547,Z5229,Z547,Z547⟩,⟨(R u121 Z1277 121),Z6888,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R Z7849 u44 44),Z2240,Z2240⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5402 u63 63) u112 112) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z7192 u28 28),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R (R Z5414 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1580 96),(R Z7228 u28 28),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2613⟩,⟨⟨Z290,Z4736,Z290,Z290⟩,⟨(R u84 Z905 84),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z7530 u28 28),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z2838⟩,⟨⟨(R u65 Z427 65),Z4946,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,Z6763,Z1079,Z1079⟩,⟨(R u36 Z2047 36),(R (R Z7737 u28 28) u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3372⟩,⟨⟨Z573,(R (R Z5234 u63 63) u127 127),Z573,Z573⟩,⟨(R u30 Z1293 30),(R Z6893 u98 98),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R Z2291 u112 112) u124 124),Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4119 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z769,(R (R Z5480 u63 63) u127 127),Z769,Z769⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7277,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2647⟩,⟨⟨(R u7 Z314 7),Z4788,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z998 84),(R (R Z5827 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,(R Z7595 u28 28),Z1914,Z1914⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z469,(R (R Z4978 u63 63) u127 127),Z469,Z469⟩,⟨(R u7 Z1132 7),Z6811,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z7757 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨Z592,(R Z5301 u124 124),Z592,Z592⟩,⟨(R Z1366 u28 28),(R Z6955 u44 44),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4397,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z806 u112 112),Z5553,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u36 Z1715 36),(R Z7392 u44 44),(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2667⟩,⟨⟨(R u7 Z335 7),(R (R Z4858 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1014 84),(R (R Z5859 u63 63) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7639 u44 44),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z488,Z5043,Z488,Z488⟩,⟨(R u71 Z1171 71),(R Z6848 u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z7780,Z2166,Z2166⟩,Z3500⟩,⟨⟨Z632,(R Z5333 u112 112),Z632,Z632⟩,⟨(R u96 Z1421 96),(R (R Z7012 u44 44) u98 98),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R (R Z2452 u112 112) u127 127),Z3789⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4662 u112 112) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R (R Z5731 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R Z7463 u98 98),Z1808,Z1808⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z4899 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1051,Z6724,Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z7694 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317⟩,⟨⟨Z526,(R (R Z5207 u63 63) u127 127),Z526,Z526⟩,⟨(R u96 Z1222 96),Z6875,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R Z7828 u44 44),Z2224,Z2224⟩,Z3598⟩,⟨⟨Z679,(R Z5380 u124 124),Z679,Z679⟩,⟨Z1490,(R Z7132 u28 28),Z1490,Z1490⟩,(R u121 Z2547 121),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z5421,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1585 96),(R Z7250 u28 28),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2629⟩,⟨⟨(R Z294 u69 69),(R Z4748 u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z910,(R (R (R Z5773 u63 63) u112 112) u127 127),Z910,Z910⟩,⟨Z1893,(R Z7548 u44 44),Z1893,Z1893⟩,Z2863⟩,⟨⟨Z436,(R Z4950 u124 124),Z436,Z436⟩,⟨Z1088,(R Z6783 u28 28),Z1088,Z1088⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z7741 u28 28) u98 98),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3378⟩,⟨⟨Z578,Z5268,Z578,Z578⟩,⟨Z1322,(R Z6897 u44 44),Z1322,Z1322⟩,Z2295,Z3674⟩⟩,⟨⟨⟨Z35,(R Z4243 u120 120),Z35,Z35⟩,⟨(R Z779 u32 32),(R (R Z5502 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),(R Z7322 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2655⟩,⟨⟨(R u71 Z319 71),Z4795,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u69 69),(R (R Z7608 u44 44) u98 98),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2940 57)⟩,⟨⟨Z476,Z5015,Z476,Z476⟩,⟨(R u7 Z1141 7),Z6822,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z7761 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3434⟩,⟨⟨Z596,(R (R Z5309 u63 63) u127 127),Z596,Z596⟩,⟨Z1373,(R Z6978 u44 44),Z1373,Z1373⟩,Z2402,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4419 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z819 1),(R (R Z5565 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1724 36),Z7416,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u36 Z2672 36)⟩,⟨⟨(R u7 Z339 7),(R Z4866 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1018 84),(R Z5864 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1977,(R Z7649 u28 28),Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨Z492,(R (R Z5053 u63 63) u127 127),Z492,Z492⟩,⟨Z1182,Z6854,Z1182,Z1182⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7801 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R Z646 u69 69),(R Z5337 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1426 96),(R Z7023 u44 44),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z884,Z5738,Z884,Z884⟩,⟨(R Z1816 u100 100),(R Z7470 u44 44),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2761⟩,⟨⟨Z386,Z4923,Z386,Z386⟩,⟨Z1058,(R Z6740 u98 98),Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z7707 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323⟩,⟨⟨Z538,Z5216,Z538,Z538⟩,⟨(R u57 Z1248 57),(R Z6879 u44 44),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z7835,Z2233,Z2233⟩,Z3610⟩,⟨⟨(R Z699 u94 94),(R (R Z5389 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7136 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2556,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z5427,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1637 96),(R Z7255 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2634⟩,⟨⟨(R u7 Z302 7),Z4774,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z942 u20 20),(R (R Z5786 u120 120) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R Z7578 u28 28),Z1899,Z1899⟩,(R Z2874 u120 120)⟩,⟨⟨Z453,(R (R Z4965 u63 63) u127 127),Z453,Z453⟩,⟨Z1108,(R Z6789 u44 44),Z1108,Z1108⟩,⟨Z2083,(R (R Z7745 u28 28) u98 98),Z2083,Z2083⟩,Z3385⟩,⟨⟨Z582,(R (R Z5276 u63 63) u127 127),Z582,Z582⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6907 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2316 u46 46) u61 61),Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4294,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z784 u32 32),(R Z5535 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1675 1),(R Z7355 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2659⟩,⟨⟨(R u71 Z327 71),Z4816,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1006 84),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,Z7616,Z1928,Z1928⟩,(R u57 Z2947 57)⟩,⟨⟨Z480,(R (R Z5020 u63 63) u127 127),Z480,Z480⟩,⟨(R u7 Z1148 7),(R Z6835 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R (R Z7765 u28 28) u44 44),Z2131,Z2131⟩,Z3447⟩,⟨⟨Z620,Z5318,Z620,Z620⟩,⟨Z1384,(R Z6994 u28 28),Z1384,Z1384⟩,Z2423,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R Z5582 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,(R Z7440 u44 44),Z1732,Z1732⟩,(R u36 Z2680 36)⟩,⟨⟨(R u7 Z343 7),(R (R Z4882 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1022 84),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1987 7),Z7668,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z503,Z5197,Z503,Z503⟩,⟨(R Z1205 u20 20),(R Z6861 u98 98),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2208,(R (R Z7812 u44 44) u98 98),Z2208,Z2208⟩,Z3545⟩,⟨⟨(R Z651 u69 69),(R Z5366 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1434 84),(R Z7032 u44 44),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2509 57),Z3824⟩⟩,⟨⟨⟨Z247,(R Z4702 u124 124),Z247,Z247⟩,⟨(R u84 Z894 84),Z5743,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1822 36),(R Z7484 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1070 u69 69),Z6749,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),Z7716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335⟩,⟨⟨Z544,Z5224,Z544,Z544⟩,⟨(R u121 Z1271 121),Z6885,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,(R Z7845 u44 44),Z2237,Z2237⟩,Z3644⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5398 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7154 u44 44),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2585 u54 54) u58 58),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z5470 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7271 u98 98),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2643⟩,⟨⟨(R u7 Z308 7),(R Z4781 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z950 84),(R (R Z5806 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1905,(R Z7591 u28 28),Z1905,Z1905⟩,Z2884⟩,⟨⟨Z460,Z4973,Z460,Z460⟩,⟨(R (R Z1126 u94 94) u118 118),Z6801,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7751 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨Z587,(R (R Z5291 u63 63) u127 127),Z587,Z587⟩,⟨Z1361,Z6925,Z1361,Z1361⟩,Z2336,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4310 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z795,Z5542,Z795,Z795⟩,⟨(R u65 Z1703 65),(R Z7360 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2663⟩,⟨⟨(R u71 Z331 71),Z4849,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1010 84),(R Z5855 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7632,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨Z484,Z5031,Z484,Z484⟩,⟨(R u71 Z1163 71),(R (R Z6844 u28 28) u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7769 u98 98),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3471⟩,⟨⟨Z626,(R (R Z5326 u63 63) u127 127),Z626,Z626⟩,⟨Z1390,(R Z6998 u28 28),Z1390,Z1390⟩,(R (R Z2448 u112 112) u127 127),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4607,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z5713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z7450 u28 28),Z1791,Z1791⟩,Z2719⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4888 u63 63) u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1038,Z6717,Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z7682 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z519,Z5202,Z519,Z519⟩,⟨(R u96 Z1210 96),Z6866,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2220,Z7821,Z2220,Z2220⟩,Z3564⟩,⟨⟨(R u30 Z655 30),(R Z5375 u112 112),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1461,(R Z7097 u28 28),Z1461,Z1461⟩,(R u121 Z2538 121),Z3829⟩⟩,⟨⟨⟨Z272,(R (R (R Z4726 u63 63) u120 120) u127 127),Z272,Z272⟩,⟨(R u84 Z901 84),(R Z5747 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1830 36),(R Z7526 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2826⟩,⟨⟨(R u65 Z418 65),Z4938,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1075 u69 69),Z6757,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u36 Z2036 36),(R Z7728 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3352⟩,⟨⟨Z548,Z5230,Z548,Z548⟩,⟨(R u121 Z1279 121),Z6889,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z7851 u44 44),Z2241,Z2241⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z5406 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z7195,Z1553,Z1553⟩,(R (R Z2608 u118 118) u122 122),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3939,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z722 7),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1581 96),(R Z7238 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2619⟩,⟨⟨Z291,Z4741,Z291,Z291⟩,⟨(R u84 Z906 84),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7541 u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z2848⟩,⟨⟨(R u65 Z428 65),Z4947,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1081 30),(R Z6769 u28 28),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2050,(R Z7738 u28 28),Z2050,Z2050⟩,Z3373⟩,⟨⟨Z574,(R Z5265 u120 120),Z574,Z574⟩,⟨(R u30 Z1305 30),Z6894,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2292 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4191,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R (R Z5487 u63 63) u127 127),Z771,Z771⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7283 u44 44),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2649⟩,⟨⟨(R u7 Z315 7),Z4789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z999 84),(R (R Z5831 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u69 69),(R Z7596 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z470,Z5007,Z470,Z470⟩,⟨(R u7 Z1135 7),Z6813,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z7758 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨Z593,(R (R Z5302 u63 63) u127 127),Z593,Z593⟩,⟨Z1369,(R Z6961 u28 28),Z1369,Z1369⟩,(R (R Z2346 u110 110) u125 125),Z3738⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4407,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z5555,Z811,Z811⟩,⟨Z1718,Z7404,Z1718,Z1718⟩,Z2668⟩,⟨⟨(R u7 Z336 7),Z4862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1015 84),(R (R Z5860 u120 120) u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7646 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3018⟩,⟨⟨Z489,(R (R Z5046 u63 63) u127 127),Z489,Z489⟩,⟨(R u71 Z1172 71),Z6849,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7798 u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z635,Z5334,Z635,Z635⟩,⟨(R u84 Z1422 84),Z7017,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2453 u127 127),Z3801⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4663 u112 112) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z859,(R (R Z5735 u112 112) u120 120),Z859,Z859⟩,⟨(R Z1813 u100 100),(R Z7466 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z368 71),(R (R Z4901 u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1053,Z6726,Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z7695 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨Z529,Z5212,Z529,Z529⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6876,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2225,Z7830,Z2225,Z2225⟩,Z3606⟩,⟨⟨Z680,(R (R Z5381 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7133 u28 28) u44 44),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z5424 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R Z7251 u28 28),Z1590,Z1590⟩,Z2630⟩,⟨⟨(R Z295 u69 69),(R Z4749 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z915,(R (R Z5778 u63 63) u127 127),Z915,Z915⟩,⟨Z1894,(R Z7557 u44 44),Z1894,Z1894⟩,Z2864⟩,⟨⟨Z440,(R (R Z4951 u63 63) u127 127),Z440,Z440⟩,⟨(R u30 Z1090 30),(R Z6785 u98 98),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z7742 u28 28) u98 98),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3380⟩,⟨⟨Z579,Z5271,Z579,Z579⟩,⟨(R (R Z1336 u94 94) u122 122),Z6898,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2306,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4249 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,(R (R Z5505 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1666 1),(R Z7333 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2656⟩,⟨⟨(R u71 Z320 71),(R Z4796 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1003 84),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1923 u69 69),(R Z7610 u98 98),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2941 57)⟩,⟨⟨Z477,Z5017,Z477,Z477⟩,⟨(R u7 Z1143 7),(R Z6831 u98 98),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z7762 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨Z597,(R (R Z5310 u120 120) u124 124),Z597,Z597⟩,⟨Z1375,(R Z6982 u28 28),Z1375,Z1375⟩,Z2403,Z3758⟩⟩,⟨⟨⟨Z88,(R Z4543 u120 120),Z88,Z88⟩,⟨(R u1 Z823 1),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),(R Z7424 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u36 Z2674 36)⟩,⟨⟨(R u7 Z340 7),(R (R Z4867 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1019 84),(R (R Z5866 u120 120) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R Z7650 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,(R (R (R Z5055 u63 63) u120 120) u127 127),Z493,Z493⟩,⟨Z1186,(R Z6856 u98 98),Z1186,Z1186⟩,⟨Z2189,(R Z7806 u98 98),Z2189,Z2189⟩,Z3517⟩,⟨⟨(R Z647 u69 69),(R Z5338 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1428 84),(R Z7027 u44 44),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2479 u44 44) u64 64),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z885 u20 20),(R Z5740 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1817,Z7472,Z1817,Z1817⟩,Z2764⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨Z1060,Z6741,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z7708 u44 44) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3324⟩,⟨⟨Z540,Z5218,Z540,Z540⟩,⟨(R u121 Z1265 121),Z6881,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z7836,Z2234,Z2234⟩,Z3611⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5390 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7145 u98 98),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2560,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z5428 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1638 96),(R Z7256 u28 28),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2635⟩,⟨⟨(R u7 Z304 7),Z4776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z943,(R (R (R Z5787 u63 63) u120 120) u127 127),Z943,Z943⟩,⟨Z1900,(R Z7588 u28 28),Z1900,Z1900⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z455,Z4968,Z455,Z455⟩,⟨Z1114,Z6791,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z7746 u28 28) u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨Z583,Z5279,Z583,Z583⟩,⟨Z1341,Z6910,Z1341,Z1341⟩,(R (R Z2318 u46 46) u61 61),Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4299,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z785,Z5536,Z785,Z785⟩,⟨(R u65 Z1698 65),(R Z7356 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2660⟩,⟨⟨(R u71 Z328 71),Z4820,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z7623 u44 44),Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z481,Z5023,Z481,Z481⟩,⟨(R u7 Z1149 7),(R (R Z6840 u28 28) u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z7766 u28 28),Z2136,Z2136⟩,Z3449⟩,⟨⟨Z621,(R Z5320 u112 112),Z621,Z621⟩,⟨Z1386,(R Z6995 u28 28),Z1386,Z1386⟩,(R Z2425 u63 63),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4585 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1768 36),(R (R Z7445 u28 28) u98 98),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u7 Z344 7),(R Z4883 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,(R (R (R Z5871 u63 63) u124 124) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7671,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,Z5198,Z514,Z514⟩,⟨(R Z1206 u32 32),(R Z6862 u98 98),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2212 u44 44),(R (R Z7813 u44 44) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3546⟩,⟨⟨Z652,Z5368,Z652,Z652⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z7043 u28 28),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R u57 Z2512 57),Z3825⟩⟩,⟨⟨⟨Z268,(R (R Z4707 u63 63) u127 127),Z268,Z268⟩,⟨Z895,(R Z5744 u120 120),Z895,Z895⟩,⟨(R u36 Z1824 36),(R Z7491 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u1 Z401 1),(R Z4934 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1072 u69 69),(R Z6754 u28 28),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2024,(R Z7723 u44 44),Z2024,Z2024⟩,Z3337⟩,⟨⟨Z545,Z5225,Z545,Z545⟩,⟨(R u121 Z1274 121),Z6886,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z7846,Z2238,Z2238⟩,Z3645⟩,⟨⟨Z705,(R (R Z5400 u112 112) u120 120),Z705,Z705⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7163 u44 44),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2586 u54 54) u58 58),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z751 71),(R (R Z5472 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7273,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2644⟩,⟨⟨(R u7 Z309 7),(R Z4782 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z952 84),(R (R Z5810 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1908,(R Z7592 u28 28),Z1908,Z1908⟩,Z2885⟩,⟨⟨Z461,Z4975,Z461,Z461⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6802 u44 44),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z7752 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3415⟩,⟨⟨Z588,(R (R Z5296 u112 112) u124 124),Z588,Z588⟩,⟨(R Z1362 u28 28),(R Z6936 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2339,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4311 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z796 96),Z5547,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1704 65),(R Z7361 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2664⟩,⟨⟨(R u71 Z332 71),Z4853,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1011 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1954,(R Z7633 u28 28),Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨Z485,(R (R Z5035 u63 63) u127 127),Z485,Z485⟩,⟨(R u71 Z1165 71),(R Z6845 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7774 u98 98),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3472⟩,⟨⟨Z628,Z5329,Z628,Z628⟩,⟨Z1391,(R Z6999 u28 28),Z1391,Z1391⟩,(R Z2449 u112 112),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),(R Z5714 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z7451 u28 28),Z1802,Z1802⟩,Z2735⟩,⟨⟨(R u71 Z364 71),(R Z4891 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1044,Z6719,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z7691 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6867,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2221,(R Z7823 u44 44),Z2221,Z2221⟩,Z3572⟩,⟨⟨Z657,Z5376,Z657,Z657⟩,⟨Z1484,(R Z7108 u28 28),Z1484,Z1484⟩,(R u121 Z2541 121),Z3830⟩⟩,⟨⟨⟨Z287,(R (R (R Z4727 u63 63) u120 120) u127 127),Z287,Z287⟩,⟨(R u84 Z902 84),(R Z5748 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1831 36),(R (R Z7527 u28 28) u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2828⟩,⟨⟨(R u65 Z421 65),Z4941,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z6759,Z1076,Z1076⟩,⟨(R u36 Z2041 36),(R Z7729 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3353⟩,⟨⟨Z551,Z5231,Z551,Z551⟩,⟨(R u121 Z1280 121),Z6890,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2272,Z3656⟩,⟨⟨(R u7 Z714 7),(R (R Z5407 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u32 32),(R Z7211 u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2610 u98 98) u122 122),Z3895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27846 ok27846)
