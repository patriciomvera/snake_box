import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s32258 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 7969741127546529169444) (lf 90117)) (node (lf 127005338427555) (lf 125351036813340) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449862223) (lf 1116992771199664182) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 738665111987978248) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 92368171745412) (lf 128652189450312) (lf 7674755355251759988778) (lf 92368171745412)) (node (lf 16040452267) (lf 1026940568519524380) (lf 16040452267) (lf 16040452267)) (node (lf 118761551593620) (lf 963886874261880904) (lf 118761551593620) (lf 118761551593620)) (node (lf 1720444884563640382) (lf 6272586616372495335436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027202705) (lf 14630469676) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070832476190) (lf 8634058103580927934504) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034719) (lf 9150621000632472748108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309867) (lf 7305631310497920057364) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 136353133035596) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1144014369366392884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911015) (lf 9371981937213971415130) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 891795195900248086) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204359) (lf 119856096296988) (lf 7305793448880598712356) (lf 1204359)) (node (lf 2751766537) (lf 100059450884124) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 8412679167994082541622) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713584) (lf 7969786148149640167432) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 79174300680324) (lf 981902375839809622) (lf 936845485825196080) (lf 79174300680324)) (node (lf 11879653521) (lf 1053968763756265500) (lf 11879653521) (lf 11879653521)) (node (lf 1108004270019068102) (lf 1008926169741606984) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3482023) (lf 7305649320498383061004) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 15301640244) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 126450682724396) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 9150566961834990714964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 7453277320681902964756) (lf 3391803) (lf 3391803))) (node (node (lf 15100813471) (lf 131955757547606) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 954875276826345524) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128745) (lf 9150639029324633423974) (lf 16175128745) (lf 16175128745)) (node (lf 3359091) (lf 7969714100451206758426) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 1144006672784883723) (lf 792724800190939174) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 119852807815196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080978823360118928) (lf 9372062982216054931510) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859763) (lf 7674755336560062316552) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 14227767324) (lf 8781623064364780814404) (lf 1433745)) (node (lf 3691307031) (lf 92363808997416) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769417) (lf 1144042956669141064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 7674728317161321299980) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530236715075) (lf 131948912115756) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024035) (lf 8486484176279750525014) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 5903651740395191353366) (lf 3293511) (lf 3293511))) (node (node (lf 8338730055520019054755) (lf 128658162139236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314784459) (lf 1035945568885194804) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545428901930) (lf 5534689829625983565832) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 891797394923503642) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 8781559997477323096102) (lf 581639)) (node (lf 3288719403) (lf 963886874261880860) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1008926169741606970) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 116559507521576) (lf 5435957261) (lf 5435957261)) (node (lf 8120623157) (lf 1026913080728682536) (lf 8120623157) (lf 8120623157)) (node (lf 14698496154) (lf 8265123241897275113548) (lf 14698496154) (lf 14698496154)) (node (lf 3244321) (lf 8781325800401094754324) (lf 3244321) (lf 3244321))) (node (node (lf 86871821664394) (lf 14362001480) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964839618) (lf 1026943867054456876) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789637) (lf 9150639020528540401750) (lf 15369789637) (lf 15369789637)) (node (lf 3408215) (lf 6494019608349008805910) (lf 3408215) (lf 3408215))) (node (node (lf 125355601207428) (lf 819747494782369820) (lf 125355601207428) (lf 125355601207428)) (node (lf 114912724033677) (lf 1080990361923141684) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 675614717204676616) (lf 62129856897103) (lf 62129856897103)) (node (lf 12214951990) (lf 7453340377673756033056) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 155659) (lf 16644104312) (lf 7674611236765148987428) (lf 155659)) (node (lf 8486322021408760414342) (lf 3892740124) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 8265060179407863906358) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 7453232278088559411208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352267) (lf 139647037456456) (lf 7453340386469849055280) (lf 352267)) (node (lf 8781505959783715651750) (lf 1117012562409111580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907527) (lf 1053958868151468104) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204243271870) (lf 7453178237092054122508) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812111379) (lf 15704342572) (lf 1812111379) (lf 1812111379)) (node (lf 12819292319) (lf 9150593959243499175976) (lf 12819292319) (lf 12819292319)) (node (lf 52232909938767) (lf 9372026965513663807564) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 126450682773556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526599) (lf 8855464099248444571744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 936831192174034966) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 136348770959388) (lf 882795693226885156) (lf 1335435)) (node (lf 11342766245) (lf 1008906378532012060) (lf 11342766245) (lf 11342766245)) (node (lf 101553901283135817486237712) (lf 8412697182392592056374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 7453340364479616499720) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 139275) (lf 1053962168901124186) (lf 7969876249829001691198) (lf 139275)) (node (lf 1080961229026295952) (lf 1144042956669141020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004270018969750) (lf 1080987063388209224) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260681) (lf 7231871351402665394188) (lf 3260681) (lf 3260681))) (node (node (lf 10182981059645083369476) (lf 16643981364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6644359235) (lf 954863182198259756) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738332016672) (lf 9150593983432754987092) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 7674728321559367811092) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 12101460469257547055112) (lf 1035940071326974004) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16711983273) (lf 9150666053121420951658) (lf 16711983273) (lf 16711983273)) (node (lf 3252619) (lf 6272640667264605274138) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 117657073008684) (lf 8781505954281794551846) (lf 10000343173)) (node (lf 95668988559498) (lf 128649974579228) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 123151745351738) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 8781587002582412951560) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 15301640220) (lf 8781587036667273412678) (lf 1695883)) (node (lf 100617327796375) (lf 1116985074618105896) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 8043735291414593568844) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 8781541968785162420236) (lf 3162391) (lf 3162391))) (node (node (lf 963870385950048390) (lf 13690830906) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55530505183301) (lf 1008918473160097836) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 8412724221582542372950) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 6051252714582900473878) (lf 3457353) (lf 3457353))) (node (node (lf 55528894308389) (lf 128658296356966) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634004080183119200394) (lf 1008926169741606964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 6493920521460625080328) (lf 131407411962027) (lf 131407411962027)) (node (lf 9060286475) (lf 909811793433018394) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1630343) (lf 1035927976698888199) (lf 7453277332776530870314) (lf 1630343)) (node (lf 3154468903) (lf 1035944469373550620) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1144039658134208570) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 7969660049559096819724) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (node (lf 171531867439144) (lf 8043699242826365239336) (lf 171531867439144) (lf 171531867439144)) (node (lf 745557) (lf 8855419052257054507084) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 7010456383720266088468) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 15435874376) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 1053968763756265516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 8412724223781565628506) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162463) (lf 7969849206241004863510) (lf 3162463) (lf 3162463))) (node (node (lf 56628540203047) (lf 1008898681950502940) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 1144046255204073524) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324303) (lf 693629115714191368) (lf 69826438324303) (lf 69826438324303)) (node (lf 13691347020) (lf 8781541979780278698016) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 548883) (lf 9328558108) (lf 7231916400593078714404) (lf 548883)) (node (lf 26940786663461) (lf 117653515960348) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017710) (lf 6494019600652427411464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1400971) (lf 963886877818667092) (lf 7969876242132420296752) (lf 1400971)) (node (lf 62125695672337) (lf 1053965465221333020) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 981902372551442504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 6272613637970259607564) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 12214255668) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833775) (lf 9371999924124690235432) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664186958) (lf 8634040113371674230868) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3391797) (lf 7453223277486374420500) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 116553870278708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 9372026976508780085344) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 1071939182069006358) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 819747500218302504) (lf 891802892481642532) (lf 1597603)) (node (lf 97318121808009) (lf 1080963973643681820) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595533) (lf 8486511180285328752694) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 7674728314962298044424) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 1144042957541720170) (lf 909831584642318398) (lf 385035)) (node (lf 12282388643) (lf 819747494782402600) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1117018059967332424) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 7674611223571009454092) (lf 3195149) (lf 3195149))) (node (node (lf 116558232961156) (lf 112162400469046) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 1026920777309929516) (lf 14161584323) (lf 14161584323)) (node (lf 15101198496) (lf 8634112170965712289876) (lf 15101198496) (lf 15101198496)) (node (lf 3547567) (lf 7969885233938512265236) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 963886874261880884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750888) (lf 5682227753418909384712) (lf 136354878750888) (lf 136354878750888)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 128652189450284) (lf 7969876236634862157862) (lf 11074117765)) (node (lf 26941055131685) (lf 981896874993221660) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1008918473160097850) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 16643981340) (lf 972888576495386698) (lf 1433759)) (node (lf 135801968320663) (lf 8412535045109425029160) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007636) (lf 8634031101774372962380) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326231) (lf 8781559983183671934988) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 15033172026) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681079912863791333380) (lf 1035944469373550636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 8486529212276024311894) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 88255274414891845003001860) (lf 131957099724906) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 1144034160575987764) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 7674512142180183867400) (lf 130857656139946) (lf 130857656139946)) (node (lf 11275427880) (lf 7305649331493499338784) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 7305793452179133595690) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1144030862041055260) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 954875276826345544) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957162926262) (lf 6051207673089068548108) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10805715085) (lf 136350717116456) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 8043735271623384268840) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794701) (lf 8634085144969901506636) (lf 794701) (lf 794701)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 116561923440716) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1117021358502264876) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 9150593986731289870426) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7453367393773962166294) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553286) (lf 1144006672784883740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 1053942375476838454) (lf 5436465223) (lf 5436465223)) (node (lf 110621361574202983892762670) (lf 6125057697579801018376) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 14362435670) (lf 8781559994178788212768) (lf 14362435670) (lf 14362435670))))) (node (node (node (node (lf 1138821) (lf 112159514787868) (lf 7969786163542802956324) (lf 1138821)) (node (lf 26940786663433) (lf 126450682724380) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 8855392018564662329398) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372022478413690945710) (lf 7231916385199915925512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 80999653353768227677749252) (lf 1008922874092453972) (lf 7674755358550294872112) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 1035953265466703900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1053959967663112264) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 14227767348) (lf 14161207443) (lf 14161207443)) (node (lf 1564833) (lf 112155286732844) (lf 1564833) (lf 1564833)) (node (lf 105785658223678075989245982) (lf 8265123246295321624660) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178809) (lf 7453232284685629177876) (lf 3178809) (lf 3178809))) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852103) (lf 126450682888244) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128805) (lf 8855491123045232099428) (lf 16175128805) (lf 16175128805)) (node (lf 3408241) (lf 7010483408616565243930) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 1008898684568207400) (lf 7453250308979743342630) (lf 1409359877)) (node (lf 792726454291169416) (lf 123151745237020) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132505178579089) (lf 8855473083357955145782) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 7674737322161552801800) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 12214255644) (lf 891820484667686980) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 1035920280117411880) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 1117019159478976584) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 7674638245168773726220) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 123157516910646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 112155286896684) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 9150639019429028773972) (lf 6913040483) (lf 6913040483)) (node (lf 3293509) (lf 909808494898135060) (lf 3293509) (lf 3293509))) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 1080980466318344244) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 7453367395972985421850) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 119856096297012) (lf 891803991993270310) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1053954470104891420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 1035944469373550650) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 918826688061177896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 8043744298613848326220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 16643981370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377247941) (lf 1117010363385823276) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542244) (lf 8855473100950141190230) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211601) (lf 7453232285785140805654) (lf 3211601) (lf 3211601))) (node (node (lf 125355601207458) (lf 139654083887216) (lf 125355601207458) (lf 125355601207458)) (node (lf 42336231399437) (lf 1117015860944044084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999)) (node (lf 1138732) (lf 7453250305681208459296) (lf 1138732) (lf 1138732)))) (node (node (node (lf 92918464454789) (lf 117656804573256) (lf 7453376411968333201450) (lf 92918464454789)) (node (lf 12819243183) (lf 1053959967663112220) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708356) (lf 1026932871938015304) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712122584) (lf 7453160222693544607756) (lf 16712122584) (lf 16712122584))) (node (node (lf 11879456905) (lf 589868) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 8634031081983163662376) (lf 1564735) (lf 1564735)) (node (lf 630813) (lf 8486529206778466173004) (lf 630813) (lf 630813)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 125358016593996) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 954863182198259764) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007367) (lf 9150612001129799385178) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 8781532967083465801750) (lf 3457381) (lf 3457381))) (node (node (lf 127004935774371) (lf 112155286667292) (lf 127004935774371) (lf 127004935774371)) (node (lf 6375989323) (lf 963870381587365942) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 7305649318299359805448) (lf 132507192090799) (lf 132507192090799)) (node (lf 15033491552) (lf 7231871364596804927524) (lf 15033491552) (lf 15033491552)))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 747687704405524516) (lf 155653)) (node (lf 127005875298467) (lf 126450682658844) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 7822338321638029361206) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 6494001586253917896712) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 92368641532038) (lf 131950455947336) (lf 7969903260431649685546) (lf 92368641532038)) (node (lf 12819226791) (lf 1035947767908483100) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1008922871206674504) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 7010456379322219577356) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7674638256168252833928) (lf 15033172012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11732696719070564040734) (lf 8412724196293774934056) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 8855491109851092566092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 7453205263087864905748) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 139651667968076) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 4832313396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 9150639022727563657306) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 7674755344256643710998) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 123154631229468) (lf 7453367401470543560740) (lf 1335431)) (node (lf 3288670217) (lf 918834384642424860) (lf 3288670217) (lf 3288670217)) (node (lf 62127843385361) (lf 8486466144289054965814) (lf 62127843385361) (lf 62127843385361)) (node (lf 202317723467824) (lf 792708307516522504) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 918813498284261508) (lf 1053959969877868630) (lf 1071953475720167472) (lf 918813498284261508)) (node (lf 16174686377) (lf 1117019159478976540) (lf 16174686377) (lf 16174686377)) (node (lf 972895731106496662) (lf 1053962166686400584) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 7453223273088327909388) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 15435874356) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 131948911951916) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 7969786154746709934100) (lf 3473723) (lf 3473723))) (node (node (lf 15100813457) (lf 136353804124246) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 963882476215304244) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999657) (lf 9371999958209550696550) (lf 16711999657) (lf 16711999657)) (node (lf 3391859) (lf 8781370839695903424538) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 100059182366727) (lf 7453340380972290916390) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 123151745351708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855446076609906966672) (lf 112155286896698) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 909801897828368392) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 14362001436) (lf 909835982688829510) (lf 1695889)) (node (lf 34638307581975) (lf 918826688061014056) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 1117024657037197384) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 7969876222341210996748) (lf 3326223) (lf 3326223))) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412128323) (lf 136347495497772) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 8855419057754612645974) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 7453178242589612261398) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 1080981565829988404) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 5682263782215928414216) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 8781541976481743814682) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 7969930279830390702118) (lf 1122439)) (node (lf 3288719399) (lf 981901273039798300) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1117012562409111610) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 117659019165736) (lf 2214731785) (lf 2214731785)) (node (lf 8120623145) (lf 1053934678895558696) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 8412697194487219961932) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 6051225691885624573972) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 14630469704) (lf 119857371897994) (lf 119857371897994)) (node (lf 954875284410613892) (lf 1035951066443415596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789605) (lf 9150666042126304673878) (lf 15369789605) (lf 15369789605)) (node (lf 3424599) (lf 7453250300183650320406) (lf 3424599) (lf 3424599))) (node (node (lf 1368103) (lf 918826688060915740) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 1144040757645852724) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856897071) (lf 5903651732698609958920) (lf 62129856897071) (lf 62129856897071)) (node (lf 1138746) (lf 7453367399271520305184) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 286731) (lf 16644137080) (lf 7969759141945038684196) (lf 286731)) (node (lf 8486322024707362447494) (lf 4832264220) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 7674593206973476683784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 614411) (lf 954875280517398604) (lf 7305793455477668479024) (lf 614411)) (node (lf 1450033) (lf 1144034160575987740) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1080980466318344264) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114775742) (lf 7969687071156861091852) (lf 17114775742) (lf 17114775742))) (node (node (lf 1812127763) (lf 16107044908) (lf 1812127763) (lf 1812127763)) (node (lf 17114325175) (lf 8486529186987256873000) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 8043744303011894837332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 131948912001076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 8781587010278994346006) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 139647037456412) (lf 7453376408669798318116) (lf 1597579)) (node (lf 97318121824393) (lf 1026920777309929500) (lf 97318121824393) (lf 97318121824393)) (node (lf 101553901350691461298487312) (lf 8486484158687564480566) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174948529) (lf 7969849198544423469064) (lf 16174948529) (lf 16174948529))) (node (node (lf 253969) (lf 1117012563684425818) (lf 7674737351848366751806) (lf 253969)) (node (lf 3691421747) (lf 1117024657037197340) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 1117015860944044104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 7453232280287582666764) (lf 3293449) (lf 3293449))) (node (node (lf 10000416900) (lf 17046683700) (lf 10000416900) (lf 10000416900)) (node (lf 97322144410151951708749891) (lf 963870381587218476) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709622460577) (lf 9371954912317672259668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 7969876226739257507860) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 1080976068271767604) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16712081577) (lf 9372063010803357253738) (lf 16712081577) (lf 16712081577)) (node (lf 3375481) (lf 7453232287984164061210) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 119856096297004) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 1053937981793255562) (lf 136347495497756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 136347495497786) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 972852292611670024) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 15435874332) (lf 972886377472131142) (lf 1302663)) (node (lf 105015642742935) (lf 1144006672784982056) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 8265096220299510841420) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227927) (lf 7674755338759085572108) (lf 3227927) (lf 3227927))) (node (node (lf 963870386419851398) (lf 14227767354) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042054213) (lf 1035940071326973996) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 8486511197877514797142) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 7453205264187376533526) (lf 3490121) (lf 3490121))) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 1026940568519524404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 7231790284410349322248) (lf 131407411765419) (lf 131407411765419)) (node (lf 1105948) (lf 972862188216320026) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 7969786166841337839658) (lf 1122313)) (node (lf 4228243499) (lf 1053958868151468060) (lf 4228243499) (lf 4228243499)) (node (lf 5704933445) (lf 1117019159478976570) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 666609716973174796) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (node (lf 34638576115755) (lf 8265060171711282511912) (lf 34638576115755) (lf 34638576115755)) (node (lf 745549) (lf 9371927886321861476428) (lf 745549) (lf 745549)) (node (lf 3162407) (lf 7231817312605183361044) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 16107044936) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839556) (lf 1080990361923141676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 8486511200076538052698) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 855766398881218582) (lf 3277151) (lf 3277151))) (node (node (lf 88858040197222780681601030) (lf 1026913080728420380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968211596) (lf 100060390441014) (lf 114362968211596) (lf 114362968211596)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 14228185172) (lf 7674755349754201849888) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 548899) (lf 100064618266652) (lf 7305703376888051138596) (lf 548899)) (node (lf 2751782949) (lf 119852807651356) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 8412670160794827784246) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 7305676339897124077576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1663115) (lf 981901276328181844) (lf 7453376415266868084784) (lf 1663115)) (node (lf 11215841098488869093392) (lf 1080987063388209180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 1008923970718318664) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 7010483400919983849484) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 475188) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 100059182432300) (lf 140200551833759) (lf 140200551833759)) (node (lf 105784551419033653416149022) (lf 8855401042256591503444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 7969732111551181389844) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 117653516124212) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 8634112179761805312100) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 6051252716781923729434) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 92368037019688) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1144014369366392860) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353743) (lf 8634085132875273601078) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 11274616860) (lf 8781560010671462629438) (lf 385055)) (node (lf 12282388627) (lf 92363808931880) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1144039658134208584) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 7969759128750899150860) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 116560447045686) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 1035927976698888236) (lf 15235326147) (lf 15235326147)) (node (lf 123709555343520) (lf 8855473099850629562452) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457347) (lf 891794096388620308) (lf 3457347) (lf 3457347))) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 981901273039798324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549855912) (lf 5903588682303826657288) (lf 136355549855912) (lf 136355549855912)) (node (lf 3473785) (lf 765696605356900378) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 139647305891884) (lf 7453376409769309945894) (lf 13221601413)) (node (lf 26941055131661) (lf 1008918473160097820) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 1080976068271767610) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 17046683676) (lf 972891875030270032) (lf 1695903)) (node (lf 855784546461073558) (lf 8486322021404397453352) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 8855392030659290234956) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 936825694615896076) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 15301640250) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 1117009263874179116) (lf 117111747289283) (lf 117111747289283)) (node (lf 8634112179769926238370) (lf 8855464093750886432854) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260747) (lf 7231862349700968775702) (lf 3260747) (lf 3260747))) (node (node (lf 125905424130211) (lf 136355146301546) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535388921925) (lf 1026943867054456884) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 7969660047360073564168) (lf 130857655943338) (lf 130857655943338)) (node (lf 360455) (lf 7453223284083444187168) (lf 360455) (lf 360455)))) (node (node (node (lf 79791760605864921497911300) (lf 9328721978) (lf 7453367404769078444074) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 981902372551442460) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 963882476215304264) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 6272568601973985820684) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 139649252048936) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 8265096200508301541416) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 8855446073854818779212) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 693635712783958036) (lf 3309863) (lf 3309863))) (node (node (lf 2214830093) (lf 117661435084876) (lf 2214830093) (lf 2214830093)) (node (lf 56630687899719) (lf 1117024657037197356) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 9371954915616207143002) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7674728322658879438870) (lf 3375461) (lf 3375461))) (node (node (lf 88859811120685952352403462) (lf 3490021404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1080963973643714614) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 6272631650169745866760) (lf 132507192090855) (lf 132507192090855)) (node (lf 14630838362) (lf 936836689732173856) (lf 14630838362) (lf 14630838362))))) (node (node (node (node (lf 1204357) (lf 116557561364508) (lf 792723700679311396) (lf 1204357)) (node (lf 2751782921) (lf 131948911951900) (lf 2751782921) (lf 2751782921)) (node (lf 53331750395977) (lf 9371900852629469298742) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 7305703361494888349704) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 1026937272601968724) (lf 7969903263730184568880) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 1080989262411497500) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415255) (lf 1080981565829988424) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 7969714092754625363980) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 14362001460) (lf 12013756563) (lf 12013756563)) (node (lf 12819243169) (lf 116553870114860) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 8412697198885266473044) (lf 1843297) (lf 1843297)) (node (lf 3211577) (lf 6494019607249497178132) (lf 3211577) (lf 3211577))) (node (node (lf 1297054836638056464) (lf 125358687682646) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453641) (lf 131948912115764) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 9150639028225121796196) (lf 16711999717) (lf 16711999717)) (node (lf 3441009) (lf 7231844337501482516506) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 1035920282332479528) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 1400875) (lf 136347495383068) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 9371981917422762115126) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 7969885227341442498568) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 475164) (lf 8781541999571487998020) (lf 1187979)) (node (lf 1499191) (lf 1053934678895329320) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1144040757645852744) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 125356540198966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161633475) (lf 116553870278700) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 9371999948313946046548) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 936830092662407188) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 1117009263874179124) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 7231754255613330292744) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 882790195668746266) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 136348502523956) (lf 7674755353052736733222) (lf 73735)) (node (lf 1351106279510458380) (lf 1080976068271767580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 11274764328) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 954855485617012776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410684874907) (lf 8265105227498765598796) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467))) (node (node (lf 85232590831888008332066826) (lf 17046683706) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289221) (lf 1008926169741606956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 9150621006130030886998) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 7674593214670058078230) (lf 3244369) (lf 3244369))) (node (node (lf 1026913085091496068) (lf 139654620758136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 1080989262411497524) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 7305586267904576503816) (lf 62129856929895) (lf 62129856929895)) (node (lf 1105972) (lf 8781415878990712094752) (lf 1105972) (lf 1105972)))) (node (node (node (lf 756683911430455428) (lf 117657073008712) (lf 7674737340853250474026) (lf 756683911430455428)) (node (lf 16040468655) (lf 1080981565829988380) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 1035940071326974024) (lf 118761551708308) (lf 118761551708308)) (node (lf 2089087) (lf 8781325796003048243212) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 13690830892) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705591) (lf 8855392010868080934952) (lf 69823216705591) (lf 69823216705591)) (node (lf 12839366270349736509468) (lf 8855464088253328293964) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3195179) (lf 6272613642368306118676) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 1026920777309929524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 9371972930014716657754) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 7453376400973216923670) (lf 3506533) (lf 3506533))) (node (node (lf 100617059377319) (lf 116553870049308) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449731147) (lf 1008906378532159542) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 7453223270889304653832) (lf 140203907735783) (lf 140203907735783)) (node (lf 15033171979) (lf 7305658340891777351716) (lf 15033171979) (lf 15033171979)))))) (node (node (node (node (node (lf 286725) (lf 15704612970) (lf 7231889378995314442276) (lf 286725)) (node (lf 6715398561535624495238) (lf 136347495268380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448519) (lf 7896125297933001785398) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 7231871349203642138632) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 106507) (lf 131950724382792) (lf 909820589526040618) (lf 106507)) (node (lf 16040452263) (lf 1053962166686400540) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1026937269984591944) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 7231817308207136849932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 15301640236) (lf 1204243) (lf 1204243)) (node (lf 96114251522628260181950494) (lf 8486511172588747358248) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690001951) (lf 9150639015030982262860) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522861) (lf 7969714097152671875092) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 116553870164020) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781927) (lf 9372026973210245202010) (lf 16577781927) (lf 16577781927)) (node (lf 3457383) (lf 7969903249436533407766) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 128652189450268) (lf 7674728330355460833316) (lf 1597575)) (node (lf 10920688686960707141640) (lf 954863182198259740) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 62128917192721) (lf 8855401025763917086774) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194321) (lf 7231979435594699227144) (lf 16175194321) (lf 16175194321))) (node (node (lf 112159850864778) (lf 1144031961552699403) (lf 7305793463174249873470) (lf 112159850864778)) (node (lf 132503030800529) (lf 1144040757645852700) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108004270019068054) (lf 1117012562409111624) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 7674584201973245181964) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931262867980292) (lf 15704342580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5033730115) (lf 136347495333932) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 8486511196778003169364) (lf 6510223393) (lf 6510223393)) (node (lf 3162431) (lf 7453340371076686266388) (lf 3162431) (lf 3162431))) (node (node (lf 123156108132496) (lf 139652339056726) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933703852041) (lf 981896874993221684) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081637) (lf 9150666050922397696102) (lf 16712081637) (lf 16712081637)) (node (lf 3424627) (lf 7453223280784909303834) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 100059182366731) (lf 7969849215037097885734) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 125351037042716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069898670224) (lf 116553870278714) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 135255098540210) (lf 7969930263337716285448) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302667) (lf 14630469660) (lf 7969930297422576746566) (lf 1302667)) (node (lf 105015642841255) (lf 954855485616848936) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 1144046255204073544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 7453376395475658784780) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 139650191573046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021443) (lf 139646433034284) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 9150566962934502342742) (lf 15772459235) (lf 15772459235)) (node (lf 3408201) (lf 693636812295585814) (lf 3408201) (lf 3408201))) (node (node (lf 29140078370853) (lf 136354743648356) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 1117010363385823284) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164155175485482) (lf 5903624711100845686792) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473791) (lf 7674755346455666966554) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 936839988267057190) (lf 1237127)) (node (lf 4228259887) (lf 1008922871206674460) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1117015860944044090) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 7453151215494289850380) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 119858042454056) (lf 3288473609) (lf 3288473609)) (node (lf 8120606761) (lf 1144006672785145896) (lf 8120606761) (lf 8120606761)) (node (lf 120410617757850) (lf 8486484170782192386124) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293473) (lf 6125012668180596998164) (lf 3293473) (lf 3293473))) (node (node (lf 119857170497674) (lf 15033172040) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026932878448541828) (lf 1117015860944044076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 9372026971011221946454) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 7453277321781414592534) (lf 3490135) (lf 3490135))) (node (node (lf 56628003282983) (lf 954855485616750620) (lf 56628003282983) (lf 56628003282983)) (node (lf 936861435992506508) (lf 1117021358502264884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 7453178234893030866952) (lf 69826572574799) (lf 69826572574799)) (node (lf 1105992) (lf 7453376406470775062560) (lf 1105992) (lf 1105992))))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 765702102915039268) (lf 548875)) (node (lf 8486322024707295297670) (lf 112155286732828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8855355989767643299894) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 7969741112153366380552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 963882479772155980) (lf 7453367408067613327408) (lf 1155211)) (node (lf 62125695688749) (lf 1026943867054456860) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1117009263874179144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114710206) (lf 6051252709085342334988) (lf 17114710206) (lf 17114710206))) (node (node (lf 10134659219) (lf 16643981356) (lf 10134659219) (lf 10134659219)) (node (lf 17114325167) (lf 8855464068462118993960) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 8265105231896812109908) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 136347495383092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 9371972933313251541088) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 972859989193064470) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 139647305891868) (lf 7674737337554715590692) (lf 1335443)) (node (lf 11879653543) (lf 1035927976698888220) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461298454544) (lf 8855419040162426601526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124760752) (lf 7305793433487435923464) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385041) (lf 1144034160575987719) (lf 7969885257028256448574) (lf 385041)) (node (lf 3959857203) (lf 1144046255204073500) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1144037459110920264) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7674593209172499939340) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 12214288438) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277955) (lf 981884780365135916) (lf 13356277955) (lf 13356277955)) (node (lf 15101264080) (lf 8486529211176512684116) (lf 15101264080) (lf 15101264080)) (node (lf 3309887) (lf 882786897133862932) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1117004865827602484) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 9372063014101892137072) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408249) (lf 747682206847385626) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 123154631229484) (lf 7453367402570055188518) (lf 13221568645)) (node (lf 128654538793098) (lf 954875276826345500) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107603027) (lf 963882476215304250) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 8781623031379431981064) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 15704342556) (lf 8781623065464292442182) (lf 1433735)) (node (lf 135802505322663) (lf 819747495050919976) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006221012) (lf 8412670172889455689804) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 14362001466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 1117004865827602476) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 8855446079352376918102) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 8781370837496880168982) (lf 3162443) (lf 3162443))) (node (node (lf 55528894275589) (lf 136354877866086) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 1053962166686400564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 7305577260705321746440) (lf 129207851638955) (lf 129207851638955)) (node (lf 1138716) (lf 1071941381092261914) (lf 1138716) (lf 1138716)))) (node (node (node (lf 40134926016521) (lf 1080963975187660854) (lf 7453340383171314171946) (lf 40134926016521)) (node (lf 7449468971) (lf 1080980466318344220) (lf 7449468971) (lf 7449468971)) (node (lf 5973385285) (lf 1117024657037197370) (lf 5973385285) (lf 5973385285)) (node (lf 16577781943) (lf 8781316788803793485836) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 128654135607336) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 8412634124301227360296) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 8412724216084984234060) (lf 745501) (lf 745501)) (node (lf 3211559) (lf 7305604288900155785236) (lf 3211559) (lf 3211559))) (node (node (lf 2214830107) (lf 16643981384) (lf 2214830107) (lf 2214830107)) (node (lf 1630279) (lf 1117019159478976556) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 8634085152666482901082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 8781505945485701529622) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 1035920280117379100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 954863182198292534) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 7305631303900850290696) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 14228217940) (lf 7969903254934091546656) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886702108) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 123151745187868) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434573) (lf 8486457137089800208438) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762365821102) (lf 7453250292487068925960) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1155085) (lf 1008922871206674439) (lf 7674737344151785357360) (lf 1155085)) (node (lf 11216124826914795126824) (lf 1117015860944044060) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441748119) (lf 1026938369496236104) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 589876) (lf 10403111059) (lf 10403111059)) (node (lf 1144019320927797406) (lf 3892740140) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 9150548947436481200212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 738671709057744916) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 123151745351732) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 8855473108646722584676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342703) (lf 6125039693076896153626) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 92363808899083) (lf 936838888755429412) (lf 1089541)) (node (lf 11342749833) (lf 116553870163996) (lf 11342749833) (lf 11342749833)) (node (lf 132506252353741) (lf 8855446061760190873654) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 882780300064096264) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 360476) (lf 7674737355146901635140) (lf 647199)) (node (lf 100067571941522) (lf 954855485616783400) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348809) (lf 1053968763756265544) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 7010555458514021908492) (lf 3260685) (lf 3260685))) (node (node (lf 14228299908) (lf 117659958689846) (lf 14228299908) (lf 14228299908)) (node (lf 13624729795) (lf 1053942375476805676) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 9371981933915436531796) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178821) (lf 8781541973183208931348) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1008922871206674484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549839528) (lf 6051162634893771505672) (lf 136355549839528) (lf 136355549839528)) (node (lf 3506553) (lf 7453277323980437848090) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 100064618266676) (lf 7674737338654227218470) (lf 11074183301)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1117004865827602490) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 5903624713299868942348) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 11274649640) (lf 1071971067906211920) (lf 1695919)) (node (lf 1107989974220161190) (lf 954855485616898088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087627) (lf 9150539935839179931724) (lf 6376087627) (lf 6376087627)) (node (lf 3195163) (lf 972854491634925580) (lf 3195163) (lf 3195163))) (node (node (lf 32437673615379) (lf 15435874362) (lf 32437673615379) (lf 32437673615379)) (node (lf 125907840311491) (lf 1035945568885194796) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 9150611998930776129622) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7453223278585886048278) (lf 3342667) (lf 3342667))) (node (node (lf 125905424130181) (lf 139653681234026) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436448843) (lf 1035951066443415604) (lf 5436448843) (lf 5436448843)) (node (lf 129207784521898) (lf 666607517949919240) (lf 129207784521898) (lf 129207784521898)) (node (lf 1105964) (lf 738678306127511584) (lf 1105964) (lf 1105964)))) (node (node (node (lf 9740205152082650513412) (lf 116557292929096) (lf 7969876238833885413418) (lf 9740205152082650513412)) (node (lf 11879702699) (lf 1026938369496236060) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 981896874993221704) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 6493929530858903093260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 426028) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814563866) (lf 8412670153098246389800) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 696397) (lf 9150593979034708475980) (lf 696397) (lf 696397)) (node (lf 3326247) (lf 8781343814799604269076) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 119860458373196) (lf 1302559) (lf 1302559)) (node (lf 47834057990211) (lf 1144050653250650156) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208400242012120989734) (lf 8486529214475047567450) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 7969876227838769135638) (lf 3391845) (lf 3391845))) (node (node (lf 96218610196643) (lf 100059182366748) (lf 96218610196643) (lf 96218610196643)) (node (lf 7449747535) (lf 918834384642572342) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 6493992579054663139336) (lf 140203907735787) (lf 140203907735787)) (node (lf 14630871130) (lf 972865486751203360) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 1335429) (lf 117656804573212) (lf 7453340379872779288612) (lf 1335429)) (node (lf 3288670245) (lf 136347495333916) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 8043744286519220420662) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7453277314084833198088) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 1053958870366240852) (lf 909823888060923952) (lf 81000834017446539126980612)) (node (lf 132503030849705) (lf 1117018059967332380) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 1117010363385823304) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 14630469684) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 119852807651372) (lf 1450145) (lf 1450145)) (node (lf 6510338129) (lf 8486484175180238897236) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 7453250299084138692628) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164884652048) (lf 126458199326806) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 136347495497780) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023721) (lf 9150666049822886068324) (lf 15504023721) (lf 15504023721)) (node (lf 3457393) (lf 7305631313796454940698) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 1035920282600914984) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 32438747504683) (lf 112155286896668) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670284) (lf 8855491097756464660534) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023603) (lf 891787499318853640) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 589852) (lf 7969930296323065118788) (lf 1187975)) (node (lf 4228309031) (lf 1144006672784916520) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 1080992560946430024) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 7453340366678639755276) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 117653516124204) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 9372026969911710318676) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 972858889681436692) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 139653010145376) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1144030862041055284) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 7453115184498247565320) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 7453376403172240179226) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 139647037456436) (lf 7969903258232626429990) (lf 188423)) (node (lf 1351104630041640972) (lf 1117004865827602460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 1080981565829988410) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 11274879016) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 963862685005971496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698561738) (lf 8486466156383682871372) (lf 14698561738) (lf 14698561738)) (node (lf 3178785) (lf 7453160227091591118868) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 13690830920) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311429) (lf 1035947767908483116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 9371981935014948159574) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 7969741119849947774998) (lf 3342673) (lf 3342673))) (node (node (lf 1026913085091496068) (lf 92361929850908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724082885) (lf 1117018059967332404) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 7674521149379438624776) (lf 69826572574827) (lf 69826572574827)) (node (lf 1138740) (lf 7305703374689027883040) (lf 1138740) (lf 1138740)))) (node (node (node (lf 79174032212100) (lf 123154362794056) (lf 7969885246033140170794) (lf 79174032212100)) (node (lf 11745452199) (lf 1117010363385823260) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 1053954470104891464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 14227767340) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672799) (lf 9371900844932887904296) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034775) (lf 9150611993433217990732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7010483405318030360596) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 128656551526476) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1035927976698888244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 8634112174264247173210) (lf 16577847527) (lf 16577847527)) (node (lf 3539301) (lf 7674737329858134196246) (lf 3539301) (lf 3539301))) (node (node (lf 127005338443943) (lf 119852807585820) (lf 127005338443943) (lf 127005338443943)) (node (lf 6375989319) (lf 1026920777310076982) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 7674584199774221926408) (lf 140203907735759) (lf 140203907735759)) (node (lf 15033524320) (lf 7453232293481722200100) (lf 15033524320) (lf 15033524320)))))) (node (node (node (node (node (lf 548869) (lf 16107233392) (lf 7453250307880231714852) (lf 548869)) (node (lf 8486285992611741450374) (lf 100059182432284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730831) (lf 8043699250522946633782) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 7305658325498614562824) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 221195) (lf 136348770959432) (lf 8781559999676346351658) (lf 221195)) (node (lf 16040583343) (lf 1080983764853276700) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 1035944469373550664) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114775790) (lf 7305604284502109274124) (lf 17114775790) (lf 17114775790))) (node (node (lf 1543675923) (lf 15435874348) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 8855446054063609479208) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701903) (lf 9150666036628746534988) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 8781370836397368541204) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 123151745237044) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 8486529217773582450784) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 7969930271034297679894) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 131950724382748) (lf 7969876235535350530084) (lf 1204363)) (node (lf 97318121824421) (lf 981884780365135900) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553310987325458780586000) (lf 8265123229802647207990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194289) (lf 7305766411889671651336) (lf 16175194289) (lf 16175194289))) (node (node (lf 112159649513604) (lf 1035947767908483079) (lf 7453367415764194721854) (lf 112159649513604)) (node (lf 16174686353) (lf 1117021358502264860) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 1144034160575987784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 7969732107153134878732) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 16107044916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033746499) (lf 139646432870444) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 8855446078252865290324) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 7305793440084505690132) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 1008918473160097844) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175112361) (lf 9372063008604333998182) (lf 16175112361) (lf 16175112361)) (node (lf 3473779) (lf 738675007592628250) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 116557561364524) (lf 855775194974240806) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 126450682888220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898653840) (lf 117653516124218) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023543) (lf 936823495592640520) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 15033171996) (lf 936857580453101638) (lf 1433739)) (node (lf 105015642841239) (lf 1008898681950601256) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 1144050653250650184) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 7674737324360576057356) (lf 3227925) (lf 3227925))) (node (node (lf 963857191810515078) (lf 589882) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 46734412161093) (lf 954875276826345516) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 9371927891819419615318) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 8781343815899115896854) (lf 3424585) (lf 3424585))) (node (node (lf 55528357437477) (lf 139653278580836) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 1144031961552699444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 6051198663690790535176) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506559) (lf 7969903251635556663322) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 972868785286086694) (lf 1368199)) (node (lf 7449485359) (lf 1026937269984591900) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1117018059967332410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783959) (lf 7674512144379207122956) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (node (lf 171527438237736) (lf 7822338313941447966760) (lf 171527438237736) (lf 171527438237736)) (node (lf 794715) (lf 8634058123372137234508) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 6272586620770541846548) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 15301640264) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276495052932) (lf 1117018059967332396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 9372062999808240975958) (lf 15369543845) (lf 15369543845)) (node (lf 3178845) (lf 7453340372176197894166) (lf 3178845) (lf 3178845))) (node (node (lf 56628540153895) (lf 981877083783626780) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 1117024657037197364) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438324327) (lf 7674539163777948139528) (lf 69826438324327) (lf 69826438324327)) (node (lf 1138760) (lf 7674737335355692335136) (lf 1138760) (lf 1138760))))) (node (node (node (node (lf 286739) (lf 9328492572) (lf 7010555471708161441828) (lf 286739)) (node (lf 1384489) (lf 116553870114844) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 8043735279319965663286) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 747672311242735624) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 981896878281670732) (lf 7674728336952530599984) (lf 1269899)) (node (lf 62125695672361) (lf 1035951066443415580) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 1144030862041055304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243271870) (lf 6125039685380314759180) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403094675) (lf 17046683692) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 9371981909726180720680) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451359) (lf 8412679184486756958292) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 7305649324896429572116) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 128657088397396) (lf 12819112095) (lf 12819112095)) (node (lf 1035945575865442438) (lf 112155286896692) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 9150639026026098540640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260783) (lf 8781623039076013375510) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597587) (lf 92368305225768) (lf 7969885242734605287460) (lf 1597587)) (node (lf 11342766217) (lf 1053942375476805660) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573325) (lf 8412724203990356328502) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7453367386077380771848) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 1117015862219309152) (lf 7674755366246876266558) (lf 647185)) (node (lf 3959873587) (lf 1144050653250650140) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1053967664244621384) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 14228299922) (lf 12214403126) (lf 14228299922) (lf 14228299922)) (node (lf 13624713411) (lf 1008906378532012076) (lf 13624713411) (lf 13624713411)) (node (lf 15101264032) (lf 9150611997831264501844) (lf 15101264032) (lf 15101264032)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1144026463994478644) (lf 58829979623499) (lf 58829979623499)) (node (lf 131956832239784) (lf 5460866824533992112136) (lf 131956832239784) (lf 131956832239784)) (node (lf 3424633) (lf 7010528444612839030810) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 126453166161964) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 128654337392778) (lf 963882476215304220) (lf 128654337392778) (lf 128654337392778)) (node (lf 5704933443) (lf 981896874993221690) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 1071931485487611912) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 16107044892) (lf 1071965570348073030) (lf 1695879)) (node (lf 135802505322647) (lf 7527091329569755938856) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007638) (lf 8486457149184428113996) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293463) (lf 909804096851623948) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 14630469690) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1008922871206674476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 9150593984532266614870) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478159274122) (lf 1080983764853276724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857656139978) (lf 7453151213295266594824) (lf 130857656139978) (lf 130857656139978)) (node (lf 11275395112) (lf 6125057710773940551712) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 9740061023700435124228) (lf 1080963975456096310) (lf 855777393997496362) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1117009263874179100) (lf 4228243495) (lf 4228243495)) (node (lf 5704818709) (lf 1144050653250650170) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 5682272791614206427148) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 131952670539816) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 7896161319033439420456) (lf 32439015923739) (lf 32439015923739)) (node (lf 794709) (lf 8486511192379956658252) (lf 794709) (lf 794709)) (node (lf 3227943) (lf 7453178241490100633620) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 17046683720) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 1144040757645852716) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 8855446081551400173658) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 7305793441184017317910) (lf 3490145) (lf 3490145))) (node (node (lf 88859811120682653817520134) (lf 1116985074618007580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 963870381587251254) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 7453205256490795139080) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 14362402902) (lf 909815091967901728) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1106053) (lf 9060286492) (lf 7674638258362913259556) (lf 1106053)) (node (lf 3288670247) (lf 125351036878876) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434569) (lf 8634031089679745056822) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 7674611221371986198536) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 42334217805837) (lf 1008922871206674443) (lf 7969885249331675054128) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 1144037459110920220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 1035945568885194824) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 13690830900) (lf 12013723795) (lf 12013723795)) (node (lf 1564849) (lf 4832264236) (lf 1564849) (lf 1564849)) (node (lf 105785658228184424395685918) (lf 9371909876321398472788) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 125351037042740) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 9371981942711529554020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 6272613645666841002010) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 963862688294420520) (lf 1071946878650400804) (lf 872488965)) (node (lf 11879653513) (lf 119852807700508) (lf 11879653513) (lf 11879653513)) (node (lf 123709085556881) (lf 8634112154473037873206) (lf 123709085556881) (lf 123709085556881)) (node (lf 1666396739890462770) (lf 8781532959386884407304) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 426012) (lf 7969885260326791331908) (lf 647215)) (node (lf 3557072917) (lf 1008898681950535720) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1080990361923141704) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 7453277316283856453644) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 119858981978166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1080963973643681836) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 8855491114249139077204) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 7674755343157132083220) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1035944469373550644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 7453340374375221149722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 9060286516) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 26941055082509) (lf 1035940071326973980) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 963886874261880890) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 11274715176) (lf 1071975465952723032) (lf 7600842271574581133446)) (node (lf 1107989974220161174) (lf 1053934678895444008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107521051) (lf 9371900864724097204300) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 15704342586) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 1080981565829988396) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542276) (lf 8634112172065223917654) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178833) (lf 738672808569372694) (lf 3178833) (lf 3178833))) (node (node (lf 92370051022980) (lf 136355548954736) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388921869) (lf 1080987063388209204) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 8781316786604770230280) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 360459) (lf 7453232291282698944544) (lf 360459) (lf 360459)))) (node (node (node (lf 9740205152083120300038) (lf 116557561364552) (lf 8781532978078582079530) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 1035945568885194780) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1008918473160097864) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 7231799293808627335180) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805715081) (lf 12214255660) (lf 10805715081) (lf 10805715081)) (node (lf 1414162721943142426) (lf 8486457129393218813992) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696349) (lf 9371954907919625748556) (lf 696349) (lf 696349)) (node (lf 3522857) (lf 6051252713483388846100) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 123158993305676) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 100059450884148) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911075) (lf 8855464095949909688410) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 882787996645490710) (lf 3424613) (lf 3424613))) (node (node (lf 100616656707747) (lf 4832198684) (lf 100616656707747) (lf 100616656707747)) (node (lf 5302214727) (lf 954863182198407222) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 7231862342004387381256) (lf 132507192090831) (lf 132507192090831)) (node (lf 15033171975) (lf 6494001601647080685604) (lf 15033171975) (lf 15033171975))))) (node (node (node (node (lf 1597573) (lf 117657073008668) (lf 855774095462613028) (lf 1597573)) (node (lf 26940786647049) (lf 139646432870428) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 8265105215404137693238) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713616) (lf 7674638242969750470664) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112709673787525) (lf 1117009265149542484) (lf 8781560002974881234992) (lf 112709673787525)) (node (lf 16174686383) (lf 1144039658134208540) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 1144031961552699464) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 7231862344203410636812) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 15033172020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12752126112) (lf 123151745187884) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018385) (lf 8855419056655101018196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 7969759133148945661972) (lf 3359035) (lf 3359035))) (node (node (lf 1297089471455674384) (lf 128657222615126) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933703852101) (lf 139646433034292) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081639) (lf 9372026978707803340900) (lf 16712081639) (lf 16712081639)) (node (lf 3482023) (lf 7453205266386399789082) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 1053934681110429736) (lf 7969786164642314584102) (lf 1409392645)) (node (lf 58827831877675) (lf 116553870278684) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 9372026953419035902006) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 13690830876) (lf 936856480941473860) (lf 1302673)) (node (lf 4228309015) (lf 819747494782468136) (lf 4228309015) (lf 4228309015)) (node (lf 66526426865737) (lf 1117021358502264904) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 7453367388276404027404) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 128655075131446) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 126450682888236) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 8412697199984778100822) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 8781623037976501747732) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 1008923970718318644) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 7674476113383164837896) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 7674737332057157451802) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 100064618414134) (lf 909818390502785062) (lf 319495)) (node (lf 1433647) (lf 1144026463994478620) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1117010363385823290) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 112161460944936) (lf 3288473613) (lf 3288473613)) (node (lf 3691421737) (lf 981877083783888936) (lf 3691421737) (lf 3691421737)) (node (lf 14698561690) (lf 8855401037858544992332) (lf 14698561690) (lf 14698561690)) (node (lf 3211553) (lf 675621314274443284) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 14227767368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 1117012562409111596) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 8855491115348650704982) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359063) (lf 747680007824130070) (lf 3359063) (lf 3359063))) (node (node (lf 125355399856260) (lf 92362466721820) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1053968763756265524) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 7969669054559328321544) (lf 69826572574823) (lf 69826572574823)) (node (lf 12214919222) (lf 7453277327278972731424) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 756683911430455428) (lf 126452897726536) (lf 8781541985277836836906) (lf 756683911430455428)) (node (lf 12819226795) (lf 1008926169741606940) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 1080976068271767624) (lf 117112082825364) (lf 117112082825364)) (node (lf 1720444884563640414) (lf 6125012663782550487052) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14027071633) (lf 14362001452) (lf 14027071633) (lf 14027071633)) (node (lf 11732412989545260630046) (lf 8265123222106065813544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701915) (lf 8855473095452583051340) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 7231844334202947633172) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 131955086458956) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 1080963973643681844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 9150621008329054142554) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 7969885235038023893014) (lf 3359079) (lf 3359079))) (node (node (lf 127005875314855) (lf 123151745122332) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449731143) (lf 1080963973643829302) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 7969732104954111623176) (lf 140203907735727) (lf 140203907735727)) (node (lf 15301927012) (lf 7674593222366639472676) (lf 15301927012) (lf 15301927012)))))))
set_option maxRecDepth 524288 in
private def p32258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c921525981da0fcc05c46bf8d7e02e2901c05f2405495e080840501ad01f6032807ca4ab187421452538e761a8a928c0ff01ad47a603391e8a49f11dc096524da3e6067a925c327243d46668cc80b8a49309a48af5247820249126c0cd8106e6329a3a7c7b90e9d4916048827501ad0f2e04983caa4870af40f9524181fa069291fc1530f99466e05c919b027148f61658314a47703cc91c43cf81260f3a91cc06704ee035a8e3c077238e067a919c181010e48ca91bc2bd22bd48d61619170a467042c16191c2a463091c0078158a45f176c660522d806e0272915c51b0a2d48a68e286fca44b0fbc02d83272449489e02d922587360df235ec6bd0171488e3ab8428a2cf459c05c46bd8d7a471403951e380b600ec0d591e3048d1b0e36180b8a443016c09c521f8b720eda87fc52321fd1a6602d8698a43b0944149521b8d7202e28b0d16103d9482e90580b88f471eec3d18636a433016c10a803b00dd485e17682fea42b4714385521381c608641319170a423148c216520f82ea48328b8c05b234e1db437981eb001e00148b851a780b61aac36791a6a33346640f8520d8cfa0c0a905c6bf0e571e4439552098c560aa2903c523240b02e48bad175033d480e085817f01120bb416181590daf47dc8cf86d6a4031db438047378f521cda3a1c72f0e8547fe0d881d68d771aec05c50ff817210b487f86b8a3fb471c0cd51fb80aa06bc0eb51f9a38a1aca8fbc10b026d09061768240a29f019c8a751f581120902390c7bb0e4147ce8cf86e0a3e31e4437f51ef848647b604c91eb8e021db435b51e98b0e0e3a8f3c08d01e646da34ec69d0eb947964c781231199478e38080150eda1a6a8f0c2770409453e13b914e8f5f1ec43d747c78d8202e23b2c7650ee21f1a88cc6f922320a4a341c6530a061a0a8efc193062947760779106a3b70abc17d82f2a3b303c48c847bd8f7e1ef48a051d7880e035a8eac0490101474e0778aa4a2af02fc0629156a2ff02e48bf86faa3a31edc37c51cf809644828e6c1ad0ada07ca8e5c0b92332457a8e4c7a90ddd471e37091c58f521a9a8e0c05f043247028e1c05d0172466c09e471f8f7e1c7a8e0c03900dd46fe3dc86b0a37b438c3b951bb8ab245ae31b916b0ee546e607a91b780a202828dac7b90df546668cc86eea35f017c8d7519382ee05ac05c809b0d721edc3574aa5811a011c0504a03940628640e58a988d3f1774552469d81721a7c36146938dd61bcc349869d0d461d048c9473d8d7a02e234cc0b90d721af434986990d461cf48c9d19300e546ce3d4873ca3631bcc3b68740a35f06b40f651ad864e122c1c151ab809244228d4c10b232d1b2e02e80e5044602e435c86bd0d261a6435186cb234f01bc0018136a203012c88051a581320a4c35887098f721c228d1c0930806035a8d0d19b0171465e8cb80b8a33f1ea4365519d91de1774479519b8d9646663d486bca32f1afc8cad10f026d1c3634e870ca327001c1be5191811a455a8c7c7190d931edc364518d80ba00ec071915980de02e48ac86a2a3171e4436c516da2da1baa8c4c17f026d461e3db86eaa30b018c03d51838f721b5239dc7b70e75460605c86d522ff1ee435d517d811209840749178a2cf459c360517b80be085c0f5819b0dd61edc36e5179833645de05c9175a2b21b720b1c08f02c545ce08681448d9b1b343c886f0a2e304dc037916f8d9245b63db86a28d8b1ee4362516b8f7e1e820f0c09103c145a6023807ca2cf07ac8b2c69d0de5458e3e087898f761e228b0c6f301721a7436041e184fe09320ecc1d9003a07828afc1ad03d54576149915b81721c1c8acc7b70d71455e02780a0a2ab02fc8a9c0c1062945460338283229f06bc102408180c602023cec067050606bc10346a18d421e728a6c6490d0243968728674a297007c01881d6a293103c1f14167811e059a8a3c4c50cf145160dc81bb0c89450e3258674a283192434147118f761c4289fc65706e6123289ec6630cf144ee0d98032a273177c1b990c88f4b1e9431b5137887218b289ac65d0d111d7e3df875ea26744bc32247138f621c4a898c2a7053e035a897c02d005e154a896c27f049144ae13e824aa2530d641f14735869e005439a87b70d21449e1e083e2888f19fc30f87bd0f7e1e5a21ec43d0186111a892c01b005e0d8a761cec304ae4242891c1b10491448603182350101447e088812aa1f70cd487d511d8126102419a83cea237043409551198f6e1c1a392c7b70e49445e06180d303494456034838b0cd60e22889c0f700f9444639f910f8f221b32886c0690812160e1c585790b0619120dac0c9019e00ca0d9c1b3036a1912251c66b094601a4204838aa21701a420483889e7b3cf476f84851e6510ae1f7842aa21303dc883c06300f91da63db8768a20b197433c51038b6a16bc118c65f0cf101fe03180f9046201fa880c063046a01fa87fc7b70ead43f613d8616a1f7024c20483c6895312a431d84a2a1f31294251866b21ed43c6049832f21e143de20290f580d20cb41c550f380c603ec03e50f187ba100c1e350ef880a0e22876c281049943ae0db8248a1d31eb43bac7bb0ee9439e2c990dea1cb1eac871c7bf0f79438622c845b0065437e0db827d0419437625a841b21b1436e86d8bf90982307a86dc4b709722fea86cc373074d) (ReplayFast.packedGroup 6 0x17c0f941ed80be07b20f8c05f03e104f602e813c8273017409c413b80ba04ea09bc05d026d0ec604583b0876b022c1da409b810a026a123c089048d0ede04583b6848b0224122407b80ca01ea3c1c7b10f491dde3d887828ec71ec43b147478f621d1a3b8c7b10eed1c0e3dd8702802b1ea400a46e98f521ba2363c7a90d8d1d363db921a8d231edc34847318f6e1d3238bc7310e2d1c1639887048def1cc437b476f8ee21dba3a5c7710e950cae3cf832a8f0b1e7c3c6477f8f3e1e123a4c79f0e911de63cf87788d2f1efc34b476d8f7e1e1a3b5c7bf0efd1cbe39787948ebb1cbc3ae47678eda1e4a399c7910ed51c763c8871c8dc71e4437146958f721a52373c7b90dcd18de3d386368d2f1e8431b44fb8ece13ea195c7330655005634b80148d2b1a5400a46918d220052358c0e300b61ac28afc2ed030209ac17f514780be4922896c10b00ba4622895c177238d03be07780472309448e20291e8a23f019c8f051138cc2451a885c091225543be048912ca1d7015488f50e78122448a86fc06921dd0f1e04983c6814f02340534ecd80ce439a102c06704090f2604983c8879b024c1e6420d80ce0832104c0670411081e03382068417019c105424981220922125c09104950936048824c8e030244875424f8122093a1c5c069071505160328144829701940a5414d80ca0532041c0630105028e04680a2814b0234052414980ca05220a3c065028d0586047816082cb023c0b2438d80d20e321c7c069071d0e2603483888db30cd488546c181f6440235cc04d2211105603390de81730a1c8eb409d813a02e420a90428d3703a40bb9236882b0c7c83681ad1f6e021c844826322e63c949188ebd01be094c01f816f23dd0dd6078806522d102e604e8375237249ec13280b9082a3eac6f28e891f623e7c10c808504a606b412186c1223110560c0841500be1a6c70a8eaf1fb2039410c803702d61ac68fe806e8d37021c13282ed035a091c34d821922251a9e76684991d891a6e1328def0e0236f220ac08704ca40e47048fd71d560bb4072816b006e094c34d40b98db23ec475791731e3a05bc81c8e150432039402f8181010e00e413291c10d461a9435387b70f721ea435c86b10e1602e404d829907a20fb430d841524e6420236cc26501121b647d58de51d1206b4072821904a61bca36cc08922e609940c082ed0db206b412386fd0f52457a93ecdcf02de36f236cc0891d563c64129810902de091436c8158a2e706340329172a4f73ed481e86efa0d2021c176826f035a1bba8e3c087021205a40ac45278a4e0e948e352798a9e00ca91bc16923fa47028dcd237063d1bbe12386fd0f521bba37cc17b043203940d6805f0112099404691c10d461a9c3db87a90d721be4370870b0172090c0cf829904a210647d291b91f8949d60b492718daa066a8afc2650ddf1bbc02f82bd24ce457a92cc0e5238148de04e9231831a482e032814501e2482a90bc0f10141482e00d80a1811a02828f9c065031a051237dc26f010e06b417682470df61ee43938181057a485a1bac09d06ea0c7a380c0df04a605ac38051ed820a043436d9195a32a05ac0b48e64a32b3a640b78f028e03022417682470e021db435b86db0006026288cc2650e11444e37e87a90dde017c13292368e1303a414946f3a232090a375c2bd24e11b6e044818105da49d40ac46d781ee2a9236ac0890dc61b7c3c887b90dfe1b5491846c18e121bea1bac065031a051400d83748d3747b4122437580ca444a04ec6d7013a410c8448fb720da3d9c085817f04c6017c160821722be4654378409d813a3ed481e90691eca021c0c082ed04de06b41619278813b09948e986db24163ec47b18eaf010e060408582c301be027480383751fb205ac0c091f723e6066a1bac04b2211027606f805f00c606a41088257008207ac37986eb0eda1edc360869b0d6e1b3c38380b9002a027409e829706420dd420a848320f243bc840520b84ca02240d6920b24b23d0a905c1ad0112017c13282c324f60b0c0d6808900be0994176920b048d49ee74482530486482e90586fc8db7099481c8fab1eb23aac044818105da042c12982450e021db436d815902d605bc7eb926fa3563c62931c23503ad482e3d486ef2415496617682470dfa1ea4377805f04ca4994905c21722bd47de0c0805f058647da36bc6d724de3eda8dbc031005e077c8948132a2eb49642919174a0bf0084017838a8daf498c81e90391c123eac7ac92650a111436044808d048e06ac8db8ffc8a13042c0c080e500b60bb404482650dae057c82f8509238604f428686cf0e5a0c12284c50b0a12482c18246d780b61b5a93bd1d91e31498e932826f24ee37947da8f4301ca0864931527784de021c0c0927705da06b493cc2470df61ee43939216a4ef49dc834439180d20e4293bc26f03023d8c70a9171843245c293ac6d9048d47c622e84e28db347c436c527381fe1102396c76d0e5945c60729170a4e309bc02f8181242e49a48af5267842e499a937d043211238a47b3826301ca0864936c17f24d70b048b852698dde1ea4394526784363872932c2bd057e3d62931c18522e11d56397875480f7012403d46d38f6e1b4a03fc04b00fd49860c680d6a4bf06bc0ed517fa2fe091a876c09121d9497602690f2a4b7095c06f915ca487)) (q (ReplayFast.packedGroup 6 0xe9403b525780e6001c1bd524f87e64272924c48b0279488e06b8287213d482e3a69222a3fb0a1c30b4fed805a077a227c5d50a8a15440ef41cf810a085c0e74379865a0e420e7c085035a09840e780e506f2113c74c8253006e47f2353c06f00ee00dc9148ecb021a0e941cd86a7028d14461f98ece889f0c6404e4379a416073c0728085013a47747e983790df23d2c0ca844f01ea3fac0868051028a0aec8a391650d5601bc03b803d074a3f8c9278fec889f47747e9805101410de690581cf23ba3f4c02880e5010a06b402f826101120274781810924b200e435186a50d56461c8e887690d221b1438681eb235e091c29f82bb0cb20bbc9248127089e1be43d182991e961e040ca80a1018203d418a8feb0cf618742b784e909de0fc41bc85111fdd492e0a2802d03be075c2d485630baa274a924c15101421d3407a92379fd60fcc7f7520b839e0214905809ca46306cc0ef5227a38a01ca908c40d21e9482e8c991dd031e06b413091d924623c4492c86a3230e07ac15d920aa3bb039413082512421073e04281ad011247740e78e9904a6037c37941cfa44e036406f8dbd22023a8c0e791ab1cc9489e0d68089244e36f412986f2a4671c9c37e52318df23d540e78edca45b1bc438e82e6a44f03dc8809226a4531be473c5227835a486e04490890de6094c75151dda436013c8ec91dd1bdd486e90d91d31bdd488637c8f4aa437474c6e781cf232637ea37cc2c10d6f451c366912c810b021435b86f8a3d7159c1b346b7843a473c7fe40858d6e3f5c07491eb1c12021402d80e902ee098404490891ffa014482e8f19243600f482680a101ea416c8298077243f1a8c35486ab0e9a1b8c386819f08320a6290dc05b01d20984044806f0d461aa4355874d0dc61c34050819f053203d420c905aa0bb05dc0b480390d610f862b381d881470f840515053874a0e6c82e9053242711dc2b3832d06cd48460d5803b23fb090c914806ea3d71adc7eb80e923a60216755816b04a609840448085000a1bca8f4c041035602648f58242a113022412890888d6f098435b8eab04a6037c8f486f9041e03dc8f18f1902de00fc04c86af23a2090c0d58ffd23df012c8c251e99d56037c129826123d23c640b7803f010947a675591ab1c1200dc06f825304c20a4c38591b9a38a01ba844c1ab0de51be61118e0886630ccc19886448ddf01bc8b7912c8d6f474c70482230d6e464c7fe46b7839e49da122c6670d0d073e1308251008a05760d582b70486073c37486fc813b027412286ef0df242247da90691d6e09ac1768181035a091c37f920123161adc8f48fdf02d603740ae86db000646e28f4d089035a471c790826b05da0aec12386fd239207ac107926723c703dc0249184a38f05bc16d46f98df20c7a8d6c2630422037c020825701091be61228217013a091437c8fb10dde3abc06f82bb235a385401b91c723c34594355806ea39b03fc21f51c7a0da3abc1698e1504c60aec0f5800f0352401c8e391a5831a05bc78e810d2349471e01b80df030201bc35186a50da646fc8e0c15b237313ac04d51ad81ee46b48809006a35b037c13181a904ae07ac8c3870705251be612282630dde027415d81ad0df23a2412991ad04851be60d682630df246b637e91c9042e07aa393d1c9228d1be6123824305da094c75e46ef848a474c37c90890dde3ed237cd1d3048a027437c8fb11c2a1c9c7ec869b235a3c728dbc0f5014146b615d87911ec6086413191b703d606a48d651b785761e447b180e522ca1aac90c91ada35a401a393c2bb0e4e06a48d8d0072327014490b47278432098c0f591650d56039410c806f006a485a37cc24504c6474c04e82bb035a464c37c8e291f6e3f8410c87910d36451c7b38f250dda46d41218251235a407237cc1ad04c60aec37c82191bca0bb48af8247236a1c9a37cc1ad04c60aec8a386ed236a091c12182ed04a237947cf8fa50df21e447778f43235b04348ab91a5a1d646660a3866f05a9464e15d91931c5208648a391650d56476492c8f24a3270aec93381ad04c6451c3769165236a1aac12382ed1bca476492c8eee9eb3469412342db82121b6a169c2d30c7a0b6a284d1b106f9091604e82bb1f56410c81c903d05da09ac2848eab04a6091437f872b22bd14267d59043030240e413582ed207a027415d808d23a6382407285091eb201948d68fd705fe46643938f19236a013c0868247034e06ac0198ffd0a1a029c07a9192a35b3eac0c082ed01e209ac28691a58dfe1cac17f517581da45d28ccc17724e945ee074917a8a4f016c29346f384c21bca8c9c01f236d021604291a4a31b021492d516180be45828c4c05f233145a606e91928b0701a42c1510d8092441a3dfc08923c51a4e03086928f7705e48c644a3894612923dcc33522191b6e13586da8483022412047b787e648423d8c26505311ea6045921e8f4f022c92547a584de48ca3d0c06123991e7e1fc91ac8f2b01a492b479382f248823c8c17924251e361f892268f0f0214916407380b601ca037c05b00dd01d602d807480e3016c038407780b601da0acc08702b107ae02f81ea84870224121415b810e056a0afc08702bd0dfe030837e86fb01841be4099810a02621d9c08b07650dee030837a870701841c1438180c20e020aec08702b907be02f81ee83e7) (ReplayFast.packedGroup 6 0x1bfa37dc6fb1e4a01248f1820f0df2446c7b34f199dba478c1079265228d3aae37f8dcf0d8f1cac3634e1d835a09a412186fd2392083c704c2bd228d1ba603292608337066c07046df830205dc7f0419b808e09a40d6819b1d7a0dd61768181057a3d620cdd1e723a637ec71482130dd503860238fab20720dd470480e11d561ba47b2819b1fad104604d823d89e206720cdc1771c3a09e406d803700b6021c358819b041e1b8436f86e3044247148df91831ffa01c404c809b08221afc136823d20c244ac3138f1905523c84080905a88230f441f6841120b6040431584409ecb011c18d86e89c3b05ac18d8fd68dd30dd470480e11d56036c81c8fab208609ac17686e90f7e38747eb4f2180aa0e84829904c8f7f0c7402346e981c23eac755804702d60c747eb46c7a2be0aec8b992648a1b18ac22240e186ea3824070804723ce08847fe40e1808e0dd47048fab0a1a3f5c36386e900760382374c1770d610566176826b0da647440ac800f048d1b1e079816923223c620acc2ed03020562286c04706ea40e47d586c71c12479c7fe803b01e609ac176850d0dfa471403a92770a1a1bf4374803b0356042415b87bf03a20d04050805320993b4613582ed1c391b1e18d904286eb3eac81c83751fae474c75580470d8e03740b581770d6b010412a80990d6a1b8c0cd4eb7a4ca457a70ec17724e12a96191837a86eb011c18d837482bb00fc0ae46f38bee035a1bad0391f56011c82191d31d560dd4363c07f1ff90dd60d591c724dd03868f38ffc813b1cbc37a4047808e3ed4834903d013a038470e92670df23d9418c8fdf02ee0dd42278eb686eb038c0bb8195010e09a402f837501ea426482e8f21021a051415d924f23950dd604680e302ee0654032808704d2017c363909306ea1d34351806f00ee49d41cd90988d8f02340718177010e09a402f86f3213249d405c806f213e1a8c363874c8de7038c0bb8195010e09a402f905d249e3c843e3874d021a4594351914700ee0aec1d2814d0932426a05cc19500ca02e21a2c04b0101038602380e11fbe41a41a280d901ba2a9475b46d78ad60e2a363c40121390dd61f683ff24450d1681e8fb51fbe09a48e98eb702d60d148f491212029073e0a3802f07110386023903d01ee0384107821323de4052070c0f7008e41a481e826906ea073c75b80e12132497484680432356441c790804b202a057612a815c86eb011c834903d1f6a03dc13481cf1d6e441c1a2c04900963c8480a816f23d1073e0239069207a3ed437c83751ec9049602282b70249037e8f980858036441a023c085039e085c7d8809d008e3f640bb80df1c2a0d14757844f806e05ac358434580be098c043821701d205dc1a29081025246da1a2d08507e6481a06fcfd91f6205dc074826301be4a047b1819500fa1bcc0b591ad200e0d148bd81a724c50d167d88fd901d2037c9408f6302ee05ac0cd86e10d8e1b7c8df82bb1f623f640b580e9028a04140868f1d007e026c27a812681bf05dc07486c90dba066c0b5807da3a63aba023c085039e085c7d88263068a036407680df01ca42047578e15008e113c03e912d0d9e45940f581a90d82401a1a2c09d010a073c7d886d71da23abc1a2818321093dc61968388868b085c70a803700de1a8c8c3826324da3d8c0c7808700be1d341a2801b028e05147b882bb03e10d1602f8263010e085c70a803700de1a8c3a683ed230e49b47b1818f068a07c42b58f71028e00bc1c8907907fa42127b8c56b07da019470a818f210a0fcc20083fd2102421c83c90f7050e1264839908307461f9c92843459c2a00dc03786a50d8a0aec0a29173020a3c740b78125056e0d148034ed1839e02147d882170dae3b4279cc2cf058e1912195c32b0c6d3b4670a8129242d390e2a285d4868b0aec170924a8253021c02f8035009e0144029806f1e3a401c83986a5021206a415b86c50dce1a54094834503a11b5e0e78fb10dae3abc88486f3806a01240258f1d200e04240b78257056e026409286b38d8e1aca2f0c2c1225a1b340f8444f808e03dc160807d80fa3d8a0e7c085035a073c12980df0112085c37941cf810a073c744844f0bc21a6e0be8fc88bc303a410b90891f4a014404491d31bca1784777919101ea3f1490f852700de01dc7e3803d07363ee49098fbc8bc303a4131805f24b21a8c35486ab0e9a1b8c38680a1033e0a6407a84191f89113e0e78e891f3e021410b86d71bca47748c98fa4839f021404e81cf1c86085c0d680e9243605dc2f08dbd0d36399402a816d089d178610b9229035a03a490d8177032e012c227911b2329113e10b81ad01d2486c131805f22fa066c1f686e10dca472438691af053215ac30d85e11da20a1c22786129c87073c04291d31c8608640bb80e923ba3ce40279285232202fc07a8f830a4e487c8ba806f00ee00f41cd8f71021a43440a3849921853dc67aa8f711ef6484c7c24f83a2363e0a942c2190df1487e074808904c6017c90f4f39843247740bb869b1e22014405080f51e6e3ce48bac08904c6017c8ba4e4381d2085c8448dfb00a202240bb826300be028407a8e4122ea390a941d22d228d4a06160912ca3d309548f4527f855a0bc293dc61b0b5d02167d58085207149d607a8035007a028c846527380620d9292bc74d0d861a8c3a19256a4b7))) (q (q (ReplayFast.packedGroup 6 0x191203dc74306f5011e044826b05da45fa00ac04701c20494056801500f6385407180db1fb23abc8ec91b1063608540d48f1d20da0adc15e922d03d501ee00a81250f7e3f6406e807c802b0494023807b01c6005418e8f9e802b049403d80db01c602b40708047002a028c74c40a98436451a051c0a306363af2051c21b02b1005609280d92322049403d80e1008e005410d8279011a039c07181ad015202b406c805f06363c0c7f58109007248840ca80b90f2a3fc47f2856d235e1bb434a83231fc6014c0514015824a01ec07380e301c206b405480ad00be011c3df8fe11e063fac17681090072091c37e91c5239200548f383211fa6085403a91af06de15ac7f28151880a0e2a03dc12501c2011c03d8de502a23edc8e98e8901ba1bea0a8c15123a63a2406e8f9f23c601fc7d282551c390546777807f1f4a0af415b8213250501ee023831700f504a622a847881df08dc8c2407b824a0384077815102ba04a403d8dbd01ba37ba0aec0ef01c206b409280ad02ba013c06c910680f706b405680d905da091c37e86ff23921cac704820f00f63ada0a8c0ef008e03840d68125015a05440aec3751c51054611b91e282533af406e8fe081df03840d68047024a02b4077812923a601fc0ae815102121b6c109901c82bb05647928ebd02ba40720acc1ad02b104a671482db1b9d03be09480ef232a479c0a88169033505461098f1081df04a410781ad0d8e03bc6de8ebd0102084c025815081df083c8f380ef042637ea094c23d035a0564094423d847a1b1c8e986eb1d7908f60d68e2902b30bb415e9233048d04a679281691fc104960708047024a3ec4173815904360da40948eaf006e01bc35286a9237e1b8c04d831b1fb205dc11e43778bfa1a1a1b4cfb102523abc0b5831b1fb104a610d8fb101e604a4050415985ce04947d880e1008e41b4137818104360af493683431ec6401c0ac826f04360af41a190070302042401c806f0d461a9436991bf23ce3abc0b791c082b33c740ac8eaf006e01bc35186a50da6461c8df81eb001e47040b58fd9234a45ca0acc26f04360af40ac8343835248648b681ea85cf011c18b82e685df10341c542e7808e049470a80e105ce084c17742e7824a3854023812501c241b417782bd04de06a40f586f10e3a03e417382b7221a3c72177c07f200d05668f39006824b03840238159024a0bbc1a18e8904360c6c7cf869b006e05cc358434384360bbc1a1831b0d363e7a1a1c0f3011a09e41a182690112017c8c3874d228e0fb4160832b1e850bbe177831b030605dc7f742ef84360bbc134808900be0c6c1b480bf02020ddc01b80391d9639943538ecf0d460fcc3a6437784d2022402f806f0d461d3491b844f0a223b2a1b4c27904d20ddc3519187228e0aec1b4819500be02243a683ed06560f86013814486d309a4914844f06d10dde0378377007a00dc75f823307c10dde90c806f006e3a8a177c31b043609e404680f304d2017c04482ef0d461d341f6832b0d920da41b8905d0d5d0dc6079919086d349b47a5432b80ca065406b42ef843603cc177412582b2049402380e106563edc10d8e89006e01bc35191871c110d0e351921923ce3e92195cfb7043603cc15e914722ca1aac177c06f006a02820cec6670d1504960ac80e104d2022402f8047024a03cc07e81010dbe067475e90af006e086c03786a30e9a0fcc858419d8dbe09a40d682ed048e086c1b8412582b2038410d812482ab1ab43ae842c82a33a8c8e38f10824b05640708269035a022402f80471cf206740c086df024a3af401b806f0d461a948c391d1237e1b148a3824704860aec0a8815504aa45cc04d8691203a3c941e88321024e11a41a190a700b2159c1b4412583021b7c13481ad23b23c94084803900de1a8c35291d10d8a091c0a88125232640720cec04701c2056473c8269035a022402f837706e2091c17682ef1d7a00dc03786a30d4a1aa48c3874d237e1b143719147235e0fb415d865906563c948b98fe102d6026c0ce83d10a36104c857862b08850cae369832a86e309a4044805f0dfa46d48e291c90d7601bc03b91af07da00f401b83710ad63afc87a8ec486ef011c07081591cf20ddc2298fe120ba46447924453811a0194134808900be06348ec8f25007201bc351874d07da035c13d90b3080242c21bbc269035a022402f82ed048e1bf48da91e7238a472435d921900de01dc8d783ed007a0dc42b5902321ea40aa195c10902de1a440ad809b024e14fc1bb845306860caa73cc269035a3b447b382ed048e1bf48e2921900de3d5401b8e789da309a49364e79a3ce39e20acc047062e0562755c2c1026d1bee18d8f9e8dab00648c246afa5023b72208c5f50ba5066e1098fd282b3038402381591f6e379413481ad23a63a2403f8fa504aa084c12182bd246505660708269035a011c0cd86fb0dbe3aac7688e291bde0bb436d81590daa000c35784109da309a48f48f2104d247a403f8ed11fa53aae04a8269035a05ac8ca8def1fc2012417682470dfa467c8fb8f4b23da04aa37dc269035a1b1c37d8e2905da471c75582468df709a48f486fb1e4301fc80e4f1984f6189c15446fb84d206b417686db238e480c12381050dfa472478c91f300fe0aec7889147041e478a363c09504d206b40b786fb1c5249f417682470d8e) (ReplayFast.packedGroup 6 0xeb42de489b92422324448c12313151f2e3e587eb02461f6a446c065028e009c06b487b80ce081c01480d690c323dc04b88b88bf717ec42cc6650d0d214e22a88518cde1912427c53b0aad2136334830b0d15212e22e84dd1e4212aa424c3490aad211e22b852b09be066c7774829831e3ef2410c5451c863d0c2e7481587820fa2408c66f0941203e2ee853b06d616f23f4c5db0a7a16f23f1c053014d1f862aa85ae87c31dc43cd40158fc61f8400a8811102a1fa4407867910920f84428480f901e132427b884687c316dc1f080c9018e031432f865d109e186418a88530bce0bec7b682c120911fa63e68815098e0f8406380c5011e20a40a987e90cf219744248315109a208411f88a30a1622c2410c091011e3ea415e8fae8fd3023c046889d012e009c00c84c9025a208429590610fd121260498091210920a674887f4903f197434548119022207c2768828903f3a44455401590220054457881f09c6139c455481f9022005445784ef113d1fc682782c11ee51f667a982c11ff110fe0e3855e802b005421f88150fc20f843ec84e322261fc440f47d98fb2208c277881a8fb310fc40a87e107c2031405d802700321f640d2812d1042054c3fa47f1811e218445047d9902a0f84046802b003241a4424889110f621644468097068e0d8c73b82c11d510056049808f09c210fc3f083e10fb21fd440a8093011e024400a80c50176009c00c84d90fe2069409687cd1043023c046889d1f2e0b047a08ed68fb316dc41087d90fe3444c3f847d98fb208fc06280bb004e00640d2812d1d02139c4114821818a02ec01380191096228488981a5025a208243bc41d0c3d1ff67b582c1208d10fe21f87e107c2205443b87f509fa1ff243bc08f109a48fc3fa486182a621367a282c11f5920560638029040a168c106443f89c610fc42684ef108d10fe42c80c90176024c046802b0032024421f8363102a206c44c888b10ee025c20d8eb11d8208fc1a4889a902b13bc40a48598126023401580192106032405d8093011a1694836481589ee208a263c4c71e212046408881510b213dc430485989c613b44334811a122138c40884ed10b1424e22a86670949424640884f709da3a44449508da1c61a02843c0930122390c046802b0032420a737c5d90d19227673782c11cfd226e44e8e431135421631c85d4a1070d9c1f4508189f213b444750798ef21c52839c4c31d6d403e77b816b1cad3d060b88f409d6b09541288eb49d3b3a74129900ea0b7024c0468efb886a0f9a454c53b0ab1208641088a9047e3a02748c093011e1382740c0911d023a440b5816f1df53a46740808d0122396c0b48e9089c7024c04784e28fdb1f343ee81230fd9138e22b84e29f3300dc03745778aee19127cbc08d011e3e5477281711cfd0f8606283e09dfb08fc17b85bf1dcf1e143914e81811a02440478e811f2e05c47734e93812602442084e839d06416c77e816f1d253a0e7418f9890b30b8442c506d888a0f9a408c2e1102141a6049808f23e14186049808d07cd3ba62fa862c9d073ba40b88e82a0b705a40b58e5e9d3705bc74d505384fa06dc103504da2de04da821c277035e089c1034af595ea2b9c1a48ada891b18bc319848ca07b06f40df8644a073022413087c6a05706bc1148206a0470fec193856d070540760858fb6a02b04d41e7500781160fe43a64ffd84de062439e4ff18a3e145a7f7c6510d013fae0c780d69fcb10341c74fe38c5610142204fe184ea439a3dec7bd0f553f7e29d855c9fb30f5c1e98e609faf18847e9c6a10f65110e221837a9f9303fc0788e668a7f0fc41cd853f07013dd61d283a11ee93f1e2c9820c9f8b16e42f64fbd812209fc06b4fb9820e042c7294fb780ba466a7dac05900653ec63368644848709840d5825104853eae06a80c3040e3e9600e91849f3f187414c4f85832204540a64f2188123c827c1c179234204ea7bdc27704560aa27b3c4410a613d7615f8f5c9ecb14e42ac4f638ae23d663b587729eab14e48dd413588ba137a097c135003604ba7a5c45708f13d0e14090e69e4b13247774f21866a0e2a78ec4790c7619e21b5c5570ee21e2a1b0c361003e0daa788c6610cf13bbe22b847a9dbb192433a4ed1878208f2767c45708fd3b2e22b8ec586b211fa75fc66f09553af633782d69d73115423e4eb788aa11ea757c3c109c53a661ac85689d13043c0b04e79886a14d2714c5dd0b8138762a285ce9c2b0f0426e4dfb8a92151c0194def88ae13726f2c19302c11efe21d85308dfb17fc06b46df8782138436f84dc8df70cfc1f146df8c761a2c36dc19302b11b4e3d7878a8d8f14ec2e146c584fe477a358c05f0e8246cc8b2873d001607b2357c08b07f61d32353c08d01e2035a34dc01b03ad1a562b886378efe18da182c2ed06091a461e583cf065e0faa2c7c0e701b6039475c455186fa14fe92980728a230174245879f222204f2229c54b0b9d0bfe13287c70e5a0bfa227c03d072e0df4221d25300e1104e20990970746422a209c397073a42421bac27b0c52101c309436f822a47ca1b4c191022a0582173c23324110b6e15f813681df03e402680ee847b117426e419b821e05760c5816082b305840b1811d09b9049615480d508810386043805f04de06048b340b98aa249e2051c5890b1e191203ec339066e)) (q (ReplayFast.packedGroup 6 0x1b3c88791650d5207c4056806ea2cf190c16c514f844e453a895c0f5014944661289118a243102c14085cb0c253d164188f44a23706a410981ea913f06b444f4fa180aa04ca74dc4e909ee13d45284e8b9d163a6c7d0510b8cae19343298da6a1cb261c27688c0a1af32d49178cba996b177c2ee8cb4a1ab0d341a58ad8a1a320348a68808a19f06a413781eaa18708cc2b381b103b542ce22b84dea1631924872867ea15f0cb486f50a7928a24ac17089daa13f0c941e983b08d6b02cc056816b0d6942762bf82eea02706dc88544db823a136c0b34f899f120864809509b81ee020a84cc0e300dd28062a783bf0b9d1846308909913e607245005099838a071c50b461193ba27ac0e589de8c1f183c06a86109ec714e47b285df1ec51b9e31c863f045a451413b820683a306a40f581d10dce1bb284bc0530141424e0269106a12303e47b94ed78ada3b5a04cc1710131392e0d48e4aa10705e40748fb6a0cb47d490090389d1705c40b48e8aa0c3061c82cc48b0271026612b8098a08f18fc2e85013842a404a06ec17101ba026a820c0cb00420582093c03f01ba049a81dc63f08fd407622a847e9ff7177c2b74f9d81ca0864131874d1f6e1a8c001806e9d2f06b48b04e8784d246ba1a1c2150685392e1088f6a9c8339041ec8dbe9c431cfc8d9910f0e7a002409c4de38b6a16cc2a185689b97021c8b44dc38a72155a6d9c26f246936c6012801723d5049e0b88126911322247ce816f1d2d22260b881691d0d220e364813690ff1154762487d8c9219fa43cc3c10b9d218e19383b090af05fc80e4833906637146d7816b1b8520ce4198db302de378a419c17102d236c2359c1cb0abd049e04d86b3024d20c600980050aa11436418850d00d2019c03180170046215c26287e51066218c2cf85a50f9e42143ff87db03ba07247fd885f843637e242bc12d10ae1434012801710fa20e41b385a51065215e42b850d10c61f3c10d885e90c716ac41987e490bf14340348067004a005c3f2839b074220cc82585a506cd215e42f8875102e048c42b485f8a1a01a40338063004a005c3f588330b56167c2d287cf10020d9c3ff834b1c5a381410b856d1c32189c71b483980d220e441dc39b07423c9a41cc06900c620de6e683931b9520ce3fc8421100d20c6418850d00d2019c03280631c963e3483390cb05820e6c89e885e906301a40328831107620e42548837096a20ca41dc50d0cf2019403484a9019e033432f86630cba16ac30b8863090a20ec1d2888310fe177c444486390c621e41cc906090631434034806700ca12a481d8e2120b220c47af503b80ca01a42548063043638f4242839910f1113e191844e9f2f01a403380631c0e3e267fd821f207521ae330886a9c4301a4033806307320e947034e0f84220854710486b80d2019422a84a6890b01a403280631c9637842428e3c8a1b3e5c034806700ca018c254850d1c9637847078e3d0582121489e88628a1b3e5c2868678907701a403290d7219e12147c84831890a21e2286cf9700ca01a425480cf017a197c331865d0a1a20c42d5844521263e244354831906e20cc418883b06e64182286c0cf017a019c10d822320ca1434820412d8042005c0964ff983e61b3409e4fad862a0c7a7cbcf97098a411a7cbd0911f2e01a40338063212616ac7d690651c1e4164315904104463fe27d6cf972122424c2d590970c56420c7d687cea12f01a40318e47218e086c7fc50938ad6033c06680bd00d2019c222861720ca431c2b690d4a123033c05e806700c620042d1859f0f9e1114723821b20c93e2603380651f114186034806700ca3e0416090589f2f411c8309113019e02f4034806700ca168c2d58445210a41547be82c11f2e1f7a842c80121071f941b987eea0c33ea4824c7df0f9e0b7c3ed50478ff213bc3f54ff9906e0dcc4194faf80ce3ebc11182211fed3ebe03380631c0608746f84fad80d2018c10b821b1c3521f643a84ef10f93e2683282c11f113ea603380651f2f0c2c1694f73846e020a7b6c6a90e7e0e6c1bd800700e13dae13191609e8b1a4c0f64f4386460e541bd4f4183523b5e13881ec9d6311e40984ea9a44e1d6a740c04d01011cde39b8750836b06d41c54e778a96175a6afc58720553566141923c98bb0cbc1e34c3d82f645e2612c6690d112d5e26c815e821705fc085813c91630cf432248af803a04aa455c0bd01760cbc02b8032913f09a40f9489d830a04f2436c35f00aa15a21d7c64f075e21345f9472381ae18be0d1889e875f21b40ce82f90c96193432786310c8e18bc250889d026a053c17987230f0a0eba451c40b0b8e0cf41e448a186d21292250c245033a130c839852f212614b48b982c708aa128423c90f70b12191244ec89d09d213b4536489d9a3e13dc543486d8c9619343238d5910da350c345868705f217643008c5d1abe227422b8d1309ee29ea44ec6310c5e137c26e814f075a0bcc77385bc90df053c1d684e090db193431786470c62193c325886c8d231a441f3486d9ab2309418586890bb218046af8c5d14f62d5c0a98efc875f0ebc6128d5906161a242ec86011abe16fc5ab823f18b90ebe0ce82450bb20a1c44e884d061e30e4437886d0c16180406b8c3d034616f41d78c0d113f10dc298489d833a0c2c12285d9187230b4300823d187a) (ReplayFast.packedGroup 6 0x344299ac96d0962268a999c2df11e12fd61708bf4a66319243268d64987f19243278c3ea65f26bc2758980a65b19446ad532b875a170a994c32d07194c9e29d85bca64b13d46034fd78bba3f5c76e532388a21a5a8fac5db23e948b63ba922c9d873b0c8135321899a14ba98fc437085e035a98ec93b05c2248298dc12108f53f7e0e592711fbd4b6e19f92da977f2efc25c8b94a6330d4c23f5317838e43a298ac26501da4572989cbe905c230fa832c26120c943a633a90e9115142368468796a62314ec22586970ee61c3c7ef846f05714c3e2858cda95ff2bac2758afea61b1d2c3bd4ac3a2fe2b0a985c5390f45350e27f85031a854c2627f8503132d1e163c293078a7616fa68fc4ef09ce347a982c1c711ad4c0e1f0862288cf00c4233530180fa0e4294dd29b12bd4b6696c8964a5ff0a0434652fd823205228a4c3ad2291117e22f86448df70eb437d52d98962266294dc4b5130947762819228a2e74b647e99142a1f3007401883629f63150c7d8506d897a12fc4b24d718a92074c2b44d4f851e09625ecd17321f12ed627784e91ae112ee5da8b9d17b212ec5dd4bb5976a477494d4bb5972a12fc5da4d15937625b425d89929903023404980bb019241b2257cd4f095e320468a4d4fa5fe4bf46a752ff9a1a34a425c8c82a5fb12cc25f8c929a9f32ac2588d4e9a2b345425a8c8ca5f71924327864b18754be60a382d2a5ef12dc5c952f588164a2a979c53d0bb616fa978c2f9063d4bbe145831ea5db12dc2608960a5d7259425c8998a5d313c42738c06a4a7494c1f452e785c224fa972c35925c70cbc1e4487d8bba21f2970c2e1127146a602e91a8a5bf177c22352dd880e111296dc44908f14b662ef861ea273107489c52d7984e13ac60452d58366075a7a9d02109163d4a969c3731ff54b4627984f114b10f3619783cca56713cc9594cf199e213e4548429d853a08e2928c4ff24a14b3e0e581c9156d4b3631a82b8a59719b42a68644a5932f246b884ed15292f2627384f315110dae29d836b25091dc631f863b0ee128569638a1509da2f22963c4e709e6284a6a4d0e90ce91dc610185968e27142c6a4455d8e261dc415c92bf0ab94b161708c08a58747641f552c189822e3a95fc33f024211fa95ecbd909e6287295dd2bb14ba13c454a52bb89f213cc67a4ced99da13c42798a5499db33b427c8a8c99ef4aec67b84f9152d4aee27884f314bd1e2e15e878b0eee15c295cd2b9174e13e450a52b989e213cc50652b788ae4ad602c8d1980aa11fa5d9c4ed1765299668c84e709da299268ccd1909e6298a956cd2109ce34a2369c6d32509458e942916325594abe27b92aea567139c54252b182420ae2957c4e909de29fa956c5e70ca219fa955c48b1cd54aa6281867ea54f198c16a52a589de28a2951c7b30efe15ba950c53d0bce47d294fc4f31a514a762798bb4a53713045c84d2b89e634aa94cc78925094a5e0fd82d2a52b19b416c481188ba2042949c4ef14294a46151862ca51f10d4298528d886a14b2945c65d0d0d333627c8ccca51313e45d0528789ea2952458c4f514190cee19d88b0867b00c400f833ca50b14f42f385bca5070aac15c527d8816035a93cc63b09bd0cf619e832f0ad2169c0eb527786c615a2665d277199629342788a64999713cc27c8ccaa4ef13d427784f714a549d653784f919a949c683c82b8a4df103c2964f079dea3c1c0b58e6ca3ef100c8fb526d88060f2264cc4b3097e3262935c33508120f22933c3dd080611e422c8457079d49963338644a4c7100c2225261880614b292cc6d30fd1494e1e7840307d546b60498033025646b2928c5031a7d493e087812aa497066c297523f805e007c098523d867a0f3a91bc52d081e187a2e2c53d0ca2171291ac5df229948ce07f8444a45f1e24916c7990c3d48a632885df0cfd489e7b28621042215c269bcd370bbe34c2911c5dd0bce32da910c26f1d6934ce2ee85e71a65487e09188d2990312dc2608c80a437118432252138a16352a903c46102823afa901c43123ef102c31651e185ca23b22e2d1e10b8934d62ed8d34a3eb0dcc2b745c58a7a179c2e251ed8f16170a65accb5197947ae2ef91e986e63cd28f1c5dd22991e163c287c50d0147863c1878a9fdf177c7f74f8380ba3e0a369c6d32285065e0cb831e895f12ec25e84af1939477e25d84af12c1477625d84bd1739011e0c080468a4f039c2935175872e45d204cc0e901313fee3288ffa9edb039c7b64eb5843649aa74eceb51d39471e0768f9e9ffb017c7fe4ff187e63fc229fc0e70a7d14460c38510860b09ac182517184c645c28e0c0fb22192d5e0c18b569fc704047f142e782020b9a16dc18505b5090613582408f6f03ac3db47b181d21ec23d4c3fb0f511e9e1fb87a68f4309b43d0479f80c21e7a861c0592185427e1f7909e81bb00fc06e51bb831a051a250c667094135660ca8d589ef703e47bd4fc7850a3f1a3c3c0db0f0d1b9e2bd86e6a36309fc873486b898a21aa380c27d0e0146be2d0838a87970f2c1e48457235b0cbc23f51a58ada3d128d0c1cb04b9466e2648678a32b0c2c612517f838e3d928bec277041545ee0d78208a2f30b0488d5175864600f410d82c100ea1a8c39d918706fa02dc0f851698582086c083803922d204dc05980ab23c207c28b4c0390436)))) (q (q (q (ReplayFast.packedGroup 6 0x1db426b446d867e12b423689891e9650764d384ed118d506e98189b321d250660e5891e89af08fc17b85c3029e135c09a89a6a82f4c0c4d9884f0ee61db429d8951047e170c1d688c709da13dc4d38def131150566fe839d205949ce00e9272a82718048ca5411a5c2247a981c59d0b36239c98189baa81f0d6423c537fa6fe00ca981c2e5123d2f7e981855e9713016ca074b2196422e2411f8bdea81f01740308dda8e6f4f8c10f921486a30c941d9873706a1503683984c32817015c23c540985f60abc1784cf58a9633d2a03c62722415016087811309bd500e2ef8651088d50062f98452a7ff024414093929cff05c40b48e7ea6a718ec9a951a587fe46929fec68b0c1d3e6e140824a9e0b10141c74ef9a71a1a2a74ac52d01fe14ba742ce8502de05a474a4e859d0a05c47cd4ee59dca398a5bdcb7b1cb13bc611593d69ddb39a4778816b1e093b96780816b1dd92dee772816b1df12cc69fe8b7b038a2cc29fec1c9038e2c4a440c5b911014f8e01d93e2a7f700ec03853f984323db29fbc02d21dd4fd6016812aa7e718ac29a53f1822204aa9f7d03d04914fb622d8146a7d7160410353e98e1a0a4a199c33306c94f9e2b393bea7cb40f48775215a42a0a4a9f1c21f00dd065e17c8196a7c3193c3268bf8a7bf02fc0698440a5c7100c97153dd812e24329edc16127a7006c9e953d9855e0bca9ebc2cb063d456e133915b238d4f5672e8e572112396a9e9c02f06c94f4651384eb144549360bc924d026d4576044826104a245729e7d2710d654f3607d8082a797247c48d850312554f260db827d04094dc608a937082930adc0b888b6810b052c0a480bf01094f1e204833507214f16006801322c14f0e20085f08a0f1794283867ea78304340a45261a4c21372214c3ef08514efe02c81dea77318fc26f53b3883a0d241f0c61f07c2155a9d8cd490abd4ebe04c82bd22d14eb60ff82d28c6f18dc2b753a9a3ee17dc2e7531587e6062498a525986120c7a92ac2f903c60b52924c77f0f8945268a49258a2d33fbc8de8f64a0cf19cc2d94f8da45e16f279ec0ed24a91af602d86bc90bb161c87a40a9858202a2415c0f70a692076048827d01ad204e1fb832706f506fe1268249037e173a3fcc18724911fce2a285d08a1b019c031801700460a8c11c85a703bd121624287ef0fb61fe47d493b51012143488284fd0fe64ec426544b781ca01ca242c81d096e12143fc881310ba140c415885d095a140c3de482b80ce01949d448138ff2204c279882a90270b844098503095a4ee240ec7f909e6207225bc4b70ff112163fc93bd090a12de9d78808890b1fbc032806900ce12dc40693ad090a432c8338f8d1e7a4ecc8b453bd8042005c09553b188ae4ec29ddc3ff035214229dcd3b705f21ef29dbc06700ca0b4a9dac2e10fbd4ea617c93a905a621529d9c56d2161123e160848ea763410426f53af8a1a4eb640685030fdd4eae39082f0a753019c0328f5f857e0af47af481389e6204a9d3c06700ca4e96320863905b14e8e1568696a7433d642b94f5386963d4a913c5390f821f0c3e287750eee1a8491352afa07615a27b1c281207a092a04cc6511ec500fe01f8098a38f099c8e3430583020c128b8c2c122e129969578a64a73f04348dd520f84e6483a8cbc05d232d0bfe0bd82fe9c430174710539d857a433a284c56d0a123b5a9cdc3a1007a01c27b6c6f10d5201bc00281ec88873db41cd910f0f2600440018442a733021c42b53978cca1834344539580ae0d8a9c9c0ff23ad4e460d1938c8dfb17f437e538f877213729c6c30f061a035a3dec7bd1db94e2e48c82e511c14e2606880d30c294e1e2e887010b2d4e16046809307d14e0e790815107c54e060a084a4a6ff4d6490d537d8c7618f408f488f89d213d444753758c8218e416b532d8c924cb29b6c5910c8949de22b845b02cd442e2a4927688bf19bc22f4d5da2163572835c5f926ea18b212cc23f04b1402e02a81d69d770d641f54d2986ae116423f4cf58be6174266accf51a5213c466a4cf589de13d467a4eb381264db2753cea720d63aec12a90189d4f3a9c12882571d653a9e753825320154dee9ac8850a6f309d4126485188ba21429bbc33d07914dd613a827b0ba14dce13a8248a6e306440a3536f832204540a2469b805a1a6a9b6c32f00654dae19791f7078d4da69b4892aa4ef00740189276a6d30b94479536788fe41cc31d864308b643840d7936585b20b540ca8146a65b442c99651998506081a637c2870c312dd66378b74a12b122c42b508fa3320b4a70fce1f211e0e5c84a52ed8cda4d6432252eba5da4baa9b1c2d917cb04643224b8d971a08fc5f24c6f9b5608fc637521b8cde486a9b0c5d50bf209229acc2b126b14d7e9ad862ca6bb126c24a8644a6b703040618618a6b30acc0195357850a081a25ec95f097a25927cec05f1f394d5633784610566191289fc4510a1644fa9a9c64305a94d4697d8674a69f441c11c534d923a142c48d5309883a436294dd309134e142c4cc51dfa3be4a6a9a5c9b1269313f44d25347856a19129a2c6710c894d0e0a18ebea683198c99f41118222044c322533f85660b52023c1ad008d35763258d5ca67b26544b784b113494cee23183c8a67317742235337978612e45cd5335a66a264a688c4bf1309326664c8c890972) (ReplayFast.packedGroup 6 0x1ede1f7832723660df42b58813090603ac030808b23fa39ac0be852309161d3435f8e510eae1ccc3db910926e2186c30e80c10186394c736861709b219ec28a4eb981160e4c73080ef1cba47f479e8e5501d60fc4030817d0f8e1d348b28eb92837030c84951fd84be098413182671cb6396473681b7045e4faa75ccf3d1caa148c0be808b072639840778e5d009a03ac1f880610e0e02048e7820f045e3ae472b8e591cda06a49ce82631ed60a6472f86bf0ad60dcc30d91fd0e6619ec28b4f85842206a413183f100c203b4061840b1cd639940458f851caa05f4291874d0eae44241c990931cc144261f8842721263f627c2c08b07e2018479e91090e8246cc8b2873d03d6061c0c182bb1ca20dbc7294ea99e7a018472e80ed043e00ec03986a30e76461c7548e5904c606a497181eb1cda0aec2058e6b1cca401c40981870306120c7288f851ca53aa679e8e5d01da087c01d80730d5a1d74355870d0d461cec1f694650ad6519c736840b1cd6399404588130906122c728941b26e20b2c7298e5f03023aa2a33ce5d043e03b41338f510c3a414c14b82511cb551961f680ed244a39942058e6d0c3a1416282842ca8c70534728546187fa39aaa2fc04b1cda0a142c0822f040e0074040404ba8ae012c72e545d830e39aaa2bc2372135012e07b804b21e6461475c8e66809703dc8498e6128ae012c72b945b1cb208bc041545b842239142b6874122ca3d02a2cd0911cb9515e24192ab1ca203dc0c68147003643cc8c28e671d7208dc72e5109864e0fdc409837d01c239b42b68e59045e426a070c48322124aac728818d01ee051c9b8814b111a006c72982bb04f60a1c140828521e6461472e8e5f1cb63964733820f01da06b407051098906034c735848b1ca2051c00d9108a8ab03dc3749453a5563942a28c0e700e5513e18d8e5e9e7b0e6c1c98daf0d72398275cceb91e7a36baa26c5cb202514161cd83ff0f1a0e0478485051cd5136e15d83090636395426d81791f7204daa25c3251f8a398274bc0891d2d50860be8e6aa2e33ad47289421057a397c8b0808722e2394a8b0c74d22c21a8c0029098a89302240458e5b1cca100c7de542183e246248c380012841511e10882191cae36bca22d4430d82399aa21d2e3239e36ba971c0ed04e20864915c39b2349482e1ee92e2a3e70f7473051b184c6458472581ad1cae46c472d51af831239aa8b8c1151bc942f68b88e509e130034133861d01da0fc403086c324161d74784506d843e395a7a8ce5d1e7b099c076820f0736469472c861d07e208a472b803b00e61ab43ae8f3d1e1313c42164eb984ce187410780ed045e08d472c8e570ada3d048e4870b053131ee03f82131cad12f613983f507120e2c24184990ad639ac734867d031217bc7f887330f1d0b1e07b8083220e006400d801f23e6063424c8e691d7239ac24e848300d212f463d80d7058e0e2a63dce61070e10141f283d91cce0e7c63d44bd831a12647348e6b093a120c03484091e42035c163c5a3097a146c784867d1cbe0b1c2c14f098a2e06241838e5e9c8b15b419183ff070515f624191af1cd61114200867d031248aa2bbc57d0aed38ce1bb80d69a2b3454719839b217934561c983971c8912f668a84bd20da13044c44ce389da338a73aca9f09da35ea24bc49709261912738ce7104aa094473a4e719ce2094c7a84ee59dca26526dccdb91e36396c12b8f089b733b8c6dc8e5d01ca4f52a20c49f0c8950fe9ac8ebc9e6f23f445a812311e90f66a1f8f3707b2399aa1fc3db07a63992754c2650d7910a60738ea908514e16200874c8eb30f4c21485b90eb21d3c1d9521f843601da807c2bb0f4104ce02b813288530f4c2144fc5809a46127c9c4010f753d7e1368fc49ddb3edc710801106f51ff67af87fc9dcb487c4954e8b89de13cc4f24ccf8236058263bcccf18ee13e45214ccf89e613c451e489992be13a44b1488b863a14c2411c4f709f2333a40dce8b1dd9206640c84f709f213cc445905b1131206640d84f509de206482d882291270d649c2488f911e224c275888a9dc709541298f0a9cef024c0488e769d1f403c7714e119d1a3e4c0b78ef69be705bc747488991123b926dbcdb71b7337cc6da82511b7137ce12982551be936de6db8df304ae3842a1ec031005e0ad281dc35920763a626a4c46309b931866a4884e952b29bc2778a94947313cc2778a66946b13b42748a34946f28e463084f3146d28e627684e7147135ce54584f31ae54ace1f583e7067e0eb44074d6d8122024c7214a91a5662a442768d6ca877414c37385d0a873165c36c85cea86f0b0492654358a4605f40cf51f9881647f23c3d1f90f0d50ce0f18238a8632444499942f824622e2a16c1ff0b5950ae17288e2a853088415b88d6a59f06a410a81ee97a72b1c5e981c7163d2d869678b61038a2c0aa13c2e511d1509625f8914a84745ac2ab54218d4601baa0fc92903962712a0dc145005a08329a5c91b1186048c4c2529ba5364d2c4de515b81da456a16ec66d05b950661569417847e0bda981c54b0ba111b623689bb0b46239c48f82df109a24e2970c1c7115111b6236891e8c630444019446da5c211b4a0989b689af0b5416c819526c6214c0a3446d9206505c98189b30a762544236941b0c6219344cc84d70ee650642ac44d78e3e)) (q (ReplayFast.packedGroup 6 0x15ac2c085870b0a39b473183ff00da39440ca8191031a397c7298e6b1caa09cc33e808701c6113c35d87c71cc246d43b385ef0c3604ec10293c9034e396c120828f0552397209dc0cb018a080c11082c9027e3ed472b406d8b0239b42c38e6307fe36bc09d806d1cd504ee6d780d1040a06bc374406d9cc6122c736856b02ea0aec09d86d10e8650d41c1806d001a00448cb82730612397a9f5c0d127d54ffe88c93ff1cb950d62458380a80f1a8c36482da9f2708b418f41f9857602fc06882052792082c0d78e5b1cae022413694071f2607e46d75407857e397a9ffc0bf1e31483e7108f830112003472d83830ad6414a8f9c0590ace07728e8d12d1ca5469e3968302a243486c1c44fa59ee239827c9c18f1caa3e4c73541f983f23e9284fd1851b5d40762c0848300623eac9558e629f5710341c84f7b84da39b41308e5d0b02523a42bc195029920a6396920e8e53410c374c2211cad1ade07e86e88bcb1364292c15b09f20ec2289c0e7286910ae1078285081e08bc11682290b0236bc72e858f1cae00ec2158e630736514435186a923a21b8c28980d31d523954a1a8e6a8a27397414286130b6e090c26dc7011cb510ae01d8581081e103487a842b1cc216dc1d094510d46474439882431cb6448473283d907de0c941d9442b850a103430941ef80963954075806303de15ac2b68e6d0f6e399426d80f91cba098c215911a89b7102c049828701ae39ac0c9848b1ca6021c35b88571cb6098ca038e5c83df06a40f7842b8a261bc214ac6e7059a0b1432280ef1cc20c8ca30804b1caa1edc1c98e6506fa1cfc88784da81bf037c733804b1caa05e407582bf052a467c370842a852b012c72a81790529144e0258e5501d605e4371842b8a4a067a194c2bf0352084c13781eb0de24724887873d001204da06fc2bf009639540bc80df1cb206a4109826f03d61bc48878295a55604ea06fc04b05f20c7c3158f7a81570afc728404b81be398c02580ab1cbd037e07b80df1cb208bca41801f2309037e07b80df1cda42740e7c01f220d037e84d83291cbe08dc72e82bd01be0a5472840df81ee440472b909b041e0ca472f939d23921c2c11b8e5d238e399c20286f10e6606340e79107003e15f2055d45f1cb202ac84d404b809639b42158e59213608d411b8e571cba037c2038f851ccd140688d8e56885703dc21584d5845e4612215c22f003a0a0c10385870b02398c0258e6c865310ac06f42c79e42399214ac18504ca0a546d780e51d6a088c72c91a70e5a1c3418182990cf6186c3808e5b01121b2c1f685e51cda0a142c98616852b061407b9101220e020c7358e57003e0b1c3948294858f083c8e490cf045e396214ac265060619f4076d09d1cd903868738e56815703dc8808e57041e4e748e4870b0dea1d0c37887330e56443c37691b5046e397415e826f009639b40558e5b01220a0407080d303160634a2a94891ca50386140809101ee018c9ff8e671f0a035a055c04b1cda03dc8808e5704a2090c14a82930b6e186c05580af01da0c0c0708e670cf6101c222860f0c3e146c735856b0f32144c1c1878909aa0ca42de40df81ee018c0c780df1cc6012c736828701ae006488340df80c603dc4148e5b2202395c84d82371cba09a40d4820f03c6063c06f81eb0dda46d412185b70de21ccc8f98e6d0b72399479085a328da1ae436c911d08ba134c2418f210ad60cd473682c7203a394473584a3030e134428d8512885710ac72c822f0b0e3eaa215c409080a0fb403180f7031e47cc736842b28ae3972215c27101ee440472b81a903c6017c732808b1cd6399c10b80ed0c3a1ae47308fd901be07ac37686f523921d3c3ae873d213e140421551f3850e4274206802b01ad037e15d80f71cb20b0406f8e50a07347cc22043859cda18741fa80ed0ad6097c06a8483070a394402e81851ff2396413e8e5b20721d9c2f7949b8cfa39aa7fcc18500ba0b0c25e873d2386472400781f2897b00240058ff8870b0e1425e4f6b811206b47258f6b1cae083c10c91ef1b5d042e0f986cd02152ace128821f156505ee0bc817b29333944a4bc2cb1cbd2f9608b8be4835706ac134821503d952560809493a922399a8b6d16d00e5523e0808e672922036407c8daf01fa3954a478e5902f200ec04480c3018252547319493040e083410782bb00de1eec351826b0d92397c09d82c5059a120c980549581fa395407c8daf0202399c06c92ab0885524e01880c3071552461f98e6aa91f05e41348eb4a91b051472854638906122ca31436f830e060c0be8e511ca60dbc72a5207850600b408d92070c8a486c335820ca40f00bc01682830b1608341779206a9171b24a4582bb059604ec728548b8b021052a44c10b1ca143fe1f990fea90f16dc1255179890609c4a4386c122f2395aa43c6f1221e0b0409d5485801e07b2a41c5871f560e2aa40c06301f2035aa3fc2bb059644b4728547d80b2497e2b3925ea8f7148c735547982f6022413586bf0e56457ca3bc1611ca551d62e5824aa8e718940815471811209ac39e546f8b6e4f52a36ce6d28d71004735524784c609a472e92471cb551a6a308e62a8cb088c3738e5c9f6b0cc47da510980ce4f8c0378e57006a06bc01e8033066239823dbc7b71d7239aa3dbc0eb00c20fbc04590911cba47f43db94210e79) (ReplayFast.packedGroup 6 0x1ca472c900f029504e603080e70d861d0c1cd806d0ad61a64a1a8381041e39442418147029600b400d82b3023208847d881db1cad03ae073831b1caa05f48bb851281bf38841bd40b18b0e396203fc04b1caa39440bc917880db39ac06f8daf0272399c073807f1cc601b472c817501a602fc1f99101220e395c00f838b0ad602c4725945881bf037c09c8e6701ce01fc731806d1cb2034c1d283a11cd2398487a8f710ad615fc24184991cd639b472891d104e23fe49cc8e5f0326394a06fc1391cce524409c8e6701ce03ac72a80df1cbe06547288e6b0a46064c7dc806d286e396206fc1391cce039c06f80b101d639540368e5900be05d413786bf0dc639ac291819e816304e473380e700fe398c0368e5901a6022c04380b11cca394c19a81910326394472f8ff909060e22075c1391cce039c0368e5902ea012c0c6818f1b5e39449108e5e81cf039c075901c81bf15ac06f8daf00fe398c06980bf039e0e2a06fc56b00fe398c0368e5902ea034c06f838b1e420cb47328e61011600f410d86bc81bf01b472c826f03d2079472f948927d501fe0368e5900fe39440ca8e5f04de04e4733818d1caa03ac06f8daf07360fc4367856d03de39b2367c21b1e8907be09c8e6700fe39440c68e5501d60fc40c88e53010e05d40368e5900be065472f826f0e9a1d5c735852301be36bc1cd842707a243fc30d86bf0e66034c068856b0c2e19ec40f85150b66134c26c820f1cca1af462e803d1cc1037e0368e5900be04e4733807f1ca2063472a80eb07e20644729808702ea065472f826f0e7a47248d980bf01be441c15d804d010a39842418393154901fe955807e81bf01b472c80bf2202020c72b820f219d01fe09c8e670d9e395407583f101be397c0c98e53273201b472c82631cba037c72f81391cce1b3c72a83f101d6110c6d7806d1cb201fc72b8213058207ba06fc1391cce1b3c72a83f101d6110c6d780bf2202037c72b46cf8272399c1f8806d1cb2012c0c5818f1b5e394c7358e5f01ce122c3d245018492396a09cc1391b5e012c72a806d1cb21b3c72e826301d21402367c0bf01a208dc904450180da396473591d11d56021c0048e530322064c7288e5f0d9e0b0c3668500a3a30ff49c28e628a0301b472c81391b5e1b042804eab827236bc3608e5700da396402f81750d7e1f1c887916523a23aac72851d180da39640ca8e5f057a446a755c1391b5e1b0472b806d1cb2017c0ba86cf1f72064c1948e5e8d9f01b472c81751d5504e60368e590272397c0ca81931ca2394c367910f25011b3e09c8e5f1cd6064c0c78e5501c61b3c73193851ca6021c0368e5900be05d435492191cae474435f538588020fe43d8ce6d0f6239928e8c06d1cb20344131949e8d9f04e472f81931ca6021c0c78e5501c639ac0ca8e511f7201b472c817501a20ff424590611f3a443c72e86a924320b9c72b413980da39640ba80d3017e09bc3678e51032206347298e6b1caa021c07181391cba18ac8e886dd033e146c22251d180da396402f8175200e1d34732840107fa39b473187b1866a427209cc6cf1ca2063472a80e30322394c0438e6b00da39640ba80d3017e086409c819f0a3611140368e5904de017c0ba861b0c4a1ec473693850e0d04e63678e51031a395407181911ca6021c735806d1cb209bc02f81750dba1b8c3a68f6d07fa15ac09c8e628d9f01b472c82c304de05d436791d11caa038c75a46cf80da39643679165043601b472c82c302ea03446d990cf01ca395ca4fc2e71cb952763148444a91345bc03b42c7a8ea399209cc3f9058d01b609c806d28a9487606980bf088901b6036905981d2039480ece55009636ba036c06d0e164714a44406da03a04e403690591cc608a472b8587082a396c130921ca0b35274a4f86c90272416472f82291b5e446472b505982ea06540c98e511f724164735549f8d465226a44949d1b5d1c2613082510e1152761178138a91304e411682291cba395ca2fc0e527c5407609c82290272395c80e9455845a39729ffce6121ee398a8e8c18d0316474280ed01d1b5e00ec15d806d01ca01bc35186c927d6446472f53eb832a064c8e8d1d11ca144660728265209b1cdc12884daa03b04e4025822b24b104fe1c78e62827304e4a2a8dae827304fc09c818d1caa038c02d8e6b032a397c0368175017e034403786a90d564714371871d0e1a407410293c9035e396c72b911928e2397420083f3055239b43148e66a03b04e40c68e551cd601b40ba82bb0286238c174819f0a0621349b4413f8272034406580c5007600f472b8e61035e081c102866d059204fc7da4139a8aa04e2414c587040d07e66af8e56827339440fc81391ca107e672a818f1cbe39ac0c58e5301a207e410293eb057639b489688290d9d07e672a818f1cbe062c729806d036e396c17688da827336bc03680e303f239b49f581af036e395c72d803b00de1a8c35586c90e1a04e49ff8e5e827305d40c9901d1f7204e20fccdaf01c601b40ba946b03f2413400080030076465c72b826704da39747f08e5aa09b01b40fc80e302ea517c03780092099517e02d806d02ea038c0fc86ef22b2394c13981931cbd515e01d8e5680db083c036820f28ab02fc04145ef8ff239aa09dc3ff1cd901b60688daf00da40ac374406d9b5e016c0ba80bf01a2))) (q (q (ReplayFast.packedGroup 6 0x92c2e485b70c8a0edc1938e63093e3eaa023ce53008e145626f83ce808f017c2db85cb008e396a287ce6b07fa0fe47318e6505a33eac287944083b702bc0cc81151ca6060414a8e5900be021c08c8117023e00bc35f81db1cd50906a3a8e5a83b70ff473180a305dd0666010802700da036407380d7080e399a057c1151ca6060414a8e59023e04140108027005a01b473681db01b2039c06b8e67080a100c7318e6b1cca15b433e84d9015e1e3c3a993c30f4e056e2db824b1cb502be0738e671cd6100c73284d9015e462c399815b0a2a146c0cc91171ca9076e73681151ca6060414a8e5900be021c08f81db28d61f1c35f873d22ca1ccc8d9824109060b44731856d0706004c92142d1890604547298181005e12647358e690cfa3fc40a88e66848304547298087023e060414a8e5900be51ac3e3876722ca00bc73582410ada0e3473142418cfa0a5472c811f005a4f0c2db824b1cb6227c15d824083b739b414a8e5900be0454017856b03b619ac336824105a20fd41ff8e6721be398a168c5b70ad639b47298181010e047c3e38767293617c2120c1151ca60a5472c811f005a092c72d82bd05a1076e2b58e6d022a394c0c082f9052a396402f8119022e047c00d802d0c8a152c2a1824b1cb606b4176858d048251ac74b820f03b6395c0e38e6b0d1e19f4634458d810e047c08286ff236a462c35d815f07fe0fec2698e63223a3992168c18100be021c176889f17e21bc48e4872b0e7a17a41824295822a394c0438119022e047c14a82bb05a20b2c3228e5f030216347318061115a07fc2c5854b1cda404c1ff8e5b05da2b5c6a3c7c70e5a457a56bd0131cb6006c010802700da036407380d7230a399c2018daf1cca51942dc8ad6915b163473182950596397c0a082d1022a394c08c8021004e01b445680d901ce035c7338403080e39942728e6d1cd61a3c26c867d1b02351a456c58d1cc6018408a8e53052a0b2c72f8181022e046416886450576021c08f88ad1cda3d8c73383f10f8e1cb4016915f1cb617247cd4f63822a394c14a82bb0596397c2c68e63115a39b4010802700da4e4c20380d702024f5a456c0610302021c08f802d07fe1f1c396915f0a01163608a8e53052a0b2c72f8181022e0464168864502820aec043811f005e16347d593c7072239b473283ed080a399c73584e50d1e039c26c867d115a469c3e345958b1a165432242958232045c016829504193566a4383b69947060c735429580da052c335857b0c89047e12f811f1cda00b465182950b02083214ac11f1cda328c2c082b30576047c7368d59194602b412f802d040e083c1168e5d04c2099472d8e5f0b920b2c16686451ca204747298295045e36ba14ac6ef007640ac72b411f9ab2328c12f802d0bb2099c72e811f08a608ae1168206823f099c72e8ca304be00b408f822d0409047e6ac826d1cb617341338e5d04e6397c08f8e63194602dc05980ad04be041401682bb05660b2c16686451ca2119408e8e53045615ac7b18daf0e520a547334f63889e04dc730910f21e2430c3548e671cae0e6c9fd422b840e410c107822b1cae36bc135c03b0ddd047e6ac8ca3023e39947b1826b1cd93d8e017802d1f8e164c2e382b31ff909ae013825f004201b408f8e650812035c651802d04ce397413582a1040909ae08f8e65081235641368e5b0b9a00bc1599120823f356465183ad1ec60acc1358e5f0596047c73682671cba1b9c2e7411f805e164c7d58461240e047a135c2b31ab2328c017827304d639b472d85930b923ff690d8faa9ec70eb46ac8ca304be00b41068fc708a535666518d591cda09b48098e5a9ab3328c12f8105005a4054203840d0816399c7318e6b1cca356410682bb1d723d8c728848b0ff244444094f63805a328c12f8d59041a046416882cb1cbe3d8c7fe4eb987363ae46d74d59a02a182c2b5840b1cca39ac2068e631946097c082802d00da092c72d826b1cbe0c546ac82bb0a22394280acca304be0084013802d00da035c1258e5b04c239742c08613054a081a2c5c58b26d9328e72c826f1cbe09a49fb8e5a8d3b1a142e486448a1f102c2e3901489ab433c73581b90376125c73481b7006200741c58e6d1cb609b404480e70186102473285d70b72143c26a8dae8a1f147c1fa805b074a091411e90d71982328c216850f0d39433e018838c8ee30ac43b892ca821709c4245856d021540761fa83ff07f6399c7318e6501261e52807ce5501b239740bc82bb050a01b47dc8137221e1aa49f18e570b0240aa7dcc10502c23ee27fec26b1cb51e960c291c500ba039ca388e5b0d461cec00480110e9a09bc1328e591cba3ff46d787a50ad6164c3c68e629ffb08ac2c090529ee7039c9cd8e61066201c41cd83a51cc639a43738587092e0e327a2c18500ba039c0008007000600ec09b8e570da2467c82187430ad61e3473185931cda0fd4139873c9d570224073821b057a451c8e48ffd1cd52a9613a82e6896f086425b47a5845a414a394c1011ee51a6613d91d683df038c03841e58dea461c3a186a306fa001c03a413987fe01841368089027206240c8c0eb1cbd04e61cd80e707fe018413680890e9a1a8c09c81910ada39648218e5700761ca40394191811209b41ff813900c2039c3e391650d861d0c1cd806d0d3250d41c08e510906) (ReplayFast.packedGroup 6 0x3f472a8179232e021c729811b023a160a055c047015502be2ca838a808f047c082802f022a045c08c8e53010e011c057815b1cda09ec1438281050a397472f8e5b1cb24164176805f059e057c7318e6b05a239945ab83f92301057e023815b1cda09ec72e82851cb2085c1438e5f0502396c704804702b639b41428e5900be045472982871cbe0a0472d82ed035a09ec72e9059015e0354043811f020a00bc37691c9236a460c39e824702be0fdc2db8294859f056c7368119022e15da0adc04702b6397413c827504ee397c72d8e59059e1bb4180856b057a227a180c2cf0dda011c0ad8e5d04ee396413c8e5f04ea396c1808e63057a1e82180c04701aa417a167c1151ca6011c0ad8e5d04f2397c13a8e5b05da09dc72c81ad015e035408f8105005e46d48c1824702be16dc2dc829589a60f3c732415b808e035408c8117005e00b40ad8e59052a398c16785950722050410442cf852a398c0ad8e59008e035401781fd07150a5608a8e53008e056c72c82831cbe09f472d82ed015e4164043811f052a36bc02d83ff0d7e1caca4d8300852b011c0ad8e590506012c977415b808e030400d815b041e086484f415ba0b239ac200815a83b741642b68e4b288a395a0adc0af00be04547298087023e1cf48d987c722ca01b40ad8e630ada3b5c8c4801305760e0c241814a82b7011c06a8119022e00bc2c140af822a028e6518e52808f04547298ca3004e008403680af01ae0b3c72a8fc9014639b435b8e5d07ea056c06c80471cbe0a5472c81151ca6021c0ed91b0859f028c736946b022a394c0bb81db014639b40ad8027004201b405780d701b20a5472c805f010e047c01687c70ece0b3c74b84d883b7076c73180af005e1b5a167c1151ca605dc05781db1cc600bc33d86d7052a396408a8e53010e047c013802100da02bc06b80d902b6011c2728e5e83b7076c73280a31cda056c013802100da02bc06b80d9008e397c14a8e5900be045472980870232047c017856d07fe0edc72a81770f8e46243b38515057616dc2f8867b0629076e0518e6d02b6009c010806d015e035c06c82951cb2017c08a8e53010e047c01683fb03b619ec1678e630ada0edc72a81770f8e3a5c3b384d99cb6521c2f843b781b2012c7e48f3d234a36ba167c0af005e0e240ed867b014639b41fd8027004201b405780d701b20a5472c805f022a394c043811f090639ac0c184d90d7e1ccc28c41db80da011c72f81db02820c520edc1db1cc6028c73683fb02b6009c010806d015e035c06c80471cbe0a5472c81151ca6047c01783910ad614920edc0a31cda0a5472c856d0b19028e0ad8027004201b405780d701b2011c72f82951cb2017c08a8e53010e046408b811f005e0b3c2f285b70b8e399405181db0a1e19142e483151cb60aec0a081ad228e1bb48e491b50e9e1cf41238157076d076e036804703b6397a051c06d022e04640238e5f0bca171c73282cf0ad6028c2c68e628b8f171c0ed86448bcb0b3c05780471cbe046408b857718dd16360ad8027004201b405780d701b2011c72f82951cb20454729811f07ee14967358087030613968c482bb06290b3e0ad8027004201b405780d701b2011c72f82951cb2017c08a8e53010e046408b811f005e00b433d86850c8a39ac0c182cf1cca0fe480384d90d7e1b0c38387330eaa146424183b70496396c74b856b0c26186c89882991cb90ede2db854b076e3eac1938e6282b702bc08c8117005e056c2c18e6282b7009c03680af052a39640ad8e6d288e3974a40818082b700bc08a8117023202bc013802100da035c14a8e590aee143c06c80471cbe017c7298087023e04140ed86451cd6060c35f86c323161d540ad8e65059f171c28a41db8d0a0b3c18a415b83060c9c2f240af852a396402f81151ca6021c08f810507da16340ad80af1cc6076c29240af82b6083c14a8e590b1a02bc72d83ed0186017c08a8e53010e047c204840d1cd63994736818309b21b0c3aa87a92896060610d8dae82b70a5472c858d015e396c1f6805f022a394c0438119023e1aec7318409081a39ac2728e651cda060c26c85b90f8e1b0c0c091650eaa2c048a3815b0b522f341708d828d770a5472c858d015e396c1f6805f022a394c043811f020a1aec292ce6d081639ac732818309b20c9c35f86c323161d5429246bb87da0454729811f1cd615b40c18e968b1b011c72f858d1b5e03940718e5d0bd30c6c72a458d81ce399c0258e5501d2127e3948e5c83b7511c72e821b18f636ba057c1151ca6328c1f680471cbe0a5472c805f022a394c043811f00361f1c39e86c322ca46cc3aa80af1cda076c20484031cc639ac733856d093e004c1918ed71cc2511c72e80ef01d636ba24fc0c30f1a441c6d741db822a394c043811f07da0a5472c805f0d861d54057802d0496060673283ed010e047c02f86c30eaa16dc70e815b09b239aa0adc3ed005e006c1db83b5064a0f441b28e60815f0fb4016840d0816398c7358e6509b20c9c6ac4047852a396402f81151ca6021c08f8105005a0604057819903b6462c02383ed081a102c3618e631cd639943aa84d916ae0c9c176815b076d011e0578119022e15dc0578199022a394c043811f03020a5472c805f005e045c08c850f0d861d540ed918b020a00b473580471cca13645ab82ed1cb6)) (q (ReplayFast.packedGroup 6 0x44140cc43059cd2018c0348daf1cc60e743f241e5842e39a41638625080e079474391470ad60af416086170c26397c728910503320caa0f2c21704c641640f242c7a0b2097c1438281050a397c72d8e59057a085c8a381e5a392461c38586a30526094472b86c11b5e01dc1d1839d1cc2398c196909c836b189420384450882397482c806d0a5639ac72a91d102fa079472c805f042e06d42b582c7060a0a1c1408e5f1cb60af43939470860b184c18280d6858f018c032822ba17a36ba0f2ce5d20b201b403382850b0221ec40e82290c26083ca3741b5a0b201b402f8263042e3dac8b88e5b1b5e0244140806301ad01d6312840700da04040da856b0e5216042bf8daf1cb2398c02d8441088a086c03a8e690a5639ac72a91d102fa038c2278e6107ba3994115808b1ca24584032924680eb086c1ce82c71cc20f7473283f7064e0df40f287431d0e1ab472d8075154a515a163c03d064601b410d917500ea394435180650e7602c4055837c836b01b4203810104f60c0472c83750c4a06d422084450a5639ac72a817d058e36bc1158e5100ca02c4182cd6d210e13242d64301845a21ea163d481046e1b52115c0e3043636cc18b8e5e836b101c31290fd036a01940338e511cb20b047d487de836b101c31290fd220a0dd403680b1033335b42d64167a41a397a0afc04700da047e2418146823b09dc08e8e63040e15ac03685811cda407422780e30bd1047613b8828822f3794729410b82ce394a058c1010d3102ae0238029003200ac0498e6507ee398c2bf81b4808f02c473194611cd600b408b8e5901560a0c02382bb040a042c82c94548217042c72980ab008e0aec01681171cb20a0c106811d0236162c08f8e5b01120eda08fc8590d89011e08b8e5901560a0c0238e51030e02c4731848b0216394c08e811b023e041401687f90da21d0c0af91c30112022c0068e5b1cca0e0c2b59013041a1734166864482bf00b482c815f04563972055c1171cb200b472f80ab0332416472e827702be08ae2b5822a8333397c0588e63020a011c72880ab0ff21b443a1919f022e39640c3848b0216394c08d805d023e00b48e19471001a396c1c1827d0ad60b1c1068e6d05ae3af4334867d1149045e18083051cba02c473181991cda15b408b80471ca2061c245811f020a057c25e91c2822f02c473180471ca2041413a82791cb6397c16181170ff106661828e5d04f60b1c0cc4461a89e3952163c02d0112022c1638e5a83330c1472e827b03320ede0238e51030e02c4731848b023e04147db4305808e39440c380b11cc6122c08f810520b20c147368fb7005a02240458e5b1cca172c7cd4305a0b2011c72881870162398c245811f05a315b4a23811483b7061c75a41158d624f141c1410b83b6042c73681151cb2011c728817f023e009c036827b03320b44a408eb51b5d0b460858e6d008e39440bf80870162398c02e811f07da102c20386c31cca39ac7338743064e122c75c837a83b7011c72881151cb20b040588e6328c2397482c84608217045472c80471ca205fc04380b11cc6047c2b683ff076e042c72e905903b60c146d782c305a2397a085c3b70162398c08a8e59008e394413a82791cb6397c0d682c3021639aa1dbc0b11cc6045472c856d008e39441db82c102bd0ede0238e51022a396416083058162398c1ff846082bf02c473180471ca20414010802700da036407380d71cce100c73585111cc90456016811502be416472e82770455057e18280471ca20edc13e82831cb6397c15f815e876f021c0238e5102fe047c02e8115060a1afc88780b11cc60414016820d057617ba182c0b128d104560588e63005a04541418305076e081415d946108c3011c728817f010e047c0829196876f0edc72e811505060c140238e5102fe021c0588e6300ba047c2c08e6d045e0ffc1148daf0e9a395c35193e2876f00b41db822d223d0ede04380471ca205fc08f811505060c1402e80b11cc60edc73383f10d7e443ca3f43b7822a0a0c18280870162398c0238e51023e0084013806d0202035c73583ed21290c162b580b11cc6011c72881050042009c016806d01b2039c82c80d71cce3974201822d223e39ac73282bb0a210456023814f26fa00b408a90591cba08b488f82b305ad04560238e511cbe160473680ab00ba02c473183ff02fe047c04387c70e5a0454016850102bf011c728808702fe047c02e8d46822b09f472d949b060902c60af811501610e462028e668603011c1608e5085a309e413f8e5d1cb6416410c8e96822b011c72882c102290b3e10d8e58852b397c7de8e5a82bf00bc1c581150576011c728802d01aa083409ec2c11cb1045608a8e6b008e39441f68187080a399c0738105023e1024732808b232d045600d815f1cce04548798dae822b045472e802f07121184241838b008e39440828e6b030e04f488790590ad6011c728811f27f239642ca8593023639b47298401273104560af8e670042009c036811502021a64a36415f9cd6039c017838b0ad60e242308483008e394408f8105030e0fcc8e18087097a394c72c811b0b29046608c807282b7086425b8119800a07aa08ac0471ca20414017811504ee09e413a8e591cbe396c1c4838b090615ac44e81178d9a227a08ac0471ca2047c082802f0042009c03680d701b2) (q (ReplayFast.packedGroup 6 0x14fc1cd9463057603e2075c0eb0652398a075c56b01d6399c7f190f71e420fa2075c0111b5e03ac1198e570076083c14b8e590ad6039c1c883ed081210347358e651cda09c41928e61065a0e3411e83d9074a39a424c81db1ca10f6604580e7002236bc023806d0d7a060e0c1810a864b103c1d083d908520c94a2885db0d461cc41d94391802236bc07582331cae00ec14b8e59041e15ac03690f51cc20e84a2886a3230e4e7472f827905310ca614b8e5901d60a6c1948e67002236bc1198e570076083c1cd94511cd61a8c35491870dc64e7428984608097012c7284155874a147c0aa945086a316e420783fb007a0e841ec832506a21d642aa927a81d70a5c72c856b0722186c313862b053e39b473382710ada398c073806d203a00446d7805b1e423994735808b01d6397c33e81890d861cbc2f68f5f0b6e4de472d4391852e39642b58f19055239b406a827904ea15b472d8e6321ea39842d985af07163c8489a8e43064239941c88e6707d23f8a1c8c3fb002236bc07383a121ae1d6214cc0690532035a194c56b00da01d4736856d1cc610143ca829980560e2a14bc22d04ee0a5c9048e66852f15ac11690531cb601b414c8e6d04ee21ec14b8e63002236bc09c8e6a853308b478c429784ee00446d78301072103e6967803b22d9037e8a2820680ff094414b40618dd6394a02ed15b1cd9012e24c81468023012c72a80611ca201740bc807f1cce039c008820f046e08bc11a8e5d1cb2395c8fe82c122361bc48e49165221e1b8c3858137033e0a6400484190f8d00461948e6d0022398c84e801f010100460308e512556012c72a80611ca201fc73380e701f239748fe83f102f2388406f8eed21063e0c1c98011057639841c18fc50ad60304105813c81bf03e472e91fd00c2394403f8e6707e2012c72a817901ce003406f83931d023982194c07f1cce0fd407c8e5d23fa039c0258e5500c239440bc805d1cd6148c0cf86e50dba1c343a691c70112002410b8e5b249a396415d93c881f303e4041407fa8b201d473680611ca2012c72a80fb1cd610043608e5702f20174031806d20b247f4244807f045e3964160911b0652472472f94490e7901fe03a8e6d00c203ec8c2801f21be520c03f4489a3fa416403a8e6d00c239440258e551cd610040bc8e6321e6122c00e804d1c42398472283231cb20e0c117856b241e0aec104406186fa120c0308e670d8201d472b8e6d091239a424c9091279a49747318e5d045e3984a2d8e588913018473380751cda0df407d8e6b080212243608e570906012c72a806300da148424f84050e52397410e819f0dca1b7438687690e12145c72d867d1f7a397a24fc04b1caa0df40308e671cd6148403a8e6d080212242418e6321e601347308f430e7e1b8c24f819fa0b2067a244c04b28423952030c04b1caa5084030945886fb011c036814680c313948fe804b00c2398c72a80e7081e011c0368147093239ac29983f30ff61fdc9024061809639543db8e65008e0df47308063009a3acc1f8806101ce01b424483991cd2473c74081471cae083c24d849522ba40f472d4489809639543db8e6506fa3984197804d01260fc403084e523fa018c073804700da12240068f090e9a39b43ab840b084e0f440a3814511464dec1e344e5809651ec72a44898096395402383f100da12248d9811f06f5122607386e1033d0df61f8806123fa012c073804700da0e4c19191cf028e051472b848305760dec3a091b322ca1cf410e911b106a3bc472c41199cc6396408c8e5703520df47368ed723921c2c8e3411984c6018407383ed0186011c03694431cda102c7328e6b01160c9c75c84890f8e1d3439e91650d4646cc1bd9463057604648808dae8913011c036817d030e3954728804b02be36bc40987410e86459435682c702310df6131828b081639947358eb90116039c1f680d500da3e146d7803b1d521af41b7c17d1ca90bae736840b1cca39ac75c83270116069c03080e707da011c03681e3035e06dc72b8e5b04c209441b787c70e7a419490091b304860dec1be85bb28c61224243848b0d2a3944175949686df0dbc25ec18703125262180c301081a08b426a88288603113c03683008157038c15d805b008e01b425e8e5d28f202aca4944d98442395c2c090428157040413b806d07da407491c80ab1cd912f6145819682f73974111817b05764164023806d0122065c72f82cb059a0b1472891090d461b247dc8136889f113c116917c889f410c72b803b01fa39540808e6700b603640bd822100de08b48e290532922396ca38948f29310ede0bd819e83df00ec06c81ef00e6395410f80fd1cb90c1610c9059238a01da163c2bb028903b61969059085a187407641b5873a0e8c9ff407f80fe39620ccc5450ad10386142858110f501d603a8e5d0c4a101c207819901823f2407d8daf036a39641638e5b060a098c82c82bb06860382182ce5d1caa36bc72c83051ca20dd6023806d02890b1e03a8e5d081e06647e48e5501f636bc2038625036a39641828e5104c6088c02d9059058d0c161608790858f0224023806d028a39ac15d91d102fa472a0f2d1d11cd506d672e8223018241642c0902b0c26395c2db93d5082a403c88c949883333974312840700da06d473482c7060a035c0488e5b03ca39642c086170c26) (ReplayFast.packedGroup 6 0x396c048828101ae019472880a30f9201fa051c18501d6397a039c04b1cb200446d7806104324b8c736836d023201cc72f828701c203ac728832b011e028a075c28700da05fc729808f2082035a070c04b1cb202241f880111b5e0e6c03082630432416403fc05b0e9a1a8c03b4073809639640d6808907e200446d7839b00c2098c10c905900b6011c03680730e7a495c8e4848303d60b0c0a38e5080e70fc40088daf073601840258e5904c60864023806d030a394403981eb0dea461c35184b7000e051c241807a80e7012c15e8e58809700446d7806120b2012c12f82851cda09f472d807f1cce03ac731839b00e6395c1458f5128fa398401e8223002203846d740eb80fe399c025827d1cb60a14736825f01aa018482c80111b5e21742c38e611e4200f41d08e6501d60d42070c1db0d561c348e340738076087c128921500e501fe025827d1cb602241418e5f050a39b412f8061002236bc03f8e630b0e448c0a88f21067239941fd85b901c208a48bd82bb08be0b2472881850d95038672d9059002236bc72b821f211101fe025827d1cb602241418e5f050a39b412f806120b200446d7805b07fe038403f8e6524160cbc1ee85b70fe60d948d780590f8e395c900824280ff012c13e8e5b050a39b40309059051616e403f820f04524f5203fc04b04fa396c1428e6d0b7203840309059051601fca3e93d481c3012c13e8e5b04be01840088daf1cc200f41cb80e101d741640088daf041e08a40398e570d5609449f440e1802236bc730839701c2012c13e8e5b00c203ac8bd8ab31cad03ae0088daf1cc20e5c01e804b050a39b41ff827d1cb6022412f8061044641640088daf0d7a12f473540e180960a1473683ff04fa03540309059002236bc2b5857b03fa08040708e6501ce398401e8323072e01fc2a840e7865233d490540e19cda396c0088daf075a16e42eb807f15c60e5c73091f31cae094455d407f8022088c6d7404b80ce01b40258e6723463994070807f1cc503860258e6700ce01b420280d70056161c0a8407f9cd6012c7338061008e01b403a8e6d00fe099c19383f7011641640088daf00b6011c036873d0f8e46cc39680e10f3e0e0c728946305960aec0b340e184ce41640088daf00b61abc351856b20564f8c72b407f897a061ca46404b80c20a2c0088daf0096398c03f856b0b0239b47a880e1044600446d781db006a00f401d82971cc1038630e83f1002236bc1cd90590d461ab439d875d0a0901fe0258e6300c20a2c0088daf00da40ac72b803b043e076c355870d28ce01fc10382eb10f501fe0258e6300c20a2c8158e57002236bc10f803b03b61aac38694671cda4164215861b00fe396c070841480ff098403f40e180ce018414580111b5e01b440e817b1d523952025c06120b200446d7804700da161c6af8e571cd600ec10f83f301c239b426a82670c3a08340aa82bb097a39a47908e6501161b2c02540e18b0e01b4206829880c300446d78e5d01c2018473380e71cb209dc2c3830081cf00446d7821b00c2399c72e80e100d200446d7806d01ce395c0af8e5b030203ac732809301ae09ec13c8e6d1cbe0fd475540eb81ce395c0af8e5b1cba03ac0c080f900c2399c0708069002236bc03683ad07de3aac72f827901ae20f42bc857f0bae39b42dc883e830309a404480611cce39740088daf00b60fb475581911cd5057e07c80611cce39740708069002236bc03692450302430c204861b1cc2399401e83a10851039e0308e671cba038403480eb002236bc03680e681f301847338e5d01c201a407580111b5e01b41078233045a395c72c80e781ce1a8c8c381ab1e82396c736840d2489039e0088daf01ce4862030ce5d00da038420280f900c2396207cc22d04ee161c43d40618c56038420280751cda01b403492451cb609b407580f900c20aa207cc1ad002236bc036820f04660a6c0f68e570f2a461c01d808f0d46394c84c86eb08c1038607580111b5e398c07c80e100ea18ac73683911cb209c41ec806105ce0aa472b820f007606a412081ed02be461c72a86a32131018613a8e5b04f2397c0088daf008e01b40b0821b00c10f661938323207239921c8c0e100ea39b407c806d00ce08b413b887b2472491473b80931cb639942dc880486530f74220424187fe14249dd81ad1cae2a9472d415f802236bc1ce84450a5639a2070c0f91cc603ac0368e6702be39940708e5b012248e472c80111b5e48943a186ad0736039c90f40e18476057c7328e63002236bc733839b01f201b41208e59045a1b9c07092390bae2204736424181d600446d792250e82459410d8e8682bf399c07c806d012648e472c8e6301d6057c736827b01ae008c12083f1002236bc1cd80e704d21b3a0c0c2750551057e0088daf04e2086c0088daf01ce48aa09cc011030103e60758e6301f203540088daf02720aa4110821b1cae39640ec8599208504e60758e63002236bc0af8e6701ce0e6c09c840b1cca48943a186ad00ed04e61f68e63002236bc075815f1cce039c1cd8693106239b476b8e591cd604e426d4297a4be395a0afc0eb01f2035490440f9802236bc1078233045a395c72c803b01f239b47a086f5230e1d0c35181db1cce100c7358e650f3e408c0af8e5083b70e6ca2840f9802236bc01d804700da01d47338e6b01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x582009c1af1f69003e00580d9002236bc02d80071ca2061439e919f0576011c036912d28ed0036006874d0e7a465c35191c90006003c9cd807103e639841cd856b21ea398a006c00b0202399c0038e5101b200446d780890012396c09b90c3221e3984354939a800f004c72c80111b5e086c0098e59001a461c1ba82bb228e396c1be866f0016001c07e8e550202399c06080111b5e4dcc9f781a7092a07ac73480b30a4d004e0088daf0016001c07e8e5506ea0b2c72f80ab1cb6113c1019372801b002c00381011cce0df406c80111b5e1a8c0068e59089e19ac0098e690932125473191450736017488f820f00ed017600580070202399c07e8e551cd6148c0068e590dba03641db401386fa002c0088daf000e003472c844f0cd61a8c0808e6701b202f405d8047074a07bc9cd8e571cc2453c0d782c91f69003635180111b5e086c00580070202399c1be80d9002236bc92d8e690932398c1cd8076800f0df40038e63093239a472e805d1cb2098c0088daf0432002c06c8013074a399c00681b50dc615ac7b6401386fa001c7318e6b093239a40088daf1cba017472c800b01b20c14370875b001a399c1f9851f084e10b40768fd90c3a1ec2006c37d000e398c73584991cd2397400580ff1caa05f4290819e800f397402e8e5904c600446d7821906fa120c00386a30e76461c006806101d607b4009837e80c30df424180070d461cec0068e5d00ba396413180111b5e08648c3804700da399c1f8837b00260b1c0f5400d800e1a8c72e805d1cb2098c1be8483002236bc1cd8e6701d60032003c04700da051472e805d1cb20df424182bb1cd6098c0088daf0432002c1fe806102fa39547e48f3d03b6056c003807b0de9018600580d9002236bc02d811501d6399c1cd806080bb39741be800b01b202ec0088daf008e01b40a2866f0592088c02e86a32211018692b800103b5017602e8e631cba01b402381450596397c132837d090601842b5800d801a39aa030c725002236bc0368047028a088c1658e5f04ca0aec00580d90182016c8158e571cd60ff425e915d200e0c0c72d8e650cfa5134736405d80da011c0a282c906fa19bc00580c3093a01f4057404b84520812006c3fd0e76002c06c80111b5e016c1c08383073600347e4836f0e99002e023806d001639ac0c38e51028e002c0398e63009639ac0c38e51070e022a025c0731cc600446d7804b1cb2002c02e8e51030a397c03680691f7a396c05a86a3230e02a202ec05d00ea399c0f280731cc601a4030804b1cb2098c0088daf0432011c036814d057602d43519187228e07ac0f88e5b000a15ac04893c706f2035c7328e6105020c9473640b580ba01d473380731cc600446d780610096396410c80b51f49017603a8e6700e6398c03480111b5e01840258e5904324164036805d1cbe3ef472d80e10ad63a1c8c386a301ce126492d8e6881cf03e400540e1801603e4045c0751cce07940398e63009639640309059002236bc24c8e691cd60e9428f8f21060a39943ad842701da3f6202ed1af001701d473381e500e6398c03480610096396413180111b5e086482c806d00ba396c0708e61007a0e8405a86bd0d46022c00591871cca07ac2048fbd057a397a070c0731cc60cb402e8e5b012201d473380731cc601a4030806d01c20e2c7de80d70712397c140838481c300446d7805b00c241640258e5904c601cc73184091cca086473590070e0e01d4733840d1f3e39b202ec0751cce07940398e6300c2012c72c8263002236bc10c905900b6022474b873d0ad6471405a8e61065a0bbc02e40b5807a0e84a28407580ea01cc73180111b5e01840258e5904324164085856b21ee398401e80b523721d4205ac0731cc61014085856b07160c8405a8e651cda01b403480e701c23ef472d80470f52134c0c18e6a821702d47328e6d00e6398c202806d00d2039c0708fbd1cb616e40258e59035a07940308263002236bc10c80471d0e1bb437a91b50e9e1cbc12385eb0c3611041e883b509a6055c08540e7816a399404580731cc610140f2806900c2012c72c8263002236bc10c905900da046474b80e705290466030804b1cb2098c82c80b51cca022c0088daf00b607940398e63043215ac87b8e61007a4562073c1e500c2012c72c8263002236bc10c9059008e01b48c482bb05865232070d1af1cbd02d60398e631e4215ac025806d00e6398c03491a300c20a2c73680b50512397c19a8093080a079472c826320b2011c36c911509063fe4728849d207a1a3c0198035016a397c0398e630db207940309059009639641318e6b0cfa062419a8405002236bc10c805b22b23db442087330af902d60398e63066a10140f28069002236bc030804b1cb2086482c806d1f7a396c86f8f210ad6039c7438f6b1cc2461c01e86a3096e0e8c734849901f101fe2bf8fe480e7011c0368073016a01fa039c04700da01cc15d948d00e6012c09e4073809639640398e6701d600446d780610432098c0f891870d461bd43a180e120b2011c036806f000e0e0c241814701f3517472840e1808e01b403fc07f023e0382075c56d01450386a3080731cce01840258e5904c6416416880a380ea39b203fc06100963964008822a80e70db4030804b1cb2098c0088daf0432416403692e302320e6c1f88e6d00e6) (ReplayFast.packedGroup 6 0x179c6d441f98bba177c6d041f39b4e36b42ed8daa83e3101ca4e41ef82b213820f6c60108a5079629c922924923fea0edc5dd245a213a0dcc5d50b9e0a0430b41b7a11a187a039c5df00e506d60da84b91a2106d64af84b312c106c68ef92d91311051623b8144835b14ac8e6413f827e39c473941ab86d2128a0d4c69b1f41067e2968bd90a5d06462648f4a830b0ab415c418385ae0b6414180de830308e40bec283041905ee15787a282df072c3ba8711259a15620b3c0130c7e3aba0afc0b90ba9056e05a8553225e22ba0abc4571c2900462a28013033220540d8805100210556332860b0d0d054632b848d0ae504f671883d71c5d04e609c813d15d9051602b923f06cd04fe04a8e711e9e095c7b04043806e01040218df680fb01f41c4413d95ea04e41a38ae08277095c12990048273435457a411f919626340918922823b03c405241198bba4c1a08bc5f52329045620183c6821708fc97940fd89720dcc951914281f316fc77382f081db00c4124824f05022802075c3c10821039e2fa868881c317e437940d986b611fa05bc0d9016e19343278647048a1a241858c1c816f02dc06cc649136102de05b846d0c16183432780d909420674426886710ca303c187872326490366326864f109a307205bc64b0c9e213461540b5805e007c09540b38126019c142927c815f13f46b240ab9a82140c6b540a99ade350c6c240a3a1e214b2045c2e5124d01ee31d864305ad01de1b9857480eb34541d08e3a80e714e41f040719c3a0ccc2e7406d867e3182030c2ad0396506411f91a102de0ae202ec455281d012e2ed861e808f18d429b83591d3211fc0e192b0807b08fca04401387821752008c0a1018203d4893824a801f2a5427b929e801b2ed4956400b8c8218e416a4009850e3faa003c2bd0605001624a849b2289000e307861708161752000c0050576002472c80071ca200040058003229e395c7bd8e5b05424f22001c01100060004006800a800b0044001800100160014006ce5d0206099c05140058012396400080071ca2002c05e80bb002236bc023844f001a397c0028e5b1ef609b472b8e6d229e06bc1138591058a003a002c00d1cbe002472c8005000e39440088daf0016036402381b71bca394c37780350076395c11381d6801b002c0808e670012396400280071ca200446d78001016e02cc06c82731e8a39b403786a30f4a220a004c001008e09bc72f8117000e3944160800104d2396c00582631cba00140088daf01b21bbc01e803b1cc2430c72b4005802236bc1678001002236bc0028e5f04ca09cc72e84d91cd9001600080b7002236bc00680050dd1000e00080b7001600446d780fd1cba098c1328e591cbe000c006821f000a395a001c001001603f472e82651cbe098472d82671cda098c72c80b3000e39440018e6300121a8c955948a8013002c7e480111b5e03f472e80031cc60e6c06c8076800700041328e5f04c2396c1338e6d04c63964059800b01b2030c05d80111b5e011c2c98ecd058a0b3498084832212522c351400180160004004800329223f22004c0131cba00446d7821900123962001c001002201747328e5528c2398c0038e511b5e012c72c80030d461b248c386d91e42120c2b594850f2501761fc8e6a800739540258e59000e39440088daf0026002c0818e5d0002518473180d900de01840018e6121ee42bc2b5848327f2443c3c9404b80025184731800b018207e40088daf0026397400580d9209900260098e5d000200446d7800920d9004e0009495001500260d7800b0182083c1038d5f0b0204ec7314005801603040d7820f040e19b405e80bb002236bc02382c51f6a088c730811d1cb9000600580bd017600446d780470012000472c8005041e003416282cd0446088472e8e57035e003e009811d1cc1003610780071ca2002c06c80c1002236bc10591511cae087c72e810101fa161c7338e551cc6514c2214005800a001c728817f1ca600240238de4800b00240008e59000a001c728800b01b200446d7805b22b2000c01d91971cae0aec0254005808e021c08b40018012000400786a2800304e400580d9002236bc037800d00020012007c6c9000e39440239281022d003600380f8800b003472e8139000e394400580d9018600446d7805b0e9a1cf48ac8f9d0d464724002848300ee07b41b9856b027d00360038e51001603640088daf01fa39540bc8eb48013001c728800b01b2030c0088daf00b6397c0c2805d1cba040473380091cb20b0c1a1800d1cad00260038e51002236bc005805d1cba03f472a800f1cbe03648a78e57007601b43dd806f0012501a036c0111b5e453c72b803b0016113c0038e510202399c0c280d900b6083c88f93c90372396c2c29471238a3dca02ec00f002236bc02e821f043201b472b81af1cb1017600580d9002236bc0038e511cbe061402e8db31cb1017600780111b5e017401d8e57009706bc00580c1009501760038e511cbe06140088daf00b6002c06c805d22b101860088daf007a018202ec00f1cbe001c72880890002002472d805d1cae06c4036940700c101b600580c1002236bc1078219040a3962030c00b01b200440378dae80bb397c0088daf0012001c72881850016036415f805c801f003c72f405d826e45bc9f1400f801e021c729804700da)) (q (ReplayFast.packedGroup 6 0x19e6258067109a2faa2bcc4ef1891154627b8a468a1b152c9c344a78db24e1a12cc2591151123637d932684b309643be4467805a119a242c4f909da31d21a9cbf5171d08461af886d08fd04f605387e3009e11fa098c0a70fc601440cc412d87821b6c27040cf81721912066c65d0992032a05cc0170171032e00b8e9100121a1a05ec4cd0cce04d49b7884a80d3180442c406785c22e0a032c35308f1018e33a8fd310ed0096086814680472f940a34021827a36ea00bc0cf0196131c06780cb004618ec00b8021025a04ac12f87eb0f96197c03487ef091a42142588f308047033c065802300ce018c01080170cf2132409884850fb61fbc3f5802500ca02f43e785911baa0adc70040bd8196008c03485a30b5242143ff87d5039640c2032c0cb0fb6008c0348065017a16a43ff87d503963d4a05ec02300ce019482487cf05a60c5c2a840258046032c06680bd004a005c1b3859b0b4a16a484287cf05520842242c0cf0196132424640cf8a1a032c01180cf017a019c03280250042005c25385ab088a1214435857902620d9c3f285950fd61f6c3ef87ff06960adc3ec450d819616a4253c585090904b633b80ca8047032c00b8023025a162a246c87509ee205a13cc53d23e904b62d481de81972024096806900ce01943ed93b51f5209e49d3866f019612b4253412d9012005c010812b00ce01942468fa904f24e9c06584ad08f6160a065c06700ca04b416982f901960a8c03485930cda165c2ec90d0891b4ed43ed434f86460d3a096c58d0f9d032e096848d0196005c256858d00ce018c011831f10121f6c3e782f9276a143411c8fa90b2616740ef40cb819602f429581a4891b20242c680cd017a019c0318021002e04ac2dc87cf0f9608e405087d50fd61f9487384bf091916e60108017025616e22ddc685063d04b62c6812d277a20242dcc06300ce01943e785b9047216ec23f8279276a21522ddc02327cd16e617087da825b04b43f2858d00d2019c03185bb00ea16e43e745bb80ce018c3e584cd0b2a15e482485b99b6208e22cac06900c620e47978f29072e37422c6c595041e216c2c582df0aa21634438459585ca1f6a2c9c809100e203491a88008b23088410d90028b1b0c5c9db458b802e008c0eb45518aa2086c7d7421180d2019c0318f891f2e386c1088df88b0b15e482445838fde12cc3f5457d8ee63d922bcc06900ce01942bbc2791d7d15d629c83730aae3d647fd455180c63ebc1098217842e37d229fc8790c7e385210fc21f1c1914ce1708a0a80c31dcc3be871f0e0a1c5c03045278b9e175414093ee8a4b28e469184f7151914864f984f3163d147e5b08bd28a333a3c708817102d239f212cc70504b1145e04b80008a27451410645118d0e0c52043c0872351022604480871f65143e41288270bba20b2284d0e108fd117e22f937e8a0b1914231c46508c600ca280c22121310026345852f001214b2272c4f109f2231a1ffc43b0c5905e66c48d530a06367a0bbc1791e9a05dc7a3417982fe05e47d143b7876e296c2798cf280b7039402d826707fe456226dcbfb18620dcc60f4253a0123a94129901689b31c4c6c644d589fe13f464f44bd80c6012431844b7838e072459344a589f213d451f44a388ba129224fc4f912e1126e485890f120e23fc89c88fa891b000478f82531e45122693a84f709ea2972241c8cf0246249a236cee300011186080844483f34bac4b641f383f207ca229c3e7212e0f8a227c6270fe5110e2748a88885b10ac29c916a885714e442444298782114a03ec07d0b2d109ea07863f1d3110662768bce8823444c532440d8d52517a204c3a3072a3732202c91909ee22da200c99309ee23421fec9af07f313b446843f3916e0fc6276891c87df009c09543e18c0a114a141c07b050609e2099d12502650f7e06d8f9887b313b45e843d79326234409189288673130c19c9072877b31942798a3a876f13c427c8a92876b34ac538439189ee4a4a1c3cccf226605821c2d1d31d024f341f54383864a06ae22e81ab09b90e0622e81350cce2282093c107024d0dfe8e983ea835711740d5813486fb105410682850fe50dee45184dc86f3117409a86670d1649941bac193199d0dbe1a1884a86db04d41a8c15d0a610d0e1b481348673492c09a433588ba091409a86671bde0da4255884b0c0249aa199c5f50489046e08d8164865b13e453f432b88421074670400981fe0022194c65325510c961de8d4886430fdc43141f1820207c205bc51b016d0c16046923a8607084c9ce43018cf64cb216ac67305a90bfe22a940c85e30acc9b142eb81d20bfa173c30d25fd0b563248d5c85a306d499a42cf85c24cca166c32d066e11fa163cc91194e140c65042c38db242bc1f3429980aa44ea14bc12b025e015c7a540ad8582086c37780ad0bc10a56029832f07be0d9213ec403065109e631d916680eb01d468a839d07320e54718407580ea09e41d1839f1c7109e685a83a51c5901d603a90b684eb132429642738506082a134d30d21b9099617d9234836f177c0db41c184060702130c5df244e48a212fc4c908f5091e2a18e98848702d41b24009880e0022120c19d001209120cfc19f08f108ae0299216844f0c74316420588b202d498c407580ea4312100ce95088214b20fec55920f206120fcc1f91b4a) (ReplayFast.packedGroup 6 0x1ffc53584f514b11ffe27b84f919a11da63b487fe8a23101c288480794620b8450d4805900a29b42798d26900b13bc27b8a929003232427c89788fff334c27c8a6c8c2b101c30a44d9a4a213623fdc53d1df91fe65bd8e7f1be63e523f2c7e50ff11f5632587d4815702ac27f92128ff3333453347d9904629a23d2c7a50f3f1f64279879e8fef1fdc53884f514bd1fde27b84f919ad1fbe49984f711711d6e3ad8c1109e628923f5c4f309e2278a3f2c4f7250d1f7e0d085308fb7218449847d9944613c4514473b8e761f643ed82e1141d1f6e27c82e117411f6627b84f505c2283239dc73b180613e4512473b89ee13d451147338e7613dc39947678ece3a2c57947d58c9a193c61147cf89d613c46b547cb89f225ea1bdc63906f51f2627b8a2c8f8f1ba47144129a0e602d409447bb8f76296c2758a868f7713e42768ce8875f0ebc61f47b786ea1a2a3d8c94105c2249a01ec92516462e2c01e8be88f5f28342758a128f5313e42768c068f4f236417088d68f4b0b8495c47a393c213e456747a188aa13723cfc4f918111e561708a148f274eac3e04791950213ac52a478f825e00023c6c19d0c5e17b23c2cc0d05c22eaa3b4c4f709ea296a3b3c4f709de27a23aec4f709de2a5a3adc4f725491d6660984f714551d5e0d7820686f718fc1bd86868eab1fcc7218607078d0e461c8929d141d1906320818286230c442ff8c248e5b0d5c396475388b61d0a3a8c23f283221bc2e0474f847a49ac408474d89de26423a1c1d503a600ca3a0c30705a51cfe21785308e772b9c27c89e48e6713d44f1472381a202fc15441958c72190431f8183021a051c06881950e451cbe58384ef15f51cb62a1835f0de51cae27684f919c91ca65c784f914151c9e76a8fcb02d63fd2392d05326ae1742391c549040e002a21cc66f270110c621c843101ad0c4e33483130d151c4e4648979012e2412385c4f514ad1c2627b8a98852f0a5c77740df80f6037a255c4550955136626c8d68837f06fc2e947079d9e4f6c85946ff88ba4d0a37ed42712411bee22b86448deb080c26b4049809211fa379c3770c150b2632182c909551bc627c84eb14c504a617f812886cb502c23d40bd897e02f2094c36502511bb648c84b312351ba61d68dee8dc3115c370410f821e0592372c2a1063d1b8e27b84e915011b8695b92308dbb04840c246db85e24d9236bc5b90c89175e4fb84f91671121624285d714811b5663e84f914911b4635f896c831f063c8a981a4833f11540cf46cf898604a20cfd0730986067a366c2c709fe142c64946cb847e1e12362c2fb0e3e4f640a790b2823308fc08c46c38bba4c9a306c6030c0a035a073c0e7061a0c3c2fa82a70c191b0681e824e854f0a9c89b46bf925e0b8448a46938d560c7a299c4cf1ddd0bde19f93b080cf019c17b88bd09e613b44b280cd12c50bde35f853305ee13cc65582e117290bde03386bf0a6625b425084f909da0aec4b184570d5e12b434987ad0e420b8426f814f171e2e0c70a82af05ee2c5c11f89248a6714cc52546bf909a24ba35ec2a10536035a253c0b1063d07b6300854b03da199425346bba7fa1a22358c7730eda4c1a004c0090d0d1abe7779405052d1ab632184d68baf13ac51e43db831a052a1e9c0b90bad00860108e4107a60f6c6de46ab861600542f646a78c261a3234cc4c922091a4e9f0867480fb18fc321807c8d1f0d3445e466b854e17a434646358346035a284c0f30149005e00b85088a0b005c2824463802e118a004c0170011117e00b845e8533005c14c4241802e09020afc01702bd038600b80e08c63005c8d140b1802e02c230ec017287d183600b8e328c17005c97645fb802e37ea2f7c0171df117b600b938c8bd7005c9c845e9802e1bf22f2c0171d65178600b93668b9b005c9bd45c9802e4c7a2dcc01726b1165600b91ac8b0b005c3534465802e44c206bc01701ad00ce00b803286ef005c870434d8246245213fc34d12b902f627484f518e9019e05e827f06ee28fc6428067172216ac56d859f190e14e40e4855905be2fdc59d811700c232221bbc899017a09fc2dc8e91251617d432e83770b0a1a2c2fd85830326058423283868b07137c99d84e084ff02f444c84a504fe28fc2c184f3190509fe44c80bd094a160c2dc40eb8bea0f040758879037e18e413f80e68b1b199c1b740bd913202f425285c90b1a16522e4c899094a02f42dc858d9d2216122c5c4f7117911be237816e817b019c44c858b094a163464685c9002e213460082af110e18bc2bc8cb9017a14e4217938d1df21a3431d8b430bb2137c70a814f1dfa32fa2e4c4ef195516362c68c8b094a162c03388990b92005c4268bff055e22143178579196e02f429c842f1df24e3431d868d1682137c70a85d9029e3bf465e45c989de32a22c6c58d0b8f16542dcc4f709de290a2cacc8309e628fa2c9c3c103d9163600b858b11321294748862f0af202f4217858d1df24e343cc879b0c76191c333868d0f121ebc70a84dd0bb219d41d69327193102f642680bd0a59163600b862f081e10bc30f938d1cdd12962c684a518e1163627b84f51479032e06582010c7649822c5cc8509ee29122bcc0170cca055477c406780ce3114439889909ea310c2bc8585802e197440f862f061e3be497a81ee8b0717ec42680bd2519))) (q (q (ReplayFast.packedGroup 6 0x2f48724b9181c217425c1c04f07d52dee1b490b296cf18b48e0823896c345a492a809896bf26a427688c88c1b18342e84b578cde0dba025d14900951d7629c8570876b1d741da4b478a9650e25a0c6d90a192ce648084ed11692cbe48184f31169059e11d814f02cd0ffe9ad83fe895312b425482d096471c2c2ef8768962f176429f4b079e4248442e74afb81aa0832579cf771bc20e5c7c043cd879a137256bca0509da2d7a177cf2105de00c456b427f92be09fc4b34a9395f62bcc5494b0189d213dc5394afba14a38941ce90a895eb4dbc8594af387460e5471343e18a960f8487385d495db319c11f8b668c630fac1f4921d01f618c2575d26307d111d61b484de879b0f3423a83ca95572aac27c8d06959f27342ef89da8adf14e42b78f590ab127ee69c89fb18b50efe5678d331a6d03b62a780ed077d2b9e06080c30c2d2b5e2a785e4846b08d403a4acf9a7a34d469d4a6f94de0e641d28e3e94df39241ce90c88887110c69084ed14dd0f161e2846309b9087e2ea821f0b9d2aee46884f313752ace27788c0955b13cc4de4aa589b235ec2738d8c952f13cc6704a958ffa24e2177c38b05de3c8406a81be8bcb4d842e740718bca4d8403848bf918e13c445f4a939c560e5c8564a8f8b021742546c6070d1927de4fb8d2e951709240014a898fca1da438591690fed2a1e87284f709d223120dbc651036d0efe1df85d4914343a47b289c884cb0edc95d88a119ee28dc13287ce950320a41db92bb1fae33da294c4210a5129c61548460949b2934110821b1ffd20ce419821b0ff129366fe82131c1528f65268a3c94a329447634a6793860d2c4c842a981aa030c1544215842a20ca0b5c88910660e5c742800114ce05ac7754a6d98ba06e241dc83b1e520e5c7974a6b87420e6c8454837906e3742533ceff072e3c02531cf871eea377a0cac543032917ce2f9850c94c323ec27c88b492bb25ac4ae841f12c9085628c82150ff10f4e9ef83d294bf106c94d90d28837106c4dc841d12ed288e4d189af0a16276a0fcca2303f1296e05d80c70551296647384e711c92836517831e90272834409441b883610844bf4a23a5d6288a52ac0a9065610849874a539c0e0e547024a5185821f6a527c1990bca390a1e9c441080e18c406483d2949b293470583a3209d29361d2839f1c09000e00185d094931b642bf8e1c850322cc27b88e0843f0a0412440b98ba2174c04980b88433087c7078dff0432406210fd03f043e4002521cdff20660e6c8174a4193ba13dc55a4a3f834617a251ece0d20a20e848314a319462383251cca3905820af47b44a399eba4112518d051072e415a517c0c101a20692515c2230442086c7fb46cd9bf237f41c98df689ab0e6c7ff42c78d9a0b1c26a8cac806f00e401b8000945338641c98e1a941b435c506458b8b16257a092c1010249288e4dd84b5134502be1ac843c815302bc0544a0f8842336a506d223198927ee11f8b52888713dc22149f789ee2a7234fc5db0d3d02a66a68d910a1602a2057cd43015e02a24f4d1172465204e65a8cc0817b12cc25f84ad09ea02f43a78c728bf717ec2dc8852816f121405b89e90e5627d440992a109da297a4faccd909da293a07ac0f520751f3e3e78ce509ce33ba4f4c4eb09f22a2c53992a115051cae3958a56865b13c4275832c89fb313427e8c50902733ac63a92a119c903d61ac8d2924a6014405080c301ea0f3c89446f18de2204c526486d93f613e45a347af8f5e13e443640b78c9a02dc27684eb149d279e18986690d0e07bc20583c90b06278e017816087b30f6450f49e193c2284c2748a0e93c313dc5d949ad943e13dc5de497593ce13a44f2448d8eea1e24246884e8dc71b8c68d84ed14cd25c668784f714e922c627684eb14a513ee57584f913d10ec627d8731076122be19285b8910f193444348ad80ce2e7a452cc1b09ee28ca344c2850d11228e51484ed184d228697492d6913b048444e489f9ad213b454644198832286a44ec33f1d9d123e24785728e6f1404322425184a21cda443c53d01f91a5e96d8696910b0bec8f1488389f222e2440c88109f213b44ba4881918a13ac45f487d89e613dc4c4487b92e612e44ae4875918612e445e48738bba3f5c8f1887d262a187a241c48313211fa6210804a87ab1fa41ea804a90e3019c647481789ee205a3d4c7a927a101ae03594328fb31f6452842c98c7a0b223dbc6670011098632882608a0318f43db403b80761402137c0671965001e137800690df08b4a1d473781ca1cda13cc65704f121b62768ba490d725f427c88cc905b20b452c48679bde0f2406988659d1242ca3dbc6430f6e137a431c34b069225c223ac0d30e0d0cc6322833108ea4e52430c5c90a6121764d684e71371216e26685348feb1f3427687f490b335cc27384ed152d215653084ed1a15212627384f31501210642084f709d2289a420cc0f09da289241fca2b09da30a241ec9f509e62cba41cc99509ee234a41aca2f09ee305a418cb2909ee27d2416c4ed09f2339a414d2d119e1209e4d984f3119120964c584f71191208e17c92ee8f231e4427c8ce2903b342427c8aac902f13d445f479f85c21e7a409c4ed1991203640684ef09ee2a3a406cd2509e629a23ecc4e714a51c2e3ec88230e15202640488b1141d202627b92888fff) (ReplayFast.packedGroup 6 0x506c11c4501862e2dec169443b842a066402282718ce615141af8d6d06ae16e442982710b6619b430587eb08e2180c1004271826215146b6843b180241ac44593a904e2068431a443b887618ac445443ba75209c40d08847034603843164271a4b20c7c18380d708763a0408142158a8a06646b68045042a169c2ce8302842b011442680450ce601c409881991ada16dc09985b321f24494253866d04e2032c0268a490a1a1764302858104920854227c1251115085627e82f906320c248a68161042a2af46dc89f11596048c57e421585ca085450f4071826215140cc8d6d0b32442c39291250bca113c03891f726d6013427e8307063243bc18487f328e6035a27ec31f05a606840ae8135028d0c0e42690f9172a0c0c5d044a78a8a16cc87c8bf10c06181462e82490ba909760a78afe84b7096c12e448f89e62f52022c04505c71e9c17182e512210fb60d08a3e878b068c07043afa3aa4aba022c73b0b4e01121b6cc3509822ffa0cfcbd709822e6a022c19f008a0ebc1b6819f095a01141d7832d1dde3d2c1ab8866875f12b41be845724c23d2c9728dee86db0db496284c117e90db69608ba686572e642608bd4833f1e940cf832b0f760db43d583af1a1230343628c52875f067c27c880686db3b74989432b833e01142ce832b0f0a12841d7835306da1d843c083c505c225021e2cbe1179e2f0c5cd8b7f0a7a11441b9848e86db0d4c25083af06da0b842758c2c86db2f845e78bc316fe14f4228817b17150d4e9738924833f16741b6804506fa067c1a983c5067e0f8e76783cb816a219a1a9c19f12fa0d4c1e58c0b05c22ea21e5c5db110e2e8c1708c04878b4d443d986a10e921eb43c492fb09f20f1436a83d5148d0f16031841d0d3e0e9c550837314f10df63d482e10f5d0db62ce84a1008a0cac3ea826286571a9c22b84df02c237bc4f7802f079649b4205853105eb0c643464263890a098c416872b13ea176c443426389f213ac0318a830bb62a12022c0450f49028e33990a6808b01142d38199033e449405180cb826a0db49ef8160814701140cc85a70b3a067c05190f90195028e0cc912521f2151427e82b51765011602285a70ce6028c2ce867104c6332c2a284570df6099406893ef0005099666784de84c7169c02280a30b3a098c33982648147167402285a7033215146b680a321f20df417a8303951609c414d804d04710bd62ce8199014643e402285a7019715145d040a38b3a19cc02286710b4e06642a280a308ae149c1e180cb0f0e0b9c3f991f921fa0c7a173d03d27ca4dcc18f40cba28a0df2051c54514da1d54601809d0146387204ec4070a5901162d38673008a12b404e84af019613f204ec045013a098e86d82e103a32efc26092f6813b0664256859d0b4e032c4ae84150be101162d38673008a02742e98cca813b01142d381990ce602741af81778a665014095409d88ae15146b685010c8a02741e286850a624f7c253409d8fe61a349fb85ca808b13f40cc859d12ba10542d3820f0be23024022805f8fb213ac2788a7e808b06644ae82e7049200b41ab830310ae0be40b281a70c7a105411d867b0a8a2c1c09885b70d3a387462e83ed0faa19d43d987490f5a1c8419f804508ee1c9c27c8bd107c60cac0a982f4808b155428c87f91112027402f81771e0e303c15b804504c607448c682c11cf51a76342869d066211c440d43038faa2a3418f8e1d051617641814c0f8faa0c0e33a87b30d4218841db40079d0614643fc830324d2001a604c1990f0f0c7435c82388be306641af83570b4e153c18b8319047243cc298454f951a387430383c5063e0a847b343c58342068c2a743638f0e0f7a138d0f9078a0d8a04eced704e215b404e85f086570cac63a475594da2e8406a81bd000518f6321863d0a8a149c3aa83c701aa4fba603c3c110f206e45738a4f880e114a27ec1990a8a43e48928bf10c1213f41248a4e8657339466c832b21b1300e23884c3268901c687c8070980318948788e1c84b7087412d444fa6e6113a5fdc6d90be52fc63f98e1d0492035462e4be98be643eca004be584064d92417cdfd1c02148c6f54219811a0864753882e97a74d7416c46b1847e1ac22f4c6270bd10f9e2e483e70b0a14d22a7cd6d17a5029e05380a50036153a5ecc11d225614d22f4c625020617a22fac5f50cca2d1a358c6b111512f4e304860701ad2bfe157941695d32ba457f4b418cb2079c9d0917e956f0c349cb4a49949216d24eec9dd09e62ada581cb03161313cc4f547eb9682387227dc7eb09f52bc6228930a81eb3b2c07a4ae989ce13c4574497592ea13b427b8af093df1a9c744489f961213cc4f7482187822082424c849113d1a9e06880d3061e1a9a5e8ccf309ce33a25e6c4f311652ed655384f31b1d29ae265913c9453387c5358a2887cf17241f34bb388ba49925b2ca0509e62d92344d1450d112eae1ae8568974b0dcc2b7429da20e0a725d0ca8b01aa29b25cac1f703f62a2a576caed1b35173e2ea85cf0c12439a4aec755065e390a344c20d02fa1a222e9c4cd0195153e05f816089fb007c00e86090c0e09241e385d4883717442e9854f078d0f8e27e8c4e8143106c4ae404fa4a6013c8db80a107c6030c91e46f19d361bc22e5c45709ba137c2e5816103261a32546ca8d078d0a9615283fe817b)) (q (ReplayFast.packedGroup 6 0x2134035410583461b92035c06b020a234a035c0451002163c0c3806b0b6e29841a381cb1dba1eb43ba8f650a9a19b40ff8edd0f5a1dd40e586b302de156419f81210a6e1ab423f4347895a011433982430c7618fc321942d09ad092e29c92d2830f205c24f88c0817b509448c406b8b6e21342db804500d602f40c393690dfa092c197c2e504c7237c27c88b28497092c336833b07861eba125c2631dba0cbc2e587ad0eea174c5614129a7161bb4259942a817b04a40c3406b808a0a8c2d085e5068e0d44400806b049602f476e854d0f5a14e43ba8559039623e421588fa849725bc48788d31306273c4d2837303960d2404b8e9f26523a82035c06b122a12e448d406b85aa01140358edd0f5e092c2e587ad0f6614e43ba877f0aae174c19f8b8f1d9e0dcc07e85730bb2078c5b3406b973e2ebc5e3849d17c60d241b987730ef614e43b5874b0ae601ac1d443478bca0a8c0228673025e0d8426682d10bd2226c795897913160d1c4b345e9808a19cc1b084cd05a2153c2528bd910c63b0a2f2c5b7008a16840948b57150d09fe431827e8baf177c07e45d389f210ac50545cb975213e450c4129898604a22dbc58f05c2220c498458f922e13e445b458785420a6c06b84410fbd153e43684f509ee27e22a6c7cb11951526016824e8a670a8414d801501ad129e151801507da129c18f452785c22292280c2d1026a08f49b78f210951129e2fe80150d5617ac3df424388f60d94121847888b314e45a041418a9a05020bfc4e71161019622c806481cf3a4c073408782fe021a07ec64d01f912765d78be3085622b20c5c18b2165126e4f1926c887349e434343e3847e2e1a1e6c2ab055a2b321e1c45707960f341f14351a2560474298433ba80217cc5f483390db10cc62798a16865f27cc27c8b1885bb50f419d42db8cda150c6b681990e5a0ac437a42c98b0e0b22163ccdf1a12340c63f92a119fd09961e18dee84c7092c25c872884972e8c27c8a108433133c7a542158c7e19020f0d1e11249032e22a843906be0d5c2fd40639bde3bbc7a5832f10cd0116031806f095a011406580bc8383032c97540bd90ea13e443d40b783424962053c45704ca1bea031c04500de018c256867305a21d3c05e406f80de2134022406f816e0114053854300de018c9bc81410b3216741458a5b26d21cb41f187bb0f5e3f5c8f040b780c6029c2cc806f05161ffc3b48fd70fed029e0318045016e029c18586690d75029e03180b700de0a2c33980a7150105de0a3845b08fd029e037831702ee018c02280a702660b5405b806f042a115c26f8369045a0b4a0bbd067016f01bc02280b70c4e465205bc06f054605dc0378317008a01bc15180a700c604cc05b829f054642cc1b482d3040e18ac0168350814f029c665418d831a0b4a053c0a7063a01ba053c0450ce6070437880a72641070603781bd8c5614c203ec72d00fa0502037c06f0b3219cc2ce8de300de06f403180450a8601f40a0872d09c642043e641bd80de16740c3c73305ca20220a0c2b1038101f633681e12026093c12690ed0d8206f406a877105ba127403e406f808a2134037413785a601c6158820680df018c037807108761ecc35083b7105233dc2ee80a10c3d01c603785a702ed01be0388063008a04cc16a8141042a01c40378dee820b13e44c1406f80e20864031804502660f2c7678d2921660da43f1838d0282083c15d920b07921f7c29880d502c20c6435c824d020a092c09f8db7006e163c03786a30d920b6c09b8e9d030e41ba125c60f0936175a10cc14120cd085613187ba82830114038813300c6169c0a08def016f4da476e87b30efe1ebc05b91e082ef4ae417284fa8197115475b8365019505068fb9376826741cc17f84550986032e21c812a80e301c466540a78cde032c0a0884a80e31bc4038867300c615a431c8549049e4ee41b480a71096133475380a9916a13dc47e40718de202a403880630fc604cc87c80450ce6279c307824f099a3a9c79b8f3f16461fda054c071224a032c378407180e243e403180450ce61f8c0548311232a0c4c12585a7040e1334740821907da17a2054c07100c60ffc2d38fc50fc604cc87c80630ce6093c2668ea71e6e3c8c6e982230e6501c60228b570de1018e03880450a8a08540cc835706be35b42dc806310a64baa031c063008a19cc0cc82150b3a16642a283571ada0d7c2dc885314921bcc3b886010bb2182c238820302ee00b43368331026205949a982f90632453440d89f105ca287a031c045109a01142a2821503320d5c6b6835f0b72214c25385a700e205dc67b8063076e177c3e7406385aa19d43d986a1216202a4163861f00c62952253c07102ee1ebc1728ae882ef19cc0cc821506ae35b4022835f0b721514429807102ed10ee76e9143139d09c63809352842b332c038c199008a0854256807104e2169c293830388ae49841004071808a01c40cc859d0b4e15146b6830280e319cc022821500e2066489284a701960b42045c08b11dd08562a281991ada011410a835706be16e421d85a70b3a149c37d8669172a1e1c280859d0b4e1514022819906be35b41ab85b90df619a492c831f060e2a2c01681612165149e2ce85a703320d7c6b683570b7215142998b9514da2e8429380d3005a0c5c84745338616153a293cb9514da) (q (ReplayFast.packedGroup 6 0xe0d5817f1dba1eac87187b30d421dfc324820f00061f5c3e9813314c22ce447f8157121223e443992a11216168448340039dba1eb43ba8649109a04cc1d883f303960cac7b2863b0c7e190c36d81fb0e0207fc450854d033e000a1d8cedd0f5a1e2422b832b122622dc27c891702ae249429d823f265637ba0d5c84d03550e4622b92b700d610d41c0c35b170603620d5c17f121e24ac09988d3035613b43d689b108ae0caa1bfc98909d2269a0bfc11902fe507427382f789e623120bfc84d02fd070647a82e511a905fe0bf84ad0381070e0ff929482ff115c2aa81c303b24da43248edd0f5a01ac0ab81e102fe4c5c1958685158d070e0e182f702ae2cbc76e87ad0f12115c195892509ba0eb41ff86c7264e168411f85dd17150bde55688d28387155403581c30dc24adc32381df005a04ac17b8ece86f307ec11c436d860e218210fc3c1224e205410f801d236d0dae52c82e5142905fe4ee82e50a41017e02f817f152d0d3e1dd81be868319b42a580eb043d0cae3ba816f257e1aca149c4f30c2107de5fd940083db23ac172892283bb1d9c172839083a300a400c81dc835719d432689a482f719b42a586f309ae190c1b2411990fa2acc46340eb805a0ac40fb936480db0d3c149870d0e7100f6075806d05c200f408c817b035612b40e88381142906ae17084a1123612e435f417b8b6e12b403286bf09722f1c0d583d8823303ac03682e1007a19cc08c84bb002a12b43db86ec82330cac5de40eb80da0b8432785b7023203ac33a87ad0f12285422b8157124a13741d686c70bda13cc1f140eb823216dc0bd801501d601b417081ed0d7e2494250851b08d2193c1e8867518c21eb419f834107f60fc41d841ed80da0b842db817b0232193c33a87ad0dbe12840f683f10c8103ae2db811900da0b84327801502f60dfc07589250a7619d43d68a150f12115c26e83ad077216f42ec85be81d716dc0bd837f00da0b840758a1482f700f4051411980da0b841c8836d00da0b841bc892507da16dc00a853b0c9e19d463087ad02320dac3c4817b0c5e15e42358b1b02162eda1f6c06d05c216dc1b6839106ff0fb417143798b6e0db403682e10dbe27821b6c06d05c200f44d6406d80da24e41bf806d0bea16dc3ad8939007a028c0ab893f06da43a4279883d0396281a1b6c64708321634122837915ea1624255406d80da0db220cc64d12690fb621a84a7252101b601e8419127e1fbc35784ad0b6e115c9c784e3007a028c31785ef07da191c03683fa891b13dc5bc446f8a660c7a20cc5b707821b7c5c08def0a4d0dfe260892e807b0dfc170803d07e50dfe01e836d917213b449b435393c20b944ba432b897e1afa14ac84105c227820cfc2a3086a18b429685d9078a12b4978914c8233286c27b8bb8807b0b8c19585b70aaa00f408c82e106da24941a9845709ba0eb420c84ad1e96499c0cf829525650db62db83c10d3d0d4e170839082330cac1a9875b023212b46f78f4b0d7e0db41d6833f0982203c619411986563b743d6811910790d4e33585b6807b0cac2db835305c20dfc492803d0672115c26e83ad083212b499b8f4b067e203a20ccedd0f5a1eac3c486c3083100f601e84ad07061bb201ec9250cf63b743d6836b0e42221401e437f86a60b842db83c11bde3b441b582fb0dda1a721b5ca0909ee2e121a9c20f065616dc1b5837f1dba1eb43d987ab0d42438c1a98119166a2cdc422884310e504663c4877509662dfc492811916ed0d4e76e87ad0c9220d441890e906a6072c5bc437f895a0e0c35f84b912690dae2db83c11bde1fba1a9c77509ee281c23786b286570b8c2fc835306fe0b84492839108ae13741d685a107fe12b41958f4b067e0daa1ffc6d3091e28621bfc5f906a620f43ad845709ba0eb42d085b7064a0dfc3d68edd095a06ac86d437f8eea1e241bf81cb11523d9461b437f96fa4a144924353854616dc33d86730aaa10d42fe87df0b4217641ff8453077202cc637831f06fe140476e87ad091a0d4a1bfc3390ce21b8411c878706fd1a1627989de8bf316dc2fc85550ce60f04a0085b08bf316dc33d82a30bf20f04342869f85c237bc1c8469d962e4532342c5b70cf60a8c2fc866b878237bc3ad45f9802a10d42fe87df078a17e47d643e387c62c7a2f6ca09047e27ca2dfc2a70bda1a321fdc4571d9e137c317857913dd0ec63c4853b141227cc508823f02f611442df86c707f60ec21f6c43507da17f2320ca09140e284c50c8a11055e2bc231ed2910b6118d621a928f1dd2068418d866a87db0fb429845f7886a1f7c2fe83c11da217dc2fc84cd07cd18063ef81ee8bfb10d43ef905b054e18b422983b908c917d645184f30be917ee2fd84e709da27fa2fdcb5b09e627f22fac4e7144d17c62798a2c88332e2c3628418878b06841e2406180c222a22f4c0611ec9179602a8fed0255174e93993be86f7115c1bd8736893f33d49e485f480d71274035849f109a1e7a24ec06b008a127467645cb99de13cc52b449d893a172c260806b18ed172e2e5806b12ed172e03584e4893b01ac67b849f093a01ac76e87ad09ca155e0bf87750aae13cc02f84b313f1155e3ba8b4919c212ce0b7889d0d65127e03592b8893b01ac665432f8bb22d1a035c06b065d0ea63d782e5068f22cc27688e4865f0cbc2c7406b8b6e) (ReplayFast.packedGroup 6 0x1e440585ab00f2032406380c5017600ac0138019041e155415d85a3227a0e2c883840d098e1324095888d06ce1fb40488613232a031c06486130aaa0234000801900560d9c014808f03be010c06d850f09ee0efa06dcdd701b63bd477086ef1bad024605d8019220e031c0138091210e0f4c17887e6881b01e42d58c811d22017a1f9c30b103d0f0e4e9806111a10de627b8a1c86eb198c26380eb0b46213429384c7016e198c0758533096618bc00d80d703be0de2196c0a120490bc641d8836837f030c1dd8a4f037d0ba60a1807b1d7d04b61e08e1509c218ec3219371025a0b5a01fc43d05d2028438d90a1206a3b4c79d8ff3237e00fa152c023225e051a135c60f04d6204c57982a505d2463c89642a59f823eec1cb8de8853b058c011829c809b198c2d591d3045e18c402682f100650a76174929b07e61c64364832d056e0a7201dc43d0075087e94d821e8237444c33180eb0b4608142a9811b097e029c169818b1f25046e2d582a5063e1b9411692a70132140408d921d01a6145422942a5945e445c91983cf054a02fc22942a58b0a1a4214ecfa7225a3d5a10fc43d05d2028438e90a1206a1034723417f887a4a6c01dc2e901421c747f990351c8e1aa401d417b843e029a070c0d701c247dc0df407982f605fc001829d06ea01e45434099a6824be203cc4c70cc603ac2d1884d0aaa0f0c183830901320c942e483810aa60a9406b81a300f222bc282407980f2027c08143c3898e21342518099045a02dc08243758006110c1e181ff826a2d5c1a181ff252a0dd49d643c380060a7424483b90702041418385c901ae068c42d43b983424c82082c1050702035c0fd82d326a611d21c0c3b903dd0a9618d8530853b003c14cd13d0996299433185a306dd087e31f846b2749070e0ff93ad26a611aa0bfc17b043e12ec001829d02664cbc426817f03860a8c21a82a5016e0d1c22980d5079e00bc25941c387b205fe2d0866d03fe1554997884d07020c1c18485c9062e0f0c0bf863f0d5905fe33680eb03fe05fc0e18025016a0a649d284bd047105fe06c817f269d0f0e0d18530870307fc3368105275a4d4c005933f028e034c9c4859705863dc48c8847e853b115c2aa83c3271e21341c083d9054617f415280b7068e31bc0fd84fd005a006c0ef829c8703155419c845707864e3c0ff848f05670c1c184862f01ad087e0bd8003056619a4185821f0b4616ac35d421f843e4b22159c17b0a9e16ac1c08a9110b2285442e85dd0bf60acc51b426b9c9e40dc7c88fcd214603941354381a226198c07585ab0b46155422b8419064a154c0538645243a0e042dc4419a22616ac2d184e50831155e1e587068a9f000c964817b0006087e95e8bb5043e2d9229bc4cf0d5d05ee426817a86f3441c1bc453381860eec21784528967051c31784b301ad149e14d8317045a002c5454099898e198c2d585a30aaa1c2c3fb87691012153c25285390ca2177c0e593b3151202645b08ba505f2078c321848f13e90d0624484431da20f042fb83410b5905ee001817a8977132489e436d863e49641b644b3860e4a5a253c1df0ba600b40958ece883331dc1db85cb19ee4ae42ab85df0f021e641258a0f0c3d0cbe8dd82d682f705ec2d585a1139a276c32884010b4216ac4e6892911a22aec27684f9026624344d7898112da268c0e585fd0bb22e920bdc17b065e100420c84c7023110662c584b3094e106427b834b1b861dcc3b588390496230a20cc9951232261420c88fc8967263427b88ca894f12ec4c8432f8b46264c27a84e9130226bc1e08ed1068105ee0bd832f0266444c55d432f865e44f4264851b094e12cc4b2896112de24544b488f908ae477419587c0894f146c25389bd136a247c4cc8419120514860e58ba4894f146c27884f31196129c0ab897307da260a28dc9b909e6233a197c9d7125227344ed89a3159e14e4180890d03963d942b7877312b2438c9d18487245105ee33681ff0b46152c26b82b1065e2aec19c84c3265e01940bd432f83fe168c494890d0cda152c26b864313ae25b419587990f820cbc4ed89a30ca621dc33f89811c2a288a280c6630c7e190c36d44bfa6e242ca25dc4f7119d12ce4b184e712c9129e42e929b10b20794a01837308422662251d353091f0b4c235d37109bd0ace0e586b084d30d24134842a83870acc08681c280c3072c030441986e6072c32b85df0add0ffe5a281cb173d0fee28181e485871b6416183e887e346f46e143ed8842140ca0143e3a04240941cd86cc87b315542d643b188620d1c9ad863c868f10c406b920308a50cb6779912d1dbd087e29d81cb08ae13741de83ad055a08fc2ae91ec80bf0cb402f417f81b248c2001c00302df031404981ef0fe9000e0018a87000605bc25681b50cde04d41b484a282df000c543816f109a4da476e87ad0eea1924001855503b201ac9c584f70c2243a42af855903c20cfc29b821e82df000c5438003109a05bc0c3883901521014768817e82df000c4268187107202a42028edd0f5a1dd40bf81cb02de0f041a08f65023d05fe76e87ad0c92072c0b790e923c9000e0bf8003095a1abc099887509da265c25c896283830c6443040038aaa000c0e081ab109a4da43248edd21d21eb40f087750ab2157c29b833f03b201ac10f834705ca0fca0d5c1cb2609))))) (q (q (q (ReplayFast.packedGroup 6 0x132c067c00509c61fd204fc00500861f42002c663000a03fc2cf80df019e19e426484c70086155404f80430aaa07640c38043086a17f409687df0c4e4d6c1c28347050a036a07fc0050cc619e406f80cf0992131c070c0430aaa038427b8611030e22d445d88cf025a0a3c12c88cc81c3230447e81871232252c0968061131d037e00280cf0cc619e426484c70086037c27b88b281bf010c5628ab515aa1ccc4f28061025a2be2067c005018b198c33c84c9150d027e331859f098e0c4c188830b022e0a940444087969e13dc4ff407990be15ca038c3eb199500e6575843c806b155428f84b7038e087411081c9163a13fc71140058aaa44f403c80350072010c03880870996167c84881d90c561d9c048829f013e001418b80898cc6037c1694005800a022452685230425027e463891f136a240c4a885e9136d00160028206810f189c315829f0b3e4de4021855503b2027c14990912226465433180430aaa0aec0628215010e1bec18b8136810f4a6c0448fd51c02403481a90371eae081c071826d07ea00b404381651f4d03163318369054a12fc069830925360e3c7d38e01201a40d4818901f05da0e6c4a3409f8086027a03cd13d00f2132c01c80430e4629941a1845d026a07bc75f8ccf0f7102062aa836104fe0cb203cc079008600e439182a90aaa00d4848937903b2198c88985af0282020402f829308c24a6c0628089040a15ec18283cf0de60d6c1f24079807201e4067409f9166235c46d88d500c223b203cc0430e4615540ec8663222616bc040805f00f2058c04f4081a32a0c2c2c0809880f3010c14940718cc628bc88b924106361adc39182d705a6167c0384039806a010c2aa81d9227a00e492c831f06160c1c040859f01fe04ec26580cf0122036c03c82c5003a00c40dd849706ce040c070843104fd04ee021831f0616167c07f92590aaa07643319113054a0854053816302764a6c0488138827715540ec8091013d03fe04193cd26bd027e94d88b311b623940a98fa6810300e401a913d013e033c0219259099603fc1c280810106006c00f80c302c20f248f88a6481ff155402185af063e076406d857b058a2144543409f8aaa00e418f830b24b2010c0ec8663222616bc02f809f052603fc94d8139a036088c70040ff870a4f34062d29b042d027e01c92590cc6444c2aa80430b5e296402fc17b0af6029a01cc035008615540ec913d145e426c88b805f0b3e057c265803901b604f403c801d00620ac40dd80050c3a0e2c428830b061218640d280ff054e086a01cc043145e445c02f859f227a00d40af84cb0072027c42686188073485c2c2801d040e00e204fc555008644f401a805f02be2904265859f145e093488b909b03b2198c0628139054e18b40d2809f0072124c178413986c204e4808813b1d3d031609780c5000211b412b8f1a82bf167c517804322260cba0a1cf0b0446371a02fc05f0286010c84d855503b2036c3b34143a27a017c26580430aaa16bc2bd8a650592214209ec12f038e08741108f371b91017e889805f0632063202fc663006a155402185af0af6042488b923301e21a4402f40f1a42e0474078801f079e114a084c18b014d00e6184814305a500d601c80350b3e0bbc084845d06863afa084c4110071040e09780430aaa076403c801d006202041b380910212088c514810311790426366882f12c9040e5148f0b069a257a070d011044637da067c0430ecd027e0d6843106320ba2047c21d0442372201cc0350b3e198c01c829f0c4e21bc28093ef011d02262c88e00807300d4206913d0996198c0219259063e0c1c07080c3007214040bd93e5011204f420d862502064754740847e811300d408b859f081a4964331913d099600e40bd8163063e140418380e1008615540ec80ed070a10c4081809f0b72033c0c1810d012206ac2aa81d9253602444598fd51e2a05a47d34039806a045c2cf82ef081a496418f830701c2030c89e84cb08d2010c2aa81d90cc6414c03c82c505960bc400e802d0062069c0dd86fb24ee11cc23890470102057c3128b8925360f1c0488089206a0f447008f15206240a47d3803906460e6c0848734881b167c02183e3945e0cbe18c82e685e3451403c42e78cc60924103818d831a0262124c02d05620cba06dc0db0355086e2aa836104fe0f8c44c4217814240d2109cfcf043637aa0d5ca2b042e37c206dc21d0426088470140918356036a01ac091282644f4048854b0cc600d41248419012244f42a580350492444c9b982f1260615fc20682cc8493010c39192410cc60924380850105cd09260218723062e152c5478098806b02442a5913d0cc600d412484198562080c5e94249806a444c89e80910a96092487782f1260615fc206c57707a7125479c42498a960c7c51782490ba21604166c2d30686299206dc8d5039223d2062cf37285236da01ad13d0122152c0628663006a0ac45f24035a27a0244265854b018a010c33180db061243bc01180a705e2140401a40ad816a0b3201ac16121de132c2a5856b0aaa07642e885d50c06165400f8035078e0e14149929b1c023d5c80180ad1f4d0a4e2aa82930a3d0bc62a58a8e81b7152c18f8a2f2376092454782d2818b00b400d802f26aa1bcc265409180861f82047c3170ba221bc0054079840e466450640438006) (ReplayFast.packedGroup 6 0xa6007800d0116002e01585a7001a00ac002800b076e021c402400b801a2172002c00f0016077400280290016003c01d808f008a1a6c95b84cf02563bba01dc00f00160daa014c00f0016000c58182e50661002e00585a7005200ec00285368017003c006800b012a13bc39782e517710256001800d001e002c0628095098201bc42e40c5961a0b945ed4095801600142d9400b801a002c2ce80031385002e006800f0016001404a80cf0e990256006800f0016001427884cf12fe023468f400b89824cc433a87ab0ebe438c3d9877f0006367c6ca8d5302f24a848a0913f06e613c40a88d9905f235dc67d81e300160252053c45d0cde1e841a1833d042a08442e6400f800a2aea006c00f001a0b9448f800f001a0b94009c4f3116d003600289bb001e001421084ef018a029c66a800d16a62eec14781c50c461e643818d4f047627ec2a28012814f00140078421014e115c0628b65051e188c3cc8711257a071495d83bd06b21b7423f40c5841e186c2da40a7800a2f22040c457014d003e040800f11cd02ae76e87ad0f121c8405540958d3a385400982f904e101be22b866d0a86029c74c806e801f020400780bb0b3a001404a84d106fe031440840958102003c05d84e5283a25dc043c59d06b221fc10293830dfe2192007c84d0102003c063859d000a0aec06484af012a19d43d590e30f661a843bf8087076a203446385df22e648d491484f70c42108c20b8189112e2254686828d0e7a03f403b91c90a8207aa064c0c7001e001406480cf899e02347a585670089032630d80c7000a133c0fc808d087a297a063c0810177000c4d940ab8bba1d42007c081000a000c6c580ab0176003a062cf21047902ee2ce92c9257619bc04680bb0932212a05dc66f068612aa055c081000a000c6c592c92576023c00740958c9a192c6a54081800a186c040889f098202543b3866f000a296422a809f014e01bc1ac8de2814f4adc96a409f80061bf204ac003000a020444f84f306d6077427d808f13d5024e267808c81032134040408f86b20862040c0810b3a00140478093139e13048a187b3012a1a843f4409588421ecc350861f0bb2024c279885919ee14fc5544093898213c427984e708423b748b987b30d42187c31182670bba0a2c04a85030cfa024c04f845d09ba25ec1e089c8813f139c4d540938982024c66e869d1aad02562608edd0f6a1dbc3de81970a51024e32484c11dba1eac87185070f6a1dbc40180ab16ba229c3de8529052230f2047c4f3155e1674047866f06de2f22047c4f308420c0404792df1545023e2818a7c811b01942138753281d020627980031191017e2a28878809b08fc83f400587e6000c002859b0a4a00142cd859f000644f42d189b316120134262866300be47547408ecf16bd017e00181d901021c8c02f8b5e8103000c92c805f154a010a038c3170e460262026d13d098a00142cd80030cc60c640c6857b02122d7a002c005009a16ac2d281d8809b0204002804d03b2159c2b1869b229644f48e7866307e6023409784cb00e20be43ce830907a6058416c85b90ece014441988cf118e22f446988cb084206da038c1d90ac6159c046831f23ce29c4038408da27a198c262808d0f3a135c28090eb08fd023618f872320860262040c005009a44f418c83e3145e13143ab82cc809b44f400280030b5208a42928663098a03ac28081df277e3462021c13904420874711403f811e050a01dc0031091001600285a50057000c4134005909a001433185af00560dbc89e84c514c900d61aa835d0b7100ae89e84cb00564abc0ca8568805744f42b0866306be11c41ab86d6800b000c2d4913d000a1314292400781e21a42002c5a9000a083c3318003057603ac535802b000e0c2418c83170aae19cc5528035016a056c25e817e806b19cc10f91d3007d001e00285a9005629ac3318007097e0f2c16993750e0e08b40849258800f44f400285a90056198c0758003041e19cc15d8007016a0514087815b097a39d41c684d9007619cc18e939f04d5001e2d4820f0ce6000c15d8035063e08b411b8509268202640b28175007613640038a9e806b083c33982bb063a0634117821e805729ac33180eb0b52083c89e86730576046c102830706120c5c2a980a7009a08e4162864508e60a72002c0030b5233b4002913d098a0a62014c0030a49001600185a914d6055c4244003805600a4002800306f22eea014c005000600ac50e8035164a010c5648029010224945c6853b25c21dcc3be876d0e0a170c12d83ad012a025c77d8bac810300d401480810cda50042f9833b0db2130c9464081800a010c2aa85b080570014001802b080200d4014808d000a000c040812120e6001402185550b6219b40fb402b80562432040c90d039225640c281fd0e2a14e43bc89cd010210fa046c0050086000c47840818cda50042f9833f0d9e1b6201ac00500062aea015c3c312b100a600280430aaa16d2002c0050052198c33c84c9103200a433186790992131c04f80e1018a00a60028019019e027c2aa804303a202ec8c280c70052037c01a859f040e036c31590690126155400c802b06ce02341f2888e806b037c0029069000a024c2aa80cf003200ac1b3808d0176032422283e5008616bc04f81d1230a296c06d8581232a00d404040dfa27a)) (q (ReplayFast.packedGroup 6 0x3541838105000e0c7a005c023001e00ac038803b000a003c011849d001600ac03881d503a6118c339859d099a0b44043926108761eb43d987890d4200d403d8768806b19cc266859d093a074c2a28a8b018211042b382350949002e002800f004600ac038849d0672167416a800b00c612b421d87ad0f661e243bf86a100f60b1c27c8a7b006a207203dca610a9a21ac08583d51291002e2ce81d503a6118c2a28def0016165408685670bc101c624e8003008f1f9495b84a68057008c440402980061e42011c023005200ac01dc59d16ad00ae002800f0ce6008c014802b07720e0435e859d0076183c023831f060e172442d40478d7a068c18c80d703f613f42a48288805700140078023005202341ac81570b3a12b476782d5087602943d9877f005627644d08035939625ac95089d080570b5425683590056011c01a89a4808f2f040068924806b253447f80ab133d00ae256843b0f661dfc015896f13aa09e44e7402b88761ecc350877f0f5a1e24388802b21ae1884411914c805700ac49287c725422c82015c457008e00ac2eb895501562722015c9092542241a014c02303fe000c4128003001e266c4e38023000a115c3578157271e12b476e89670f661dfc01482b3038500a632489c1254226fa011c005004604cc5434023800a008c2ce8a8706b200ac102925301ea0dc48ec836c8047000c5af401b942e13b45e5400f909a003c05d8599000a00a405d800f004601c400d807b09120aa43918543006a378c8a5869b23ce3f840b083eb07d204d421b860d079d00d62a1835d06aa00d4305845f062e080c9a9407b8176003c2a18023000a01c400d9355016e058409a844280e3150c83982ff08aa02d43054023801e02ec2cc8005017600a400d8401001e010c22780050052006c20080bb001e276c4d1865300fa103c02183510a8619b403d8071063e452c34d834501020c1c86f81650ace04541f086150b2e47ec01189d314464ce203ec005003610040078531000a02ec014801b00f702dc2a180710d36051c2b3807b08fe0844095407b863201ea038c54305b601f46f140438cda091c1ac82050102010c39182a923ce0e241f5925301621432021c66d016e0db48c983eb0586494c2e486050a19003e0028043026601c404f928f00361efc007409f800a04cc00d80bb0346003c0d18435013e114c5ab833d079e0c748fb404380361004002804300e202640de8004818b10d41ac83eb23ce464481d4099816e0c7c18387bf01ae10cc2984043863a0c6401480bb003600140d080710346020c044835111e224340218195004a0b4c82991fb172236dc1e582210446288c80d4043800a068c0d08043086614ac06b847b27da0a0a021c0050176068c0148083003618b40d181a100861a6c2b391bb00f611fa021c04301b6288c05986008113068c21a835907d6027c8c880f480e3006c01485b28047233c0b5896a8037006c00284bb030d006e00280bb0b4a166c014801b06da1c8c2638663062e01c413b86e70046022200dd13d098e198c2958319003609240eb805923260faa00dd13d0a5606842cd84c70cc60c6400d809905ce09241f5905326ae03541ae80350ac21fcc2828690803708ac90b8569003646ec10a40bb8006271400280030976209204fc435078a089a04ac4c301961b3a047c4c300b9021e9e3838d066e1372026c765245100a60028029009a167409984c716ae110a026c0050052131c0018a9d0266027a014c0290b4e00a42d58003138900a6047859d000a16a401484890886213401d84cd07ae0b4409780868077151460340298b3a16a44268029265e00ec0f990b3029e025427c8aa7154628ec50e804d140902565d68c551a022d34682804d855a1fea01dc5a900524cbc22b8aab109a16742a282650422161c05b803b08fe11ec19f84ad0096292c5518a7d155e29742ef887726121d1c3cd404b89f2260201dc12b004a00b40054029909a16742d4808d06b208140158d71270603d40f9860f049e11cc01d8029009900ee5258aa7154628ec53e803b140900a630781f309da00a45e28b591ac2356c62f8d45047e14f41568efd014a05b47ed402989da07cc30782052706012c04a84dd075a029405d802919722db46358da1047e41dc2e08393245d00a60148373173a312c65f82ad047e458c24385c481773fa40b9816d1d923f0c053d1571d11029642392c2805300a45b892990f0102566c18ad71afe329401d8c62811f0014001884d011e226c09780950b4627da04fc4f71a5d02564268095068213341688086812b000c4b886e30fca21341ba8325071a025427b8a9b153e183c04a84f7148a47ac54c40958c1e321469683bf23d1023e00184bb17ba36746aa8a9d138e194c27684f91af233f46338157055a366c57685dd0b5a070c17c87930d01003e007890c810f07cc3078f3e809b331c6b38da716ea0dcc83f404b99862dcc6b18da518da36a401dc373009900ae1ac8d71109a15140cc8a8b0016075406880250bc100a65ac8b4316da2b5c13c815716e1003e4c0812f07ae029428b88d0800b003c0028964801f001427988bc801b19d43d986a10095002e5ca87411515001600780050016247c17288e68017002c2d380050175002e002800d13710016426800f0052002c002809f03ba003c2cc80a706d5) (ReplayFast.packedGroup 6 0x235c2028083124e24ac08789250126248c1308073269a4f2c19f8190821f020c493892b1236194c20285dd0a764ce47c686e92699024e2c78083124e24ac48d86530126247c9e584470bb210a496340938cbe043a026c04d0126168c4914093809a1014889892b0ca2245404189270126247c21093cb25bd024e0268915080a020c493892b0992024c49085a31246044c31d866108f2246c19f857482270134087d19b0809024e202804d09922454041892712561f7408a808d083a245a026c915080a24ac0418927125201bc49080930b1e167405e8359011e248c48d85df110e01340898924812724a40378921080a1f7408780930b1d013648d8083124e24ac48e934d009a44fa041c0831012020c48b8915125613c448f81031242046c03789231252194429c842b22261dcc48d876b06e612ec2d585731222079c46b411b924201bc2cf8928822b132408a811b0b36248a08dc91b0ca6046ca078457269a4b7a08dc91b0ca6186c96f8303269904563ee859b1246244c0db82fb012a2442089c81508ae3b3c0538eae8027044c009891e822722dc20284ed019a2472087c8b709e61014276891f0672247205ec915095a12e405e805d1235042e32e86670999042624d815881d304246f680e91c35042607280e31fb902b6056811f06e64d2a082c4f71835040e2d385a501a103fe4c093dd11a1031e5988abf1562072c56840918122031a07ec1a303422adc0aa80d681f308fc15786590a7a176c085878b01f103ee0019411137503c600180eb807a4c72070c003007a250a06fc3d70f1d034600182e312520b3c4a140cf80061ec2065c6750006193c488408380062444067859f0b4a248c490808305160a7c151820b11ea02440ec88d722fe11640f3877d0dee18ac11284d51229020e06785ab0196033c2d289210b3e248c29c80031222196446b81e701060a9c2ec85710f021dd48bf88f48107167c0018083041609cc06881a5063d020e04185a503b2036a067c003019d032e00180cb019f24a4171803d0b4e2482065c4350006167c263891b0196169449040cb91ea2444491865901960a8c46b845906e62452065c62d122a17642d580911749020629e85e7010103269b792fd09bd031e4828921038a23a2040c23f055e020204fc64b013d0316097812b022611e205ccb17017102ee32a82fb0d9502e632a82fb0d021f04390940902ce476a05bc02f27a63b3c1e340ad8d1e257a045c003011624d2052c3dd21e209f421e927306c24f4c4558f24813f19643288c408117238c16f891a811300749fa4005800a01b600186d0800b2454002807d098e444c2e34005800a168c033c003125e0b7c46e400592d6027c15582df000a01b44b488dd12ca16a4264806712ce257c4b785390896022a036c09f12d20b7c03680890b522372044c06712dd01b616f806d11ba16a44b3406d8a72196c16f82ab0a0647742ef808907f6022ca0187c30ee61e5c225841f084a1ddc6e18f650c421d740e581cd03d201b2002c6790c7644144b5809f05be00144b4896f11ba16a423c8967067e026604487731b8500164b5809f05be001456d85a9013100162a8896b013e0aac16f865b220a112c05284f50cf218ec04585390a7a02b42d48ad915c6385400240ad8cf218ec63c8caf1c2a1b8a052ccbb15ca16a413783ff1ea9027e001892e8133000c4388c85190e2fdc59d8089039615f2044c5df0caa438c3b580891fdd022e2ef86550f061a543e182bd1fdd022615e875c810f14ec0e582b91fbe1a5c387407d80fa2e4a040c2fb01f101f60408c95000601f45fc8add05c216a464e4081988e15540338c9f0102325c001807d17f21b4456e82fb167a072c8b485ab193502065c9808115ba000c5fc82e10b463272040cb9300fb000c16f8bf880f7290ca0a83a5073237e2038c0f71f8901be001803c80d70fc4914406388ce06ca02fc08301f620aa028c99109622682024c4f511c1011e1c7838d0186073a021c0ad071900ee4b789cf06e6269201ac1f1251500ae2038616805340ec0224023a83e2432007c4831dca177c08f400ba20e424c024400382de000a003c05124a500162748ade800721340028023005200ec00280290006003c00386fd0016008c035869b26d200d476e87ad030e1e242cc8457072207b426e91ff075a4a140f080b9078a0264314888a8053003c00383a90047000c00780070dfa002c3398005086a008c3ef838108ca16645ab802b01120262011c003001e001c37e800b000a19cc014802300571334946402381121efc062836c8017003c00380050016008c015803b8672061a015c06b0d3600ac01ac4ad052e04a2015c0030dfa01ac34d808b26d23b740c387ad0f66115c95b806f0f121a8426e859523fe01ec0d787f304ca43f48fc84fc8047001c00783a90017001c007808b00061bf49b480050046002c3378ed1026a11741c181e106d212b47eb884b05163ec405b8cce8017008c001800f000e1bf4002867300164da40948edd0f661a8433983b90702022c2669067005607842ee92368057017c1e0860507cd008e0028003001e001c37e80230053023c1a94023800a000c00780070dfa19cc1a9800b808616ca003c00f0016001c2d3849d0006011c0144007800a002c15180b7001e19cc00184350b4e16844e3819f0762))) (q (q (ReplayFast.packedGroup 6 0x1c5c3bd876f0ee6438c40182b9030a0aac0028869184630ec61c84210d06140c2838bdf05d60192043cc311b0e2d8c03dc2ab03964f3a032c4b50a5100fe04a86790c7600fc12f847900ae01341188f11025600b49f380650b524ca4121852f0176021c4df8091039601ec0024087807e19e431d8065009a16a4121825f08f2015c0958095067e003c32386390462441489e840f085e0294a0281b9137e272c04b8c3b1b462dbc1558086812f076c55084ed1af9019633c863b007e11e412f8057025600b49f380950462441489e91d50412025c06d831d0a6a0194092409780922c3a04ac6790c7600fc2d2928d048500fe04a928d00be04bc2d285ab03b2003c118803f023a0004465897b012e241a01fd3f3007e017202fc5ab00bd025604a8231139502560268231227a03642d480ad012a3052056c7c909ee02b206cc61b009a19e4323863904624414788913d01b204a427b8121145a29dc5508a0305564c4206cc04d0cf218ec11880d8825308c438441218e1613dc2748c07150503665348d2d18b213b468e80d91a6201845a840d99c2a1c2a056c2df13d9025616f8af6801f04a40078231023d003e06c8f11015a003c04a85ab02522bbc16f8bb0812b3c4400780ad01b219e4090863b220a11ec5d88d17012a16a416f8aee812b344c03e8d0f012a0bec62b400f809a048433c863b08f604b42d485ab015a191c1189105000a0adc460800f174a2242096c0ad0252238406c82df009902b6026812d089611a406c86790c8e08c48828f110556048c16f805d0b5616a4464800f015a14e431b412d9e2204b409188c2825b3c4427b8a1081ef0b7c47740d9a27a03dca178129227a0362094c6790c764c6a07bc679024218ec23d913d16f213dc07b40d981b2289207bd13d140d036689e848d227a048c49940bba35603dc06c910680df01bc09484ad025a04cc09a8a7314ea13ac05d89f4826b04cc27c84ed19b202ec69f413396022152096c129095a12e444c848501760332094c1b5095a3d2c43a84f910f60d64078411b840a013a08acf5b0ada3df2089c059246103f6328842125bd039e07e812912ae013408a811b01ce04b44a540e78192039c4ad84c91e963c9419c8359024225344a986530266044c04340bb86b203d42138055017504ce04880c8825304a4096c4f7117504a608a894b02ae046e4a784ed117504564a484f91175039e07389510162253c51a80e712a21a6406441138556000c49640fd92a2039e27988ba8193256400180cb1259031616f85a900b902ee0628480812b03247f740918122025426388fe812b02a40368095121613242d1913d120e23dc15580bb0ee6370c19f8f1c8177195c29c876b0496243c0589323120102562d5809180ba000c16f88f680db01b4033804c80db01b42d580048103036c02e4065884e39e42d7405d809223cc07e805d0d32044a024c28100ba0124474800311b2024403288ef275e23ac11884c902250196032828100ba444c47180e70b3e237c04a88ea80cb23b446d88d50006236433d805d009223a405d808100ca467207ec8e1023213a408a40958092046c47440658b3e23aa02ec8f1009201bc474404981a2044c02488f30162239434c84e911c10126089805d11c6040c47786530092237c07e8385050213241ac80651e96166c9c188e511d601d4285840f25bd012602e88e30092044c08188ef07a2194c26480fd083a025496f859b11d5025608981030a1614b410088e5080637ba02ec113020623bc3e882810986017425080fd11be23cc20e808311e2166c47581b711b60bec04a88d882272f3447340e7a226167c08980e7071a01fc50040e7825223cc32e80e6825303f488988e311ce16942cf88eb06e6140c04881d92061046e08d88e704d203f208dc3d10cae01342aa84c909760f3407e8243089210b208ac0b111c9044e131843504ea0a02051c003014504060698100811b224c0464109819e2f9a080c0d50a2103f60338ac081af03340818004819b00140018bfd172e0b8416f8cb10b562b82064c5390bbe1f043e187c50eea1ddc3508dc31ff60e4c30f40b788f20462059c7430b6502c67488113016206842f580fd034609040f780d7103e1a2c34685ff0c1218ec26f819b02ba00bc1e480b30a5a133407a85ac8167044c05881a103de3a442f5868d0346035c304868b0c76137c0ae802f0792191c2ff80b3103e213412080c901fa14ac423920b05a228e44a08943001b24fc006893c8163044c297853101624a2c122868708721a3431d830f0d5613740b08e890c5e00b408490ef0fe602dc26640b18a62044c08080bf0c5e02c403481090b0502c6080858d0c5e02c429780cd099a16ec1bd40cd820218bc0668186820302c40898692816314c40898e910c52040405885790d4e1b7c220411381a6044c298840303dd044e06981ef08160bd2087ce990089032e170804c817b27542ed89ce809b01342028013125222dc34c84f3123d004e2c7801312420134202891311ea22dc05e80cb0f5a1c84276891d08ae055c42684df124a09744884013809a01bc0098928810719cc068404d809a020c068409388ae137c76792b7249d020e20291130126103c2028083124e24542108275123d024e495891b0ca6101404189270126248408a859b27964b7c4914093809a) (ReplayFast.packedGroup 6 0x8c40580270c6a10d408189c5009a1684001929100da14b44e68943013e1764155890d0a423d544d184c31da2264c22689ae8047040c0114027820627144c0802d135e00bc4e6806d08561dcc38f802713b6194429c804d0006250c15583492846112407391db029e137a017c5a101a100b6001802713b6040c02689430caa0aac01689cd13022714036842d0892113422889931346130c121402d928601342d082ce804f040c4e2804d022e02c41998943135e268c01182ab08a2196c7aa89cd0b42127a00fc0b1180d006600c83ee803b1324002400f85be22e2002c04d003a19e431d8479000a007c4b58f1100a2001400f802712d616a400e800f025e299c7954027a27a007c00288ef05be250200fc01d0cf218ec788802d003e11e40d8401f805a009c00f81c90b4a16ac00e800f0cf218ec23c805f025e07647868dc70746019a016c027003e07242d285ab003a003c33c863b08f204bc0ec8f12804f16ac02e85a5227a0b7c49d401d804e169400e913d0b5624ec16f88e8804f009c00e8005005a16a44e1402d800a03da013c005227a250200ec005007e003c89e8539003a009c59b81cb03fa2fca013cf1104624ca489e91050b56015c00e803f0a72155419f800f0cf2191c0ec80c70ab61dcc3be876b0e2e06145f58acd17de0dcc03c401d85be007400fc5ab00b90076155803f0a720cfc007801d24e2156a00ec0050396242a002c03f003a0cfc00f802d01323c4401385a91336007400280270b52186c00f86790c76140c28589b3135214b405284dc800b009c0028f110b52266a002c03f003e48a43e187770ec600b42ef861b0cf2191c002807706e600c47fd4027804e00b600f801d067e00fc02c802d24de01ca016d13d127644f47888679001e00fc00e82312652016406b801f0c3618ec2d485671d0201241af825f281e04ac0168209005e0c7406d87a2809304bc04583731b9a3c3c110804880b301642aa801f007e44f4032805a80b3007c00e833f007e08c4788913d00b1019606b83ed1271016e788803f227a01f460f80fd09fe3074357811880b3016429c8dc300d601cc3b9876b1ff6147426d405981ae30841f68c2e80af03bc0388fc50057455418f402785be017200fd105003e26f478891050462186c00e9329003e001401f86790c7610844d28373096a431421e83dd09ba4a6c865401f804e3c44118801d265200ac0079105227a007c02b93c1025600b401d8f7f057e0b04856817d20ad009e00e86790c764414788802700b24cf412f812b005a4f9a013c6790c7218ec30d801d00b6440c78882312652441489e933d04be0d94121852f0256009c01691ab00ca105410682850ba2234c073890f138e01844ea40658342186c11c86bd085e02742998005017a29ba02dc6790c7608c48828f11227a16a4740933d06be503c12f812b005a0824017831d010100be04081250a6900ae882913d1289007633c863b220a44f400e802b08f22292015c61b000a00fc2ef801d0c36003c33c86390c7608c48828f11227a00ac1b9802f00b616a42b484790352452c1c68f311e6a3c9c57391ef0811016e31d84790eb100be01f83730bbe007433c8647227a15d429081e50696142c5968f4b165100ae00e803f001e3c4489e802b184214e459581cb03fa2fba015cf110b52022a00ec6790c7602dc89e82310cf200fc16f802b003a003c31d8f1108f200ba018c2c10c661242017c61b000a04bc02e8085018a011c117802f06e6266c9d781cb012100be78b82c11db500ae00e800f0cf218ec11891051e2211e40978047267a007e01d8f30803b186c002803f001e19e431d8231220a3c4489e802b00b6178c2ef85db003a0e34782838f006200bc00f80d3147a05341608a631d6211f499e401d800a016c00e807500ca0af42b68a9310ae043479384091e6101d620a807b045208b403a803b1bf2386c7098dcd21124e7c0744075845a08a403a8413073a0e5c07290752112409a03dc5af0fe62c4203ac229045a104c0728075074641c4844902080eb41f4844902e803b001403a8065082a00ec00e807f20fa3dfc15f8a9304e608a4116807b205d00760028ddb1b9a0afc549817d003a00b4758407f882a0e8c1ce90711ede0afc5498273045208b4810807b84a2104a03ac2c10ada3dfc6ed83a31edd01965188a5307460e74825402b800a003c33c863b04624414788913d00fe01d4015828704f60a1418f8a9308f20afc15e812f07b63b6202dc05b00ca433486083971c99019603290bb073a38da032c395074638fa02dc38d1e0a0e3c018802f01a628f40a682c11ef23e3c1cf8f8a80630e341c7803115f500fe33c863b007e02dc0268231227a016c2d5807b00b616942d5833f009a003c118913d00ca013402d85a5227a08c4007803f067e021c16f85f080f72ccc16f8ab880cb2b4c03d8b0a80b700fc0268231227a016c0328c3105be2c12032c23100b616bc01f86790c7608c4278811909e6503c52b405b867e00fc026800f0cf2191c31d8231220a3c4489e820f0b52021c02d8d511b2a365c0668503084213c499c84e719f2364c70a8d7480b7016c359884f16d213c42738b4b1c2a2d7202dc8030ee61dec3ba90e30e961e6403281cb039a2dac5aa8b3316de2cfc25a8683065210841d582fd0c46016c1d340658efa)) (q (ReplayFast.packedGroup 6 0x560038009003e018c00e805100860172004c03f000e00540048063011200742d480030bca01b400b8035000d005e0038005002a19dc004808900c6014400c80030b521794036937306e24f042398689005202d41c6801d07d60284038801725ea01cc0104017800e0a8435e86ab004e00b200ac007002a0026003805100c602d41c6801d001200fc2d589e900ba066c00b4009807e000c00380050b5217942d5805100c602d41c68473011219dc00e93c100da08b4150829b06e201d401c83eb27de0284038802d1d12034c017861700d20024037805b0076122c72485df134100b6019805b005a3efa03ac00700c602242d485e5062e01b2039c05b00de3df2038c7f10fb63b02037ca5120a900861f28dbf0042385c6fe825511f501b60c0831e80cf10f4050806500ce3fcc769814920690176032802e8063139c4da899900b211444d985390061013e036893a8067385c7058ddd009e379a017c02f1c6a391c02e8e3c805f01bc019802f217101be85f805b218d01b649f88f704b201ae47b81cb127501a64da89cf0a062672032c065269226f2032c50b09fe2662009c013007d008e001846f0045018601e805900c1018e2d1803e80a3444c003402da1564154028907a8027001c026801d0b52000c2d580130b46018c032882500d200b42af877d0fde1c5c9414069800626444c68995275e24ca032c04d003a16a4032882480cf3ccc796805d1e7501960e580a880c7039c0268063000e000ca1880131dca019417d8063007e004c77285a3023e16ac15b85a9119e45a44644065800e000c01f806300263b942d1811f024624cc17d85ab056e16a44c891691121018e00e800680c30e9c036405f875601b202ec39300d9016e1cb806c80b30dcc036405589a6058a00dc0d50035014600786ea809f003c37c4045801e426201ec42100d900c632b86368053001c2d5803e802317643434007800e0042012c4570079001e0018006803f3b3c01e4017a16600f2009d105099202c4543400d804a05da003c03f01d6169c00f80eb0b6e005c003803f005216741ac92fb0026033c170800c8053005c00f8007006200a402282e110610116339810916262c9c4428b148053004c1708029100e288451980ab108100c649282e1106900a608284f7108230640558bec803f03ac2db8017007e12b4037808d01960e0c420401781d600fc6b68545009e005c022818703a600a433983770062001c2ce856727e21b3c3384017809e00fc0758545005235b4339801f021e16741ac808f03a6005c003867127e1007e075804f007e004c17088410a8a167400f404f819600fc075804f095a046404687a4809f033c075803f0ce601b42ce80fb127a001c21091730145012e95a9230809303540df403d800600f400880cb126d00f6002803d0992261c27b88c4807b0bdc4d34033874201b2017c39b00d900b61a5806c80530754017401b8c0e0d3a00ac319103d002608a8f8a800f000c024801b006600f40038015005a002414a80f500520224805402d8f1a067418c873e8013002400d8033009200b401e804b018601448948118809700240198007009200f4016824508a6102c02840098036001c2d3800925ba0912004c01b005a00f406180c10b4e16743098686800f00f400d80330092000c00380090a8e012c2b28119009e03d2025c0290231002600d8003000e150c00a803d0066040c3538009061a0702004c02d0d15001e019801b007a001c016804b0232005433984cd0011012e08780f5011a074c0888473268d001e001801b009200cc01e8007052a00a6087802906b2046a003c03d003600cc34d800701ea01540954007a29600f400d8033005a012403181d706ba001a01ec003003600f42a2810f00920a5201ec01b007a01a408181d320cd00f601980ed0036040c0348d6d0ce6012c01e845b016500f6019801b0a8a173c1dd8d6d005a00f2025c02d003600cc2a28645056a044476285cf077635b401ec5ef0c5e0462019c049110100b6016866900920df2016c01b007a19a433286670c7218ec0248015009606840d18319063a058c0a5802d06b20d541ae812f220e042c9be803300b2020c0e981f5047101660d085c90a5900b60a586730ad2464c1f582c30a5600b423c8229095228e4420404b8cd200f400d80150206199431c867300b2016c2b4804b0b65016e00d8359007a042c2974059861a0c3c4304057846e0c7a01ec66900921e542fa401b800600f4024883f05c2006a028c2dd079d012602480f0809708cc18f4049816204643578103016219cc85980491d9e024c0538e89008a487475d404981620d6419a84ce807f003c02e402f97560112016c5b1020616ca007c20f010601340168003005e13cc007402f85be000c49c800305be001426487ee805b000c16f8942804f064c40f4023903e0342008c023121a271400889d3009a234403080c8804700444e9810313ae2434073800301a2250c2ce80f91399004601189c5005e004401683f9104226ba008c011004e2602018c56708fd004601189c506b200441fe402f91a2008c4e2854509f213dc4c08e99132500b601189c501fe04c406f402391a2012c01789db004623442c9802c8047008c1ec402f91a2009c4c084ed135e039c05c80e0805b13b44d7402789f22342011cabb01a2) (q (ReplayFast.packedGroup 5 0x2484b8053242e03cc18f80050fc602fc060835923a600542388003007e0c5433b8689009608e2000c007000a0024238801d001600fc00880af000219dc0254001800e001400a8009003a002c01f925d000600440738051243a052c21e83d1015e02944f4804d001e42bc2078477002e006401b80450d461a9439891bf00020adc82e80dd1d4639f40068ea08003001c00a8005001211dc005840f24ba0144857801d007e000c00880af014a10f41e8921d0296039c02689e9002e006401b80450d4a46fc071800102e6026a00cc007000a01341568b890006002423b833f08d212b402f87450e4200646e680011b8e37046e7804100d60fdc15f82f324fe1ad46e54019856e37640938db4802f005c6f582b71b89005e001921d029610f41e8800f002e00047808ef71e060f7c1b1806b064e0fdc35181cb0e62270c4df80f90765005e00782b71d1a3f447a483df020e1a8c36490611fa900560318006801b0154190400b807e002c003801d165d002e00180070b56001c00685a3003a005428d8007000a014400e8009067e01341ac8677265211c425680170096002c46488cb1186231c0e58059007a40b2005c007000a039c0048359009a01449948477003a00644d9899b137e00f402c800a8033001c1568005001211c41ac804b08ee0cfc0e586b30a321dcc0a780270e3e0e1c179801b05f2008a00bc051104e0cac3a28017003226944e78061137900660e584f312724ebc4da40178396232c45c93af11a500560048359000e0074002867700121ae451785a308e2012c18e85130471003600380050b460024238801d001a28bc35c86770b52044c939820d063a08e2008c5ab000d0036003800500a200242d1932908ee00742d580a1117e002c006805909f225ca006c9b509e225ea005cf2f1d8e05c47f34009800e0074028800923a642448e78011007e000c1178085001a16ac012801f001602248d591c10dca43bc1f58015027e0134050825300d6072c16087131d59005647d84f1120500360068011800e00248e785a9075d0036003801d00a200340328009007e000c11780850022063c2738a948023001c00e805100ca002404280190b56018c02391cf23a6015c8aa83eb221a019a006c007000a013407382ad003a018c33b8051002100260038063000a19dc00e80510012007c01f85ab0b52005490e800d0006013400b8007003a01440328019800e00742d589e90032118401584448033001c00280e7009a00742d5843d13d216a433b810100920c7c145822d0ffa013a00ac007007e16a4004801f00c6001433b801d00a20054026801781ce0ab4008c0110061) (ReplayFast.packedGroup 0 0x4c08c80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32258 : (runProg 6 (evenMask 217) (s32258,get4 s32258 0) p32258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h96 h100 h111 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32258 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4030 u12 12) u76 76),Z7497,(R u1 Z4 1)⟩,⟨Z956,(R (R Z4931 u78 78) u86 86),Z956,Z956⟩,⟨(R u7 Z1997 7),(R Z5452 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,(R Z6803 u111 111),Z2862,Z2862⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4500 u100 100),Z7673,(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5030 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5663 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6920,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4776 u12 12) u76 76) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1577 u32 32),Z5168,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2405,Z5745,Z2405,Z2405⟩,⟨Z3524,Z7075,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4857 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z5326 u90 90),Z1790,Z1790⟩,⟨(R u116 Z2646 116),Z5831,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,(R Z7275 u111 111),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4092 u78 78),Z7539,(R u65 Z25 65)⟩,⟨(R u28 Z984 28),(R (R Z4952 u78 78) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2047,Z5475,Z2047,Z2047⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6835,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4592,(R Z7724 u111 111),(R (R Z294 u78 78) u86 86)⟩,⟨(R u96 Z1225 96),(R Z5047 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R Z2236 u111 111),(R Z5680 u100 100),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3335,Z6952,Z3335,Z3335⟩⟩,⟨⟨Z440,(R (R (R Z4793 u12 12) u76 76) u90 90),Z440,Z440⟩,⟨Z1659,(R (R Z5203 u86 86) u90 90),Z1659,Z1659⟩,⟨Z2461,Z5766,Z2461,Z2461⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4873 u12 12) u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1831,(R Z5363 u90 90),Z1831,Z1831⟩,⟨(R u116 Z2699 116),Z5864,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3833,Z7303,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4187,(R Z7585 u111 111),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z4994 u78 78) u100 100),Z1044,Z1044⟩,⟨(R Z2079 u100 100),Z5508,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2962 121),Z6869,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4741 u12 12) u76 76) u78 78),Z7814,(R u71 Z321 71)⟩,⟨(R u28 Z1349 28),(R (R Z5076 u90 90) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2259,(R Z5704 u100 100),Z2259,Z2259⟩,⟨Z3388,Z7011,Z3388,Z3388⟩⟩,⟨⟨Z535,(R (R Z4810 u12 12) u76 76),Z535,Z535⟩,⟨Z1715,(R (R Z5255 u86 86) u100 100),Z1715,Z1715⟩,⟨(R u57 Z2522 57),Z5791,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,Z7173,Z3649,Z3649⟩⟩,⟨⟨Z859,(R (R Z4890 u12 12) u76 76),Z859,Z859⟩,⟨Z1905,(R Z5385 u90 90),Z1905,Z1905⟩,⟨(R (R Z2743 u54 54) u61 61),Z6731,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,(R Z7380 u111 111),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,Z7622,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5012 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z5559 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6893,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4758 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1398 28),(R Z5132 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5725,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3471,Z7052,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4840 u12 12) u76 76) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1759 u100 100),(R Z5292 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2589 116),Z5812,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3718,Z7227,Z3718,Z3718⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4906 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1963,(R Z5409 u90 90),Z1963,Z1963⟩,⟨Z2831,(R Z6761 u111 111),Z2831,Z2831⟩,⟨(R (R Z3992 u12 12) u76 76),Z7455,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4042 u12 12) u76 76),Z7507,(R u1 Z12 1)⟩,⟨Z967,(R (R (R Z4938 u78 78) u90 90) u93 93),Z967,Z967⟩,⟨(R u71 Z2016 71),Z5457,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,Z6812,Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4510 u100 100),Z7699,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R Z5034 u78 78),Z1177,Z1177⟩,⟨Z2206,(R Z5668 u100 100),Z2206,Z2206⟩,⟨(R (R Z3259 u125 125) u128 128),Z6926,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4780 u12 12) u76 76) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1585 96),Z5176,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2412,Z5751,Z2412,Z2412⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4861 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),(R (R Z5335 u90 90) u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2651,Z5840,Z2651,Z2651⟩,⟨Z3803,(R Z7284 u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u78 78),(R Z7543 u111 111),(R u65 Z29 65)⟩,⟨(R u116 Z1000 116),(R Z4959 u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2053,Z5482,Z2053,Z2053⟩,⟨Z2914,Z6850,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z302 7),Z4636,Z7772,(R u7 Z302 7)⟩,⟨(R Z1231 u86 86),(R Z5053 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2240 u111 111),(R Z5690 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3355,Z6963,Z3355,Z3355⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5212 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2479 u64 64),Z5772,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,Z7147,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4877 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u52 52),(R Z5368 u90 90),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2707 116),Z5869,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3854,Z7320,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4220 u86 86),Z7604,(R u65 Z63 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4998 u78 78) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2083,(R (R Z5525 u93 93) u100 100),Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z6877,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4745 u12 12) u76 76) u78 78),Z7826,(R u71 Z326 71)⟩,⟨Z1381,(R Z5086 u90 90),Z1381,Z1381⟩,⟨Z2280,Z5709,Z2280,Z2280⟩,⟨Z3422,Z7021,Z3422,Z3422⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1724,(R Z5261 u86 86),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z5796,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z7188,Z3656,Z3656⟩⟩,⟨⟨Z879,(R (R Z4894 u12 12) u76 76),Z879,Z879⟩,⟨Z1920,(R Z5390 u90 90),Z1920,Z1920⟩,⟨Z2758,Z6737,Z2758,Z2758⟩,⟨(R Z3927 u100 100),(R Z7385 u111 111),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4349,Z7637,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5016 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5576 u93 93),Z2136,Z2136⟩,⟨(R u121 Z3057 121),Z6897,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4762 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5140,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5729,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,Z7059,Z3491,Z3491⟩⟩,⟨⟨Z653,(R (R (R Z4844 u12 12) u76 76) u100 100),Z653,Z653⟩,⟨Z1763,(R Z5303 u86 86),Z1763,Z1763⟩,⟨(R (R Z2611 u118 118) u122 122),Z5817,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3750,Z7261,Z3750,Z3750⟩⟩,⟨⟨Z935,(R Z4914 u78 78),Z935,Z935⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5416 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2839,(R Z6776 u111 111),Z2839,Z2839⟩,⟨(R (R Z4008 u12 12) u76 76),Z7473,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4060 u78 78) u90 90),Z7514,(R u1 Z16 1)⟩,⟨Z971,(R (R Z4943 u78 78) u90 90),Z971,Z971⟩,⟨Z2031,Z5466,Z2031,Z2031⟩,⟨Z2873,Z6818,Z2873,Z2873⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4556,Z7708,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1198,(R Z5038 u78 78),Z1198,Z1198⟩,⟨Z2215,(R Z5672 u100 100),Z2215,Z2215⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1597,Z5189,Z1597,Z1597⟩,⟨Z2422,Z5757,Z2422,Z2422⟩,⟨Z3564,Z7089,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4865 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,(R (R Z5353 u90 90) u100 100),Z1817,Z1817⟩,⟨Z2657,Z5851,Z2657,Z2657⟩,⟨Z3823,(R Z7291 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4130,(R Z7549 u111 111),(R u65 Z33 65)⟩,⟨Z1008,(R Z4963 u78 78),Z1008,Z1008⟩,⟨Z2059,Z5489,Z2059,Z2059⟩,⟨(R u57 Z2941 57),Z6858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4720,(R Z7784 u111 111),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5058 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5696 u100 100),Z2244,Z2244⟩,⟨Z3373,Z6977,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4802 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5216 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z5779,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4882 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z5373 u90 90),Z1893,Z1893⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6715,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u86 86),Z7608,(R u65 Z67 65)⟩,⟨Z1077,(R Z5004 u78 78),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5535 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z7837 u111 111),(R u71 Z330 71)⟩,⟨Z1387,Z5096,Z1387,Z1387⟩,⟨(R (R Z2294 u76 76) u100 100),Z5713,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3430,Z7026,Z3430,Z3430⟩⟩,⟨⟨Z602,(R (R (R Z4819 u12 12) u76 76) u93 93),Z602,Z602⟩,⟨Z1735,(R Z5272 u86 86),Z1735,Z1735⟩,⟨(R u121 Z2551 121),Z5802,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨Z888,(R (R Z4898 u12 12) u76 76),Z888,Z888⟩,⟨Z1924,(R Z5396 u90 90),Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),Z6743,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R (R Z3980 u12 12) u76 76),Z7404,(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4362,Z7660,(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5020 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z5653 u100 100),Z2164,Z2164⟩,⟨Z3069,Z6903,Z3069,Z3069⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4766 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5149,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5734,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R Z4849 u12 12) u76 76),Z663,Z663⟩,⟨Z1771,(R Z5308 u86 86),Z1771,Z1771⟩,⟨(R Z2635 u52 52),Z5821,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7266,Z3763,Z3763⟩⟩,⟨⟨Z942,(R Z4920 u78 78),Z942,Z942⟩,⟨(R u7 Z1984 7),(R Z5427 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2851,Z6793,Z2851,Z2851⟩,⟨(R (R Z4016 u12 12) u76 76),Z7478,(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u78 78),Z7518,(R u65 Z20 65)⟩,⟨Z976,(R (R Z4947 u78 78) u90 90),Z976,Z976⟩,⟨Z2038,Z5470,Z2038,Z2038⟩,⟨Z2877,Z6831,Z2877,Z2877⟩⟩,⟨⟨Z268,Z4564,Z7718,Z268⟩,⟨(R Z1207 u32 32),(R Z5042 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,(R Z5676 u100 100),Z2224,Z2224⟩,⟨Z3322,Z6940,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5197 u86 86) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2427,Z5761,Z2427,Z2427⟩,⟨Z3581,Z7101,Z3581,Z3581⟩⟩,⟨⟨Z773,(R (R Z4869 u12 12) u76 76),Z773,Z773⟩,⟨Z1823,(R (R Z5358 u90 90) u100 100),Z1823,Z1823⟩,⟨(R u116 Z2693 116),Z5857,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3827,Z7298,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4162,Z7572,(R u1 Z37 1)⟩,⟨(R Z1017 u92 92),(R (R Z4972 u78 78) u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2072,Z5500,Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z6864,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4736 u12 12) u76 76) u78 78),(R Z7800 u111 111),(R u7 Z317 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5068 u86 86),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,(R Z5700 u100 100),Z2250,Z2250⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4806 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z5247 u86 86) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z5784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3639,(R Z7160 u111 111),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4886 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R Z5379 u90 90),Z1899,Z1899⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3868,Z7371,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4284 u90 90),(R Z7615 u111 111),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5008 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5546 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R Z4753 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1391 u92 92),(R Z5127 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z5717,Z2310,Z2310⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩,⟨⟨Z620,(R (R (R Z4824 u12 12) u76 76) u93 93),Z620,Z620⟩,⟨Z1755,(R Z5283 u86 86),Z1755,Z1755⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5808,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7221,Z3690,Z3690⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z4902 u12 12) u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1931,(R Z5401 u90 90),Z1931,Z1931⟩,⟨Z2825,Z6750,Z2825,Z2825⟩,⟨(R (R (R Z3984 u12 12) u76 76) u86 86),Z7428,(R (R (R Z3984 u12 12) u76 76) u86 86),(R (R (R Z3984 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨Z179,(R Z4478 u100 100),Z7667,Z179⟩,⟨(R u71 Z1163 71),(R Z5025 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5657 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6911,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z5153,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5738,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4853 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z5317 u90 90),Z1779,Z1779⟩,⟨(R u116 Z2642 116),Z5826,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,Z7271,Z3780,Z3780⟩⟩,⟨⟨Z947,(R (R Z4926 u78 78) u86 86),Z947,Z947⟩,⟨(R u7 Z1992 7),(R Z5445 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z6799,Z2855,Z2855⟩,⟨(R (R Z4022 u12 12) u76 76),Z7493,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4031 u12 12) u76 76),(R Z7498 u111 111),(R u1 Z5 1)⟩,⟨Z958,(R (R Z4932 u78 78) u86 86),Z958,Z958⟩,⟨(R u71 Z2007 71),Z5454,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z6807,Z2863,Z2863⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4502 u100 100),Z7674,(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5031 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5665 u100 100),Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),Z6923,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z386,(R (R (R Z4777 u12 12) u76 76) u86 86),Z386,Z386⟩,⟨(R Z1578 u32 32),Z5172,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2407,Z5747,Z2407,Z2407⟩,⟨Z3528,Z7076,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4858 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1791,Z1791⟩,⟨(R u116 Z2647 116),Z5833,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7278,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4096 u78 78),Z7540,(R u65 Z26 65)⟩,⟨(R u28 Z987 28),(R Z4955 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2049,Z5476,Z2049,Z2049⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6836 u111 111),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4608,(R Z7731 u111 111),(R Z295 u78 78)⟩,⟨(R u96 Z1226 96),(R Z5049 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2237 u111 111),(R Z5683 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R (R Z4794 u12 12) u76 76) u90 90),Z459,Z459⟩,⟨(R u1 Z1663 1),(R (R Z5205 u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z5768,Z2463,Z2463⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4874 u12 12) u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1833,(R Z5364 u90 90),Z1833,Z1833⟩,⟨(R u116 Z2701 116),Z5865,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3835,Z7306,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4193 u86 86),Z7599,(R u1 Z42 1)⟩,⟨Z1046,(R (R Z4995 u78 78) u100 100),Z1046,Z1046⟩,⟨Z2080,(R (R Z5521 u93 93) u100 100),Z2080,Z2080⟩,⟨(R u121 Z2963 121),(R Z6871 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4742 u12 12) u76 76) u78 78),(R Z7820 u111 111),(R u71 Z322 71)⟩,⟨Z1358,(R Z5077 u90 90),Z1358,Z1358⟩,⟨Z2269,(R Z5705 u100 100),Z2269,Z2269⟩,⟨Z3390,Z7012,Z3390,Z3390⟩⟩,⟨⟨Z538,(R (R Z4811 u12 12) u76 76),Z538,Z538⟩,⟨Z1717,(R (R Z5256 u86 86) u100 100),Z1717,Z1717⟩,⟨(R u121 Z2535 121),Z5793,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7182,Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R Z4891 u12 12) u76 76),Z864,Z864⟩,⟨Z1911,(R Z5387 u90 90),Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),Z6732,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,Z7382,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,Z7623,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5013 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5564 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6894,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4759 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1403 28),(R Z5134 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5726,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,Z7054,Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4841 u12 12) u76 76) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1760 u100 100),(R Z5293 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2590 116),Z5814,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3719,Z7232,Z3719,Z3719⟩⟩,⟨⟨Z917,(R Z4910 u78 78),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5411 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2832,Z6764,Z2832,Z2832⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7462,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4044 u12 12) u76 76),Z7508,(R u1 Z13 1)⟩,⟨Z968,(R (R (R Z4940 u78 78) u90 90) u100 100),Z968,Z968⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z6813,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4516,Z7705,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5035 u78 78),Z1182,Z1182⟩,⟨Z2207,(R Z5669 u100 100),Z2207,Z2207⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6928,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4781 u12 12) u76 76) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1586 96),Z5178,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2413,Z5753,Z2413,Z2413⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4862 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R (R Z5337 u90 90) u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3805,Z7286,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u78 78),Z7546,(R u65 Z30 65)⟩,⟨Z1002,(R Z4960 u78 78),Z1002,Z1002⟩,⟨Z2054,Z5483,Z2054,Z2054⟩,⟨(R u116 Z2923 116),Z6852,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4644,Z7777,(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5054 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),(R Z5691 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3357,Z6965,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4798 u12 12) u76 76) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1680,(R Z5213 u86 86),Z1680,Z1680⟩,⟨Z2498,Z5773,Z2498,Z2498⟩,⟨Z3610,Z7148,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4878 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),(R Z5370 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2710 116),Z5871,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3858,Z7326,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4224 u86 86),Z7605,(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R (R Z5000 u78 78) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2086 57),(R (R Z5530 u93 93) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6878 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4746 u12 12) u76 76) u78 78),(R Z7827 u111 111),(R u71 Z327 71)⟩,⟨Z1384,(R Z5087 u90 90),Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u100 100),Z5710,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3425,Z7022,Z3425,Z3425⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1726,(R Z5263 u86 86),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z5797,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,Z7196,Z3658,Z3658⟩⟩,⟨⟨Z882,(R (R Z4895 u12 12) u76 76),Z882,Z882⟩,⟨Z1921,(R Z5391 u90 90),Z1921,Z1921⟩,⟨Z2761,Z6740,Z2761,Z2761⟩,⟨(R (R (R Z3974 u12 12) u76 76) u78 78),(R Z7392 u111 111),(R (R (R Z3974 u12 12) u76 76) u78 78),(R (R (R Z3974 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4350,Z7639,Z141⟩,⟨(R u7 Z1143 7),(R Z5017 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2141 46),(R Z5579 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3058 121),(R Z6898 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4763 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1458,Z5141,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5731,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3498,Z7060,Z3498,Z3498⟩⟩,⟨⟨Z654,(R (R (R Z4846 u12 12) u76 76) u100 100),Z654,Z654⟩,⟨(R Z1764 u100 100),(R Z5304 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,Z5818,Z2613,Z2613⟩,⟨Z3754,(R Z7262 u111 111),Z3754,Z3754⟩⟩,⟨⟨Z938,(R Z4915 u78 78),Z938,Z938⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5419 u93 93) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2848,Z6779,Z2848,Z2848⟩,⟨(R (R Z4010 u12 12) u76 76),Z7474,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4062 u78 78),Z7515,(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R (R Z4944 u78 78) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2032,Z5467,Z2032,Z2032⟩,⟨Z2874,Z6822,Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4560,Z7712,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u32 32),(R Z5039 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,(R Z5673 u100 100),Z2217,Z2217⟩,⟨Z3318,Z6937,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,(R (R Z5193 u86 86) u90 90),Z1598,Z1598⟩,⟨Z2423,Z5758,Z2423,Z2423⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4866 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R (R Z5354 u90 90) u100 100),Z1819,Z1819⟩,⟨Z2658,Z5853,Z2658,Z2658⟩,⟨Z3824,Z7293,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4142 u100 100),Z7557,(R u65 Z34 65)⟩,⟨(R u116 Z1009 116),(R Z4965 u78 78),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2064,Z5490,Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4733 u12 12) u76 76) u78 78),Z7786,(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R (R Z5061 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5697 u100 100),Z2245,Z2245⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4803 u12 12) u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5217 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5780,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3627,(R Z7155 u111 111),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4883 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z5374 u90 90),Z1894,Z1894⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6716,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3862,(R Z7340 u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4252 u86 86),Z7612,(R u65 Z68 65)⟩,⟨Z1079,(R Z5005 u78 78),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z5539 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4750 u12 12) u76 76) u78 78),(R Z7843 u111 111),(R u71 Z331 71)⟩,⟨(R Z1388 u92 92),Z5097,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z5714,Z2295,Z2295⟩,⟨Z3441,(R Z7028 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R (R Z4820 u12 12) u76 76) u93 93),Z609,Z609⟩,⟨Z1743,(R Z5275 u86 86),Z1743,Z1743⟩,⟨Z2556,Z5804,Z2556,Z2556⟩,⟨Z3666,Z7207,Z3666,Z3666⟩⟩,⟨⟨Z894,(R (R Z4899 u12 12) u76 76),Z894,Z894⟩,⟨Z1925,(R Z5397 u90 90),Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),Z6744,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R (R Z3981 u12 12) u76 76) u86 86),Z7405,(R (R (R Z3981 u12 12) u76 76) u86 86),(R (R (R Z3981 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4376 u93 93) u100 100),Z7661,Z164⟩,⟨(R u7 Z1149 7),(R Z5021 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R Z5654 u100 100),Z2166,Z2166⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4767 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5150,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5735,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,(R Z7065 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4850 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1773,(R Z5310 u86 86),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z5822,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7267,Z3775,Z3775⟩⟩,⟨⟨Z943,(R (R (R Z4921 u78 78) u86 86) u90 90),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5428 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,Z6794,Z2852,Z2852⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7480 u111 111),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u78 78),(R Z7519 u111 111),(R u65 Z21 65)⟩,⟨(R u28 Z978 28),(R (R Z4949 u78 78) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2041,Z5472,Z2041,Z2041⟩,⟨Z2878,Z6832,Z2878,Z2878⟩⟩,⟨⟨Z269,Z4568,Z7719,Z269⟩,⟨(R u96 Z1213 96),(R Z5044 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2225,(R Z5677 u100 100),Z2225,Z2225⟩,⟨Z3325,Z6942,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1640 96),(R (R Z5198 u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z5762,Z2454,Z2454⟩,⟨Z3582,Z7107,Z3582,Z3582⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4870 u12 12) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1825,(R (R Z5360 u90 90) u100 100),Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z5858,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3828,Z7299,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4170,Z7581,(R u1 Z38 1)⟩,⟨Z1023,(R (R Z4977 u78 78) u93 93),Z1023,Z1023⟩,⟨Z2076,Z5502,Z2076,Z2076⟩,⟨(R u121 Z2956 121),Z6865,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),Z7802,(R u71 Z318 71)⟩,⟨Z1341,(R Z5069 u86 86),Z1341,Z1341⟩,⟨Z2253,(R Z5701 u100 100),Z2253,Z2253⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4807 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5248 u86 86) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z5785,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7164 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4887 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,(R Z5380 u90 90),Z1900,Z1900⟩,⟨Z2738,Z6723,Z2738,Z2738⟩,⟨Z3875,(R Z7374 u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4306 u90 90),Z7618,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5009 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4754 u12 12) u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1392 u92 92),(R Z5128 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2339,Z5718,Z2339,Z2339⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩,⟨⟨Z621,(R (R (R Z4825 u12 12) u76 76) u93 93),Z621,Z621⟩,⟨Z1756,(R Z5285 u86 86),Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),Z5809,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3691,Z7222,Z3691,Z3691⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4903 u12 12) u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1937,(R Z5405 u90 90),Z1937,Z1937⟩,⟨Z2826,Z6757,Z2826,Z2826⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),Z7433,(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4480 u100 100),Z7668,(R Z188 u76 76)⟩,⟨(R u71 Z1165 71),(R Z5026 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5658 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3211,Z6916,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4773 u12 12) u76 76) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1566,Z5154,Z1566,Z1566⟩,⟨(R u46 Z2370 46),Z5740,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4854 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z5321 u90 90),Z1787,Z1787⟩,⟨(R u116 Z2643 116),Z5827,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z7272,Z3782,Z3782⟩⟩,⟨⟨Z948,(R (R Z4927 u78 78) u86 86),Z948,Z948⟩,⟨(R u7 Z1993 7),(R Z5447 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,Z6800,Z2856,Z2856⟩,⟨(R (R Z4023 u12 12) u76 76),Z7494,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4036 u12 12) u76 76),Z7504,(R u1 Z6 1)⟩,⟨Z964,(R (R Z4935 u78 78) u86 86),Z964,Z964⟩,⟨(R u71 Z2010 71),Z5455,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z6810,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4504 u100 100),(R Z7675 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5032 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5666 u100 100),Z2198,Z2198⟩,⟨Z3255,Z6924,Z3255,Z3255⟩⟩,⟨⟨Z387,(R (R (R Z4778 u12 12) u76 76) u86 86),Z387,Z387⟩,⟨Z1579,Z5173,Z1579,Z1579⟩,⟨Z2408,Z5748,Z2408,Z2408⟩,⟨Z3534,Z7078,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4859 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R (R Z5330 u90 90) u93 93),Z1805,Z1805⟩,⟨(R u116 Z2648 116),Z5836,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3789,Z7279,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4108 u78 78),Z7541,(R u65 Z27 65)⟩,⟨(R Z993 u52 52),(R Z4956 u78 78),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2050,Z5478,Z2050,Z2050⟩,⟨(R u116 Z2910 116),Z6848,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4619,Z7769,(R (R Z297 u78 78) u86 86)⟩,⟨Z1227,(R Z5050 u78 78),Z1227,Z1227⟩,⟨(R Z2238 u111 111),(R Z5685 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,Z6954,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5206 u86 86) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2469 46),Z5769,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3606,Z7139,Z3606,Z3606⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4875 u12 12) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1836,(R Z5365 u90 90),Z1836,Z1836⟩,⟨(R u116 Z2703 116),Z5866,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3837,Z7314,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4195 u86 86),Z7601,(R u1 Z43 1)⟩,⟨Z1047,(R (R Z4996 u78 78) u100 100),Z1047,Z1047⟩,⟨(R Z2081 u100 100),(R (R Z5522 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6874,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4743 u12 12) u76 76) u78 78),Z7823,(R u71 Z324 71)⟩,⟨Z1378,(R Z5078 u90 90),Z1378,Z1378⟩,⟨Z2271,(R Z5706 u100 100),Z2271,Z2271⟩,⟨Z3413,Z7016,Z3413,Z3413⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4812 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1720,(R (R Z5257 u86 86) u100 100),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z5794,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3653,(R Z7185 u111 111),Z3653,Z3653⟩⟩,⟨⟨Z875,(R (R Z4892 u12 12) u76 76),Z875,Z875⟩,⟨Z1914,(R Z5388 u90 90),Z1914,Z1914⟩,⟨(R Z2745 u61 61),Z6733,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3884,Z7383,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,(R Z7624 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5014 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5570 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z6895,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4760 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1409 28),(R Z5137 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5727,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3473,Z7055,Z3473,Z3473⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4842 u12 12) u76 76) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1761 u100 100),(R Z5296 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2596,Z5815,Z2596,Z2596⟩,⟨Z3722,Z7242,Z3722,Z3722⟩⟩,⟨⟨Z924,(R Z4911 u78 78),Z924,Z924⟩,⟨(R Z1973 u118 118),(R Z5413 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2833,Z6773,Z2833,Z2833⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),Z7468,(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4046 u12 12) u76 76),(R Z7509 u111 111),(R u1 Z14 1)⟩,⟨Z969,(R (R Z4941 u78 78) u90 90),Z969,Z969⟩,⟨(R u71 Z2022 71),Z5461,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,Z6814,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4520,Z7706,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1186,(R Z5036 u78 78),Z1186,Z1186⟩,⟨Z2210,(R Z5670 u100 100),Z2210,Z2210⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6932,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4782 u12 12) u76 76) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1588 96),Z5180,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2415,Z5754,Z2415,Z2415⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4863 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u100 100),(R (R Z5338 u90 90) u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z5842,Z2655,Z2655⟩,⟨Z3806,(R Z7287 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4120 u78 78),Z7547,(R u65 Z31 65)⟩,⟨(R u116 Z1003 116),(R Z4961 u78 78),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2055,Z5485,Z2055,Z2055⟩,⟨(R (R Z2928 u118 118) u128 128),Z6856,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4645,Z7778,(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z5055 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z5692 u100 100),Z2242,Z2242⟩,⟨Z3359,Z6966,Z3359,Z3359⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1689 65),(R Z5214 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5774,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3611,(R Z7149 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4880 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5371 u90 90),Z1871,Z1871⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5872,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3859,(R Z7329 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4228 u86 86),Z7606,(R u65 Z65 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5002 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5533 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6880,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4747 u12 12) u76 76) u78 78),Z7829,(R u71 Z328 71)⟩,⟨Z1385,(R Z5088 u93 93),Z1385,Z1385⟩,⟨(R (R Z2292 u76 76) u100 100),Z5711,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩,⟨⟨Z545,(R (R (R Z4817 u12 12) u76 76) u93 93),Z545,Z545⟩,⟨Z1729,(R Z5266 u86 86),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z5799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7201,Z3661,Z3661⟩⟩,⟨⟨Z884,(R (R Z4896 u12 12) u76 76),Z884,Z884⟩,⟨Z1922,(R Z5393 u90 90),Z1922,Z1922⟩,⟨Z2764,Z6741,Z2764,Z2764⟩,⟨(R (R (R Z3976 u12 12) u76 76) u78 78),(R Z7396 u111 111),(R (R (R Z3976 u12 12) u76 76) u78 78),(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z160,Z4358,Z7654,Z160⟩,⟨(R u7 Z1145 7),(R Z5018 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2147 46),(R Z5584 u93 93),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3059 121),Z6900,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4764 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5142,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5732,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3500,Z7061,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1765,(R Z5305 u86 86),Z1765,Z1765⟩,⟨Z2632,Z5819,Z2632,Z2632⟩,⟨Z3756,Z7264,Z3756,Z3756⟩⟩,⟨⟨Z940,(R Z4916 u78 78),Z940,Z940⟩,⟨Z1977,(R Z5421 u93 93),Z1977,Z1977⟩,⟨Z2849,Z6786,Z2849,Z2849⟩,⟨(R (R Z4012 u12 12) u76 76),Z7475,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u78 78),Z7516,(R u1 Z18 1)⟩,⟨Z973,(R (R Z4945 u78 78) u90 90),Z973,Z973⟩,⟨Z2033,Z5468,Z2033,Z2033⟩,⟨Z2875,Z6823,Z2875,Z2875⟩⟩,⟨⟨Z247,Z4561,Z7713,Z247⟩,⟨(R Z1204 u32 32),(R Z5040 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2219,(R Z5674 u100 100),Z2219,Z2219⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1605 u93 93),(R (R (R Z5194 u86 86) u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2425,Z5759,Z2425,Z2425⟩,⟨Z3568,(R Z7092 u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4867 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R (R Z5356 u90 90) u100 100),Z1820,Z1820⟩,⟨Z2659,Z5854,Z2659,Z2659⟩,⟨Z3825,Z7294,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R Z4143 u100 100),(R Z7558 u111 111),Z35⟩,⟨(R u116 Z1012 116),(R (R Z4969 u78 78) u93 93),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2070,Z5491,Z2070,Z2070⟩,⟨(R u57 Z2946 57),(R Z6860 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86),Z7798,(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5063 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2247,(R Z5698 u100 100),Z2247,Z2247⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4804 u12 12) u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5218 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5782,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3632,Z7157,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4884 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5375 u90 90),Z1895,Z1895⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6717,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨Z3863,Z7347,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4254 u90 90),Z7613,(R u65 Z69 65)⟩,⟨Z1082,(R Z5006 u78 78),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5540 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z6886,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4751 u12 12) u76 76) u86 86),(R Z7847 u111 111),(R u71 Z332 71)⟩,⟨(R Z1389 u92 92),(R Z5105 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2297 46),Z5715,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3443,(R Z7031 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z611,(R (R (R Z4821 u12 12) u76 76) u93 93),Z611,Z611⟩,⟨Z1744,(R Z5280 u86 86),Z1744,Z1744⟩,⟨Z2560,Z5805,Z2560,Z2560⟩,⟨Z3670,Z7209,Z3670,Z3670⟩⟩,⟨⟨Z906,(R (R Z4900 u12 12) u76 76),Z906,Z906⟩,⟨(R u46 Z1926 46),(R Z5398 u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6745 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R (R Z3982 u12 12) u76 76) u86 86),(R Z7408 u111 111),(R (R (R Z3982 u12 12) u76 76) u86 86),(R (R (R Z3982 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4474 u100 100),Z7663,(R Z165 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5023 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R Z5655 u100 100),Z2171,Z2171⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6906,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5151,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5736,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3506,Z7067,Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R Z4851 u12 12) u76 76),Z705,Z705⟩,⟨Z1776,(R Z5312 u86 86),Z1776,Z1776⟩,⟨(R Z2638 u52 52),Z5823,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,Z7268,Z3776,Z3776⟩⟩,⟨⟨Z944,(R (R Z4922 u78 78) u86 86),Z944,Z944⟩,⟨(R u7 Z1987 7),(R Z5443 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,Z6795,Z2853,Z2853⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7483 u111 111),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4086 u78 78),Z7533,(R u65 Z22 65)⟩,⟨(R u28 Z981 28),(R (R Z4950 u78 78) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2042,Z5473,Z2042,Z2042⟩,⟨Z2888,Z6833,Z2888,Z2888⟩⟩,⟨⟨Z270,Z4576,(R Z7720 u111 111),Z270⟩,⟨Z1215,(R Z5045 u78 78),Z1215,Z1215⟩,⟨Z2230,(R Z5678 u100 100),Z2230,Z2230⟩,⟨Z3326,Z6950,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5200 u86 86) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u46 Z2456 46),Z5763,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3585,Z7112,Z3585,Z3585⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4871 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,(R (R Z5361 u90 90) u100 100),Z1827,Z1827⟩,⟨(R u116 Z2696 116),Z5860,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3829,Z7300,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4172,Z7582,(R u1 Z39 1)⟩,⟨Z1025,(R (R Z4991 u78 78) u100 100),Z1025,Z1025⟩,⟨(R Z2077 u100 100),Z5503,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6866 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),Z7808,(R u71 Z319 71)⟩,⟨(R u28 Z1346 28),(R Z5072 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,(R Z5702 u100 100),Z2254,Z2254⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R Z4808 u12 12) u76 76),Z519,Z519⟩,⟨(R u65 Z1704 65),(R (R Z5249 u86 86) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5787,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7167 u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4888 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z5381 u90 90),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6725,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,Z7377,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4310 u90 90),Z7619,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5010 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R Z5556 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z5129 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5720,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩,⟨⟨Z623,(R (R (R Z4838 u12 12) u76 76) u100 100),Z623,Z623⟩,⟨Z1757,(R Z5287 u86 86),Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z5810,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z7223,Z3696,Z3696⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4904 u78 78) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1951,(R Z5406 u90 90),Z1951,Z1951⟩,⟨Z2827,Z6759,Z2827,Z2827⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),Z7437,(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4486 u100 100),Z7669,(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R Z5027 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R Z5659 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4774 u12 12) u76 76) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1572,Z5156,Z1572,Z1572⟩,⟨Z2402,Z5741,Z2402,Z2402⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4855 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5322 u90 90),Z1788,Z1788⟩,⟨(R u116 Z2644 116),Z5828,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3783,Z7273,Z3783,Z3783⟩⟩,⟨⟨Z950,(R (R Z4929 u78 78) u86 86),Z950,Z950⟩,⟨(R u7 Z1995 7),(R Z5448 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2859,Z6801,Z2859,Z2859⟩,⟨(R (R Z4024 u12 12) u76 76),Z7495,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4038 u12 12) u76 76),Z7506,(R u1 Z7 1)⟩,⟨Z966,(R (R Z4937 u78 78) u90 90),Z966,Z966⟩,⟨(R u71 Z2013 71),Z5456,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,Z6811,Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4508 u100 100),Z7677,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5033 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R Z5667 u100 100),Z2200,Z2200⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6925,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4779 u12 12) u76 76) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1584 96),Z5175,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2409,Z5750,Z2409,Z2409⟩,⟨Z3545,Z7081,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4860 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R (R Z5333 u90 90) u93 93),Z1808,Z1808⟩,⟨(R u116 Z2649 116),Z5838,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,Z7283,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4112 u78 78),Z7542,(R u65 Z28 65)⟩,⟨Z997,(R Z4958 u78 78),Z997,Z997⟩,⟨Z2052,Z5481,Z2052,Z2052⟩,⟨(R u116 Z2911 116),Z6849,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4629,Z7770,(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 Z1228 96),(R Z5052 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,(R Z5686 u100 100),Z2239,Z2239⟩,⟨Z3353,Z6955,Z3353,Z3353⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5207 u86 86) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z5771,Z2472,Z2472⟩,⟨Z3608,Z7145,Z3608,Z3608⟩⟩,⟨⟨Z811,(R (R Z4876 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1839 u52 52),(R Z5366 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2705 116),Z5868,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3839,(R Z7317 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u86 86),(R Z7602 u111 111),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z4997 u78 78) u100 100),Z1049,Z1049⟩,⟨(R Z2082 u100 100),(R (R Z5523 u93 93) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3018,(R Z6875 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4744 u12 12) u76 76) u78 78),(R Z7824 u111 111),(R u71 Z325 71)⟩,⟨Z1379,(R Z5081 u90 90),Z1379,Z1379⟩,⟨Z2274,(R Z5707 u100 100),Z2274,Z2274⟩,⟨Z3415,Z7017,Z3415,Z3415⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1723,(R Z5258 u86 86),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z5795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,Z7187,Z3654,Z3654⟩⟩,⟨⟨Z877,(R (R Z4893 u12 12) u76 76),Z877,Z877⟩,⟨Z1919,(R Z5389 u90 90),Z1919,Z1919⟩,⟨Z2757,Z6734,Z2757,Z2757⟩,⟨Z3885,Z7384,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R Z7627 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5015 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R Z5575 u93 93),Z2131,Z2131⟩,⟨(R u121 Z3056 121),Z6896,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4761 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5138,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5728,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,Z7056,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1762 u100 100),(R Z5301 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2602 116),Z5816,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3742,Z7259,Z3742,Z3742⟩⟩,⟨⟨Z926,(R Z4913 u78 78),Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5415 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2836,Z6774,Z2836,Z2836⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),Z7469,(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u78 78) u86 86),Z7513,(R u1 Z15 1)⟩,⟨Z970,(R (R Z4942 u78 78) u90 90),Z970,Z970⟩,⟨Z2030,Z5465,Z2030,Z2030⟩,⟨Z2872,(R Z6815 u111 111),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4524,Z7707,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,(R Z5037 u78 78),Z1195,Z1195⟩,⟨Z2213,(R Z5671 u100 100),Z2213,Z2213⟩,⟨(R (R Z3263 u111 111) u125 125),Z6933,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4783 u12 12) u76 76) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1589 96),Z5186,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2417,Z5755,Z2417,Z2417⟩,⟨Z3563,Z7088,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4864 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u100 100),(R (R Z5352 u90 90) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,Z5848,Z2656,Z2656⟩,⟨Z3822,Z7289,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u86 86),Z7548,(R u65 Z32 65)⟩,⟨(R u116 Z1006 116),(R Z4962 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2058,Z5488,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z6857,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4668,Z7782,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5056 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5694 u100 100),Z2243,Z2243⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4801 u12 12) u76 76) u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5215 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5777,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3613,Z7153,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4881 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5372 u90 90),Z1879,Z1879⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6713,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3860,Z7334,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4236 u86 86),Z7607,(R u65 Z66 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5003 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),(R Z5534 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z6882 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4748 u12 12) u76 76) u78 78),(R Z7831 u111 111),(R u71 Z329 71)⟩,⟨Z1386,Z5091,Z1386,Z1386⟩,⟨(R (R Z2293 u76 76) u100 100),Z5712,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3428,(R Z7024 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R (R Z4818 u12 12) u76 76) u93 93),Z599,Z599⟩,⟨Z1734,(R Z5270 u86 86),Z1734,Z1734⟩,⟨(R u121 Z2550 121),Z5800,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨Z885,(R (R Z4897 u12 12) u76 76),Z885,Z885⟩,⟨Z1923,(R Z5394 u90 90),Z1923,Z1923⟩,⟨(R (R Z2766 u118 118) u125 125),Z6742,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R (R Z3978 u12 12) u76 76),Z7398,(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4360,(R Z7657 u111 111),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5019 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2154 46),(R Z5586 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3060 121),Z6901,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4765 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,Z5148,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5733,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3501,Z7062,Z3501,Z3501⟩⟩,⟨⟨Z657,(R (R (R Z4848 u12 12) u76 76) u100 100),Z657,Z657⟩,⟨Z1768,(R Z5306 u86 86),Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z5820,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,Z7265,Z3762,Z3762⟩⟩,⟨⟨Z941,(R Z4919 u78 78),Z941,Z941⟩,⟨(R u7 Z1981 7),(R Z5422 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,Z6787,Z2850,Z2850⟩,⟨(R (R Z4014 u12 12) u76 76),(R Z7476 u111 111),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4074 u78 78) u100 100),Z7517,(R u65 Z19 65)⟩,⟨(R u28 Z975 28),(R (R Z4946 u78 78) u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2036,Z5469,Z2036,Z2036⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩,⟨⟨Z267,Z4563,Z7714,Z267⟩,⟨Z1205,(R Z5041 u78 78),Z1205,Z1205⟩,⟨Z2223,(R Z5675 u100 100),Z2223,Z2223⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2426,Z5760,Z2426,Z2426⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨Z758,(R (R Z4868 u12 12) u76 76),Z758,Z758⟩,⟨Z1822,(R (R Z5357 u90 90) u100 100),Z1822,Z1822⟩,⟨Z2665,Z5856,Z2665,Z2665⟩,⟨Z3826,Z7295,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4154,(R Z7565 u111 111),(R u1 Z36 1)⟩,⟨(R u116 Z1015 116),(R (R Z4971 u78 78) u93 93),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2071,Z5499,Z2071,Z2071⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6862,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),Z7799,(R u7 Z316 7)⟩,⟨(R u28 Z1302 28),(R Z5066 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,(R Z5699 u100 100),Z2248,Z2248⟩,⟨Z3378,Z6986,Z3378,Z3378⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4805 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5219 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z5783,Z2507,Z2507⟩,⟨Z3635,Z7158,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4885 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5377 u90 90),Z1897,Z1897⟩,⟨Z2719,Z6719,Z2719,Z2719⟩,⟨Z3866,Z7364,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4266 u90 90) u100 100),Z7614,(R u65 Z70 65)⟩,⟨Z1088,(R Z5007 u78 78),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z5542 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4752 u12 12) u76 76) u90 90),(R Z7850 u111 111),(R u71 Z333 71)⟩,⟨(R Z1390 u92 92),(R Z5111 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2304 46),Z5716,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨Z615,(R (R (R Z4822 u12 12) u76 76) u93 93),Z615,Z615⟩,⟨Z1746,(R Z5282 u86 86),Z1746,Z1746⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5807,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R Z7212 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4901 u12 12) u76 76),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1928,(R Z5400 u90 90),Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z6747,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R (R Z3983 u12 12) u76 76) u86 86),Z7417,(R (R (R Z3983 u12 12) u76 76) u86 86),(R (R (R Z3983 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4476 u100 100),Z7666,(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5024 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z5656 u100 100),Z2177,Z2177⟩,⟨(R u116 Z3105 116),Z6909,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5152,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5737,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3515,Z7068,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4852 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,(R (R Z5313 u90 90) u93 93),Z1777,Z1777⟩,⟨(R u116 Z2640 116),Z5825,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,(R Z7269 u111 111),Z3778,Z3778⟩⟩,⟨⟨Z945,(R (R (R Z4925 u78 78) u86 86) u100 100),Z945,Z945⟩,⟨(R u7 Z1990 7),(R Z5444 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z6798,Z2854,Z2854⟩,⟨(R (R Z4021 u12 12) u76 76),Z7490,(R (R Z4021 u12 12) u76 76),(R (R Z4021 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u78 78),(R Z7536 u111 111),(R u65 Z23 65)⟩,⟨Z982,(R (R Z4951 u78 78) u90 90),Z982,Z982⟩,⟨Z2044,Z5474,Z2044,Z2044⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6834,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z286,Z4584,Z7722,Z286⟩,⟨(R u96 Z1217 96),(R Z5046 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,(R Z5679 u100 100),Z2235,Z2235⟩,⟨Z3328,Z6951,Z3328,Z3328⟩⟩,⟨⟨Z436,(R (R (R Z4792 u12 12) u76 76) u90 90),Z436,Z436⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5201 u86 86) u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2459,Z5765,Z2459,Z2459⟩,⟨Z3589,Z7114,Z3589,Z3589⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4872 u12 12) u76 76),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1829,(R (R Z5362 u90 90) u100 100),Z1829,Z1829⟩,⟨(R u116 Z2697 116),Z5861,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3830,Z7301,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4176,Z7584,(R u1 Z40 1)⟩,⟨Z1032,(R (R Z4992 u78 78) u100 100),Z1032,Z1032⟩,⟨(R Z2078 u100 100),Z5507,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2961 121),Z6868,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4740 u12 12) u76 76) u78 78),(R Z7809 u111 111),(R u71 Z320 71)⟩,⟨(R u28 Z1347 28),(R Z5073 u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2256,(R Z5703 u100 100),Z2256,Z2256⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩,⟨⟨Z531,(R (R Z4809 u12 12) u76 76),Z531,Z531⟩,⟨Z1712,(R (R Z5253 u86 86) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z5790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,Z7169,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4889 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,(R Z5383 u90 90),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z6726,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7378,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4322 u100 100),(R Z7620 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5011 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5557 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4757 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1396 28),(R Z5130 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5722,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3470,(R Z7050 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z625,(R (R (R Z4839 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨Z1758,(R Z5290 u86 86),Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5811,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z7224 u111 111),Z3716,Z3716⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4905 u78 78) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1957,(R Z5408 u90 90),Z1957,Z1957⟩,⟨Z2830,Z6760,Z2830,Z2830⟩,⟨(R (R Z3990 u12 12) u76 76),Z7438,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4494 u100 100),Z7672,(R Z190 u100 100)⟩,⟨(R u71 Z1169 71),(R Z5029 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5660 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6919,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4775 u12 12) u76 76) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1574 u32 32),Z5165,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2404,Z5744,Z2404,Z2404⟩,⟨Z3522,Z7074,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4856 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,(R Z5324 u90 90),Z1789,Z1789⟩,⟨(R u116 Z2645 116),Z5830,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,Z7274,Z3784,Z3784⟩⟩,⟨⟨Z952,(R (R Z4930 u78 78) u86 86),Z952,Z952⟩,⟨(R u7 Z1996 7),(R Z5451 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2860,Z6802,Z2860,Z2860⟩,⟨(R (R Z4026 u12 12) u76 76),Z7496,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32258 ok32258)
