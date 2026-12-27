import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s28073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943931928) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 112155286896684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 108859906113544) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 891813892295540772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 117656804573256) (lf 1155085) (lf 1155085)) (node (lf 1499315) (lf 9150611981338590085174) (lf 1499315) (lf 1499315)) (node (lf 119311441748167) (lf 909815090625380360) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 1116976278525018136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019320927797406) (lf 1117019159478976576) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321749) (lf 5534689831825006821388) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 120407194820755) (lf 589888) (lf 120407194820755) (lf 120407194820755)) (node (lf 5973286983) (lf 8412679180088710447180) (lf 5973286983) (lf 5973286983)) (node (lf 61029808365639) (lf 7969714098252183502870) (lf 61029808365639) (lf 61029808365639)) (lf 3391829))) (node (node (node (lf 1138823) (lf 1105984) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 1008922871206674476) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595533) (lf 738667307118723080) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994831) (lf 972878685722574886) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 126450682888250) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 101166210138120) (lf 66526426882133) (lf 66526426882133)) (lf 136905708208312)) (node (node (lf 47832446984211) (lf 1035911484024553496) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161600707) (lf 981901273039798344) (lf 14161600707) (lf 14161600707)) (node (lf 17114554527) (lf 6124994649384040972300) (lf 17114554527) (lf 17114554527)) (lf 3260711)) (node (node (lf 1319071) (lf 15435874376) (lf 1319071) (lf 1319071)) (node (lf 58829174317131) (lf 8486484175180238897236) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121016421) (lf 7674737329858134196246) (lf 8121016421) (lf 8121016421)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 128652189450284) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1117024657037197356) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 882786895388639240) (lf 5839151123) (lf 5839151123)) (node (lf 16175186096) (lf 7969885246033140170794) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1144040757645852730) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 101166881308680) (lf 66526963769369) (lf 66526963769369)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 9150548914451132366872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311429) (lf 1008926169741606984) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272273) (lf 882806691430170636) (lf 15101272273) (lf 15101272273)) (lf 3522875)) (node (node (lf 123156108132504) (lf 131955623329876) (lf 123156108132504) (lf 123156108132504)) (node (lf 1679437) (lf 8486484176279750525014) (lf 1679437) (lf 1679437)) (node (lf 991305) (lf 7674593220167616217120) (lf 991305) (lf 991305)) (lf 3359091))) (node (node (node (lf 1237127) (lf 123154631229498) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 1035927976699035702) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 972859988789870600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135255098540210) (lf 972885284000301124) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1204243) (lf 10201071640) (lf 1204243) (lf 1204243)) (node (lf 35738356244527) (lf 1080976068271767616) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008925627905638552) (lf 891817184522125320) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244301)) (node (node (lf 119307817394327) (lf 12214337590) (lf 119307817394327) (lf 119307817394327)) (node (lf 98531217821735768159698950) (lf 1144039658134208584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 6493992585651732906004) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 15235113123) (lf 128658296356966) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260748) (lf 9150666044325327929434) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071985919098699946) (lf 828753601907441700) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 954846692946640920) (lf 155659) (lf 155659)) (node (lf 3288653861) (lf 125351037042732) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 101166076616740) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 7969930278730879074340) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9887797121270329483274) (lf 123154362794056) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388627) (lf 9150666024534118629430) (lf 12282388627) (lf 12282388627)) (node (lf 14564384919) (lf 747687700647411720) (lf 14564384919) (lf 14564384919)) (lf 17114783959)) (node (node (lf 1243039678253408260) (lf 9150404799263056248856) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1441187619047604256) (lf 1144050653250650176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101288655) (lf 6124985642184786214924) (lf 15101288655) (lf 15101288655)) (lf 3162395)) (node (node (lf 119857170497674) (lf 15301640256) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436416069) (lf 8634103159368411021388) (lf 5436416069) (lf 5436416069)) (node (lf 127008828350631) (lf 7969732112650693017622) (lf 127008828350631) (lf 127008828350631)) (lf 3359063))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 981902372551442476) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 101164465094664) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452463) (lf 7453376409769309945894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 1008923973335646294) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1008922871206674490) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 909818389160312840) (lf 53332287348761) (lf 53332287348761)) (lf 1007707)) (node (node (lf 84023517546404981246148614) (lf 981868287690866712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 1053958868151468104) (lf 1613893) (lf 1613893)) (node (lf 1008926177661403294) (lf 7010501415318493364236) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3244331)) (node (node (lf 12819095703) (lf 116561923440716) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121016393) (lf 7453232287984164061210) (lf 8121016393) (lf 8121016393)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 100064618348598) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1035927976698921014) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 972858889278226440) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 972878686393663536) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 1144039659006836836) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1144050653250650170) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048137830297584074776) (lf 909823886718533640) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3350935)) (node (node (lf 48929945346069) (lf 9150593950447406153752) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026932878448541828) (lf 1117012562409111624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709555343520) (lf 5903633724897170210836) (lf 123709555343520) (lf 123709555343520)) (lf 3375425)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (node (lf 59928551710789) (lf 8412724221582542372950) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076604459) (lf 7969786161343779700768) (lf 61030076604459) (lf 61030076604459)) (lf 3539315))) (node (node (node (lf 1677860873) (lf 139647305891898) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959783715651750) (lf 1144014369366540342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 855768595756695560) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7305793463174249873470) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 119856968712216) (lf 5570207763) (lf 5570207763)) (node (lf 34638576148527) (lf 1035944469373550656) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454554264) (lf 1071961172301299720) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3162383)) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (node (lf 963883583311200390) (lf 1144040757645852744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 59930162274341) (lf 7305658332095684329492) (lf 59930162274341) (lf 59930162274341)) (lf 3195211)) (node (node (lf 10773348923200854310916) (lf 139654620758136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 8781397866791225835556) (lf 7315742765) (lf 7315742765)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 548883) (lf 548883)) (node (lf 401447) (lf 136347495497772) (lf 401447) (lf 401447)) (node (lf 62127843418185) (lf 909818392448942118) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 7305703377987562766374) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112159649513604) (lf 131950724382792) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466533) (lf 126450682822714) (lf 1466533) (lf 1466533)) (node (lf 14430134423) (lf 855774093314916360) (lf 14430134423) (lf 14430134423)) (lf 16577650871)) (node (node (lf 10268876933) (lf 1026904284635545624) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 1008918473160097864) (lf 4765294659) (lf 4765294659)) (node (lf 17114603735) (lf 7010429357724455305228) (lf 17114603735) (lf 17114603735)) (lf 3326235)) (node (node (lf 2214846487) (lf 16643981376) (lf 2214846487) (lf 2214846487)) (node (lf 4899512329) (lf 8855491109851092566092) (lf 4899512329) (lf 4899512329)) (node (lf 135805189808295) (lf 7010510428015306260502) (lf 135805189808295) (lf 135805189808295)) (lf 3227993))) (node (node (node (lf 1597587) (lf 15033524320) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 1117015860944044076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080978823360118928) (lf 909804095508938760) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372022478413690945710) (lf 8781559997477323096102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433735) (lf 1117010364661170262) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 1117012562409111610) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 792726996127137800) (lf 53332287332425) (lf 53332287332425)) (lf 1720444884832141422)) (node (node (lf 100615985504407) (lf 1080947480969412632) (lf 100615985504407) (lf 100615985504407)) (node (lf 55531042086981) (lf 981902372551442504) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144034166482518174) (lf 7453232280287582666764) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3522861)) (node (node (lf 53330676293657) (lf 126457528238156) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314784459) (lf 9371954912317672259668) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584129097) (lf 7674737332057157451802) (lf 7584129097) (lf 7584129097)) (lf 3441003))) (node (node (node (lf 13221666949) (lf 1035927978913873974) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1035927976698970166) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 747680004065902600) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8781623053369664536624) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297241) (lf 119852807815232) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930391) (lf 104465953177608) (lf 136904298930391) (lf 136904298930391)) (lf 3383707)) (node (node (lf 18143619751945) (lf 524332) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 1053965465221333064) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 7305586274501646270484) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162573) (lf 9150621006130030886998) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411962059) (lf 7231979448788838760480) (lf 131407411962059) (lf 131407411962059)) (lf 3424633))) (node (node (node (lf 106507) (lf 125353386082368) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 8486457137089800208438) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112082825364) (lf 936833390257324040) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 7674737355146901635140) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 96114251522628260181950494) (lf 1117010363385823296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 104576584816600607743361050) (lf 972885277557686280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455)) (node (node (lf 972878684850667668) (lf 524346) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8486466157489704943750) (lf 1144046255204073544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369781412) (lf 891813891221798932) (lf 15369781412) (lf 15369781412)) (lf 3457357)) (node (node (lf 6912532515) (lf 1116992771199516716) (lf 6912532515) (lf 6912532515)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 828759099465662500) (lf 7315693645) (lf 7315693645)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1143997877296545816) (lf 1138821) (lf 1138821)) (node (lf 303113) (lf 1053954470104891436) (lf 303113) (lf 303113)) (node (lf 101553310987325458780586000) (lf 104465953677374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192058031) (lf 882806693175001126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 12416491669) (lf 117653516124218) (lf 12416491669) (lf 12416491669)) (node (lf 9076770979996205891734) (lf 972867685371379720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693419988264583256)) (node (node (lf 954846693886673028) (lf 83567716073496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 1080976068271767624) (lf 13624713411) (lf 13624713411)) (node (lf 14698602703) (lf 7674512144379207122956) (lf 14698602703) (lf 14698602703)) (lf 3277089)) (node (node (lf 4228112407) (lf 14362001480) (lf 4228112407) (lf 4228112407)) (node (lf 5973286921) (lf 8412679184486756958292) (lf 5973286921) (lf 5973286921)) (node (lf 1108012517094375590) (lf 8781397859094644441110) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 15704612970) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1080990361923141676) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 720657306387382280) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 909828291207708714) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 1117015860944044090) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 891806189405683720) (lf 48933972287513) (lf 48933972287513)) (lf 140204310388927)) (node (node (lf 6715326495144419672198) (lf 7896161310237346398232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125907840311491) (lf 1053959967663112264) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401323098192) (lf 7969759128750899150860) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522871)) (node (node (lf 123705863954585) (lf 119860995244116) (lf 123705863954585) (lf 123705863954585)) (node (lf 8043708269824413548682) (lf 9150639019429028773972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 827465) (lf 7969732118148251156512) (lf 827465) (lf 827465)) (lf 3285391))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 963870381587365942) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 882787994900283400) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 936853188446388286) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1117024658312331376) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 128649974579264) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493337) (lf 114361557975048) (lf 123709622493337) (lf 123709622493337)) (lf 3260681)) (node (node (lf 88520954929301) (lf 14630469676) (lf 88520954929301) (lf 88520954929301)) (node (lf 56630687883331) (lf 1035953265466703944) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 6125039689778361270292) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 11476983971) (lf 131956428636256) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139978) (lf 7969876233336327274528) (lf 130857656139978) (lf 130857656139978)) (lf 3187075))) (node (node (node (lf 1155211) (lf 136348770959424) (lf 1155211) (lf 1155211)) (node (lf 131953275027600) (lf 9371927874227233570870) (lf 131953275027600) (lf 131953275027600)) (node (lf 65426780905495) (lf 101165807435784) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 7969930297422576746566) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 83567179038744) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011694) (lf 1117018059967332416) (lf 139650796011694) (lf 139650796011694)) (node (lf 120410617757850) (lf 1071965570347876360) (lf 120410617757850) (lf 120410617757850)) (lf 3227925)) (node (node (lf 10404224882845061103626) (lf 14630469690) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 6051252714582900473878) (lf 7986864231) (lf 7986864231)) (lf 3244369)) (node (node (lf 88859811120685952352403462) (lf 4832362540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 9150666053121420951658) (lf 1712335) (lf 1712335)) (node (lf 62129856929895) (lf 7453277329477995986980) (lf 62129856929895) (lf 62129856929895)) (lf 136348770959367))))) (node (node (node (node (node (lf 155653) (lf 83571943997464) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 116553870278700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695943) (lf 111058526748680) (lf 1695943) (lf 1695943)) (node (lf 69826438291535) (lf 7969849213937586257956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887652990688889487364) (lf 117657073008712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466531) (lf 9371972910223507357750) (lf 1466531) (lf 1466531)) (node (lf 119311441748119) (lf 936836688792256520) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 1220629) (lf 819738699897421848) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 1144040757645852736) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321741) (lf 5682263784414951669772) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 86871821664394) (lf 14227767360) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933166964745) (lf 8486466156383682871372) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 6125057705276382412822) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 1204359) (lf 1138752) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 1026937269984591916) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 747674506507681800) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1071957877524906022) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 131948912115770) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 855775192826560520) (lf 48934106603545) (lf 48934106603545)) (lf 16711876792)) (node (node (lf 47832447049751) (lf 1143997876692058136) (lf 47832447049751) (lf 47832447049751)) (node (lf 15235342531) (lf 1008922871206674504) (lf 15235342531) (lf 15235342531)) (node (lf 17114521807) (lf 6272568601973985820684) (lf 17114521807) (lf 17114521807)) (lf 3309863)) (node (node (lf 10671579287) (lf 16107044936) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913040457) (lf 6493992588950267789338) (lf 6913040457) (lf 6913040457)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 131950724382764) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1144050653250650156) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 891794094777597960) (lf 14430150867) (lf 14430150867)) (node (lf 132507124760752) (lf 882806693846089776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473613) (lf 1035953267949748324) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1117021358502264890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 855780690384781320) (lf 66526426767385) (lf 66526426767385)) (lf 3195139)) (node (node (lf 1253401) (lf 9150566928849641881624) (lf 1253401) (lf 1253401)) (node (lf 125908377182341) (lf 1026940568519524424) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101272225) (lf 891813890684928012) (lf 15101272225) (lf 15101272225)) (lf 3277119)) (node (node (lf 123156108132496) (lf 136353669906516) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388921925) (lf 8634058128869695373398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 7969741125347505913888) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 1368199) (lf 125353654517818) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 1053942375476953142) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 720660604922314760) (lf 119311307530437) (lf 119311307530437)) (node (lf 991349) (lf 936857586492899398) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 10201137176) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 963886874261880896) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187843240088) (lf 909831583300042760) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260685)) (node (node (lf 119309428007063) (lf 12214403126) (lf 119309428007063) (lf 119309428007063)) (node (lf 118211393151171) (lf 1053968763756265544) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 7969732111551181389844) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713499443340) (lf 8486529217773582450784) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194667) (lf 7305658340891777351716) (lf 7584194667) (lf 7584194667)) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 963853892201398296) (lf 286731) (lf 286731)) (node (lf 2617548809) (lf 126450682888236) (lf 2617548809) (lf 2617548809)) (node (lf 53331750412365) (lf 101166210785318) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361574202983892762670) (lf 828755801064947750) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 79174300680324) (lf 123154631229512) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515699) (lf 9372062982216054931510) (lf 1515699) (lf 1515699)) (node (lf 135804250415303) (lf 765702099425329160) (lf 135804250415303) (lf 135804250415303)) (lf 17114783927)) (node (node (lf 10268876947) (lf 9371765728147973521432) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047604256) (lf 954875276826345544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114603739) (lf 6272559594774731063308) (lf 17114603739) (lf 17114603739)) (lf 3195163)) (node (node (lf 981871590588432522) (lf 15435874368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 8855464088253328293964) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 6272640665065582018582) (lf 135805726941383) (lf 135805726941383)) (lf 3424599))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 1026938369496236076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 855760899175186440) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7674737338654227218470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433739) (lf 1008923973604081750) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 1117009263874179130) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 936839987327189000) (lf 66526426882121) (lf 66526426882121)) (lf 1007675)) (node (node (lf 84023517546408279848181766) (lf 1008889885857742872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734412161093) (lf 1080980466318344264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465285902494) (lf 7674584201973245181964) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3260715)) (node (node (lf 1302679) (lf 119860458373196) (lf 1302679) (lf 1302679)) (node (lf 113813212455107) (lf 8634085149367948017748) (lf 113813212455107) (lf 113813212455107)) (node (lf 991335) (lf 855785094605422618) (lf 991335) (lf 991335)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 100064618414134) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1116992771199549494) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1071938082556772360) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 7674701315354766327856) (lf 958515) (lf 958515))) (node (node (lf 5435957257) (lf 1053968765970890854) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 112155286896704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 936845484885409800) (lf 123709622509781) (lf 123709622509781)) (lf 3449251)) (node (node (lf 18143619768329) (lf 9150620972045170425880) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276495052932) (lf 1144034160575987784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 2617548835) (lf 136353804124246) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 8855446079352376918102) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 882806692772347936) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619))) (node (node (node (lf 4899151881) (lf 9060286528) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 8486421108292781178934) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 882790193923571720) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523817079) (lf 7674728344649111994430) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 1080980466318344256) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 891820483057057800) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 119309428072601) (lf 126456051843126) (lf 119309428072601) (lf 119309428072601)) (node (lf 1035941177349128326) (lf 1080992560946430024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076771388835266596) (lf 7453232284685629177876) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244363)) (node (node (lf 15369281699) (lf 100060390408236) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 8855473108646722584676) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 7010528450110397169700) (lf 7584194661) (lf 7584194661)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 1035911486239457304) (lf 548899) (lf 548899)) (node (lf 319497) (lf 954875276826345516) (lf 319497) (lf 319497)) (node (lf 62128917192781) (lf 101166881873968) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 7453277330577507614758) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253969) (lf 136348770959432) (lf 253969) (lf 253969)) (node (lf 12013838485) (lf 136347495432250) (lf 12013838485) (lf 12013838485)) (node (lf 118211661586583) (lf 891802890870751240) (lf 118211661586583) (lf 118211661586583)) (lf 9372063017957162926262)) (node (node (lf 117108257235077) (lf 1035911484024504344) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 1026932871938015304) (lf 5033730115) (lf 5033730115)) (node (lf 15101255839) (lf 7231790286609372577804) (lf 15101255839) (lf 15101255839)) (lf 3178785)) (node (node (lf 4228128799) (lf 17046683712) (lf 4228128799) (lf 4228128799)) (node (lf 5973352521) (lf 9150639015030982262860) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365720846534) (lf 7305658333195195957270) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277145))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1053967664244621356) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 936825693675814920) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 7010555475006696325162) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 1144034161180262490) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 1144034160575987770) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 101166478606344) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 118209782161559) (lf 1116976278525247512) (lf 118209782161559) (lf 118209782161559)) (node (lf 97926090784102505085681668) (lf 1008923970718318664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 7674593209172499939340) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 10625612834976808763408) (lf 128656551526476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 129206509461699) (lf 8486529211176512684116) (lf 129206509461699) (lf 129206509461699)) (node (lf 925797) (lf 6125057710773940551712) (lf 925797) (lf 925797)) (lf 3457387))) (node (node (node (lf 13221798021) (lf 1035927979182309430) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 1116992771199598646) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 792716001010696200) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 882809992917844030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 1144040758518464614) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 123151745351744) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 107764488110088) (lf 123709622509721) (lf 123709622509721)) (lf 3178761)) (node (node (lf 48930482233365) (lf 589868) (lf 48930482233365) (lf 48930482233365)) (node (lf 47833655337027) (lf 1080987063388209224) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504023779) (lf 7674521155976508391444) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947140) (lf 9150666042126304673878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411962027) (lf 7453340377673756033056) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))) (node (node (node (lf 221195) (lf 125353654517824) (lf 221195) (lf 221195)) (node (lf 7583834161) (lf 9150539923744552026166) (lf 7583834161) (lf 7583834161)) (node (lf 118761551593620) (lf 738678302235164680) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800679) (lf 7969885260326791331908) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833775) (lf 1117012562409111616) (lf 140200551833775) (lf 140200551833775)) (node (lf 14698569931) (lf 909835981346619400) (lf 14698569931) (lf 14698569931)) (lf 3326223)) (node (node (lf 972878685320454294) (lf 589882) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 44535120453701) (lf 1144050653250650184) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909249589412) (lf 7231979442191768993812) (lf 125909249589412) (lf 125909249589412)) (lf 3490125)) (node (node (lf 6912663591) (lf 4832313388) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 7010555471708161441828) (lf 7315693613) (lf 7315693613)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1138732) (lf 1204357) (lf 1204357)) (node (lf 401417) (lf 1080976068271767596) (lf 401417) (lf 401417)) (node (lf 101553901283135817486237712) (lf 666609712007053320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735759) (lf 891813892429758502) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647215) (lf 963886877818667092) (lf 647215) (lf 647215)) (node (lf 1351829) (lf 119852807815226) (lf 1351829) (lf 1351829)) (node (lf 1777753) (lf 1071946878649925640) (lf 1777753) (lf 1777753)) (lf 136905775325369)) (node (node (lf 1237015) (lf 954846689523925016) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1117004865827602504) (lf 14161584323) (lf 14161584323)) (node (lf 17114554583) (lf 7969660049559096819724) (lf 17114554583) (lf 17114554583)) (lf 3309861)) (node (node (lf 10805829787) (lf 14630469704) (lf 10805829787) (lf 10805829787)) (node (lf 99135164195684672269221896) (lf 8634040113371674230868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1108016365720617126) (lf 6494019608349008805910) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1117019159478976556) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 747678904554258440) (lf 6107603027) (lf 6107603027)) (node (lf 7583965233) (lf 972878685991010346) (lf 7583965233) (lf 7583965233))) (node (node (lf 7600842271574581133446) (lf 1080987064931844192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 1035953265466703930) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 909820588183601160) (lf 66526426865689) (lf 66526426865689)) (lf 17114783935)) (node (node (lf 7895918115861830975622) (lf 8265096191712208519192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125908377182403) (lf 1080981565829988424) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401323098144) (lf 7010555458514021908492) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359035)) (node (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 9150666041026793046100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098313) (lf 6494001599448057430048) (lf 8121098313) (lf 8121098313)) (lf 3309935))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 891795194289242120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 972881985465417790) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1144050654123114616) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 131948912115776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762026649) (lf 118759604551688) (lf 136903762026649) (lf 136903762026649)) (lf 3326217)) (node (node (lf 101715094462613) (lf 15033172012) (lf 101715094462613) (lf 101715094462613)) (node (lf 98530627489893313900199942) (lf 1053967664244621384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 6493974571253223391252) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 9371954915616207143002) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139946) (lf 7674737335355692335136) (lf 130857656139946) (lf 130857656139946)) (lf 3219847))) (node (node (node (lf 1269899) (lf 112159514787912) (lf 1269899) (lf 1269899)) (node (lf 131953275027600) (lf 8486511180285328752694) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104419557713788998) (lf 855771894291628040) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 8781623070961850581072) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 83567715909656) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011678) (lf 1144039658134208576) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321755) (lf 936859778536783880) (lf 6510321755) (lf 6510321755)) (lf 3277077)) (node (node (lf 10404368998033136959498) (lf 15033172026) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 48933703852103) (lf 8634031101774372962380) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 6125039690877872898070) (lf 7449927751) (lf 7449927751)) (lf 3260753)) (node (node (lf 127005875298467) (lf 112155286831148) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 87968782221320) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 7969786163542802956324) (lf 69826572574827) (lf 69826572574827)) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 83572212432920) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 117653516124204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 111058929401864) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7674737337554715590692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797105876965343236) (lf 119855827861576) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466515) (lf 9150620988537844842550) (lf 1466515) (lf 1466515)) (node (lf 14564384967) (lf 972865486348091400) (lf 14564384967) (lf 14564384967)) (lf 16712130743)) (node (node (lf 1243006692703223812) (lf 8486322012608304431128) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 175926223028272) (lf 1117021358502264896) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 5903624713299868942348) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 981871590588432522) (lf 14630469696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4899528713) (lf 9150548943038434689100) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 6272631657866327261206) (lf 131407143526599) (lf 131407143526599)) (lf 3490133))) (node (node (node (lf 1335431) (lf 1105992) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1053958868151468076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 765688905285599240) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 7305766428382346068006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 136347495497786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 882796790993436680) (lf 53332287348809) (lf 53332287348809)) (lf 1040507)) (node (node (lf 84022336846697872777953286) (lf 954846689523990552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 1026937269984591944) (lf 14161633475) (lf 14161633475)) (node (lf 17114521759) (lf 6493929530858903093260) (lf 17114521759) (lf 17114521759)) (lf 3162411)) (node (node (lf 12819095707) (lf 16643981384) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 9371927890719907987540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 843877) (lf 7969732114849716273178) (lf 843877) (lf 843877)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 136348770959404) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 100060390441014) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 909808493555515400) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 891813893100847152) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957261) (lf 1080989264223535204) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1144042956669141050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 882802288551657480) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227907)) (node (node (lf 18143619768341) (lf 8412724187497681911832) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276964839618) (lf 1035947767908483144) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101206689) (lf 7969885229540465754124) (lf 15101206689) (lf 15101206689)) (lf 3309887)) (node (node (lf 1008894837821472912) (lf 139652204838996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162635) (lf 9150566962934502342742) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030211084363) (lf 7453250305681208459296) (lf 61030211084363) (lf 61030211084363)) (lf 3424627))) (node (node (node (lf 1630343) (lf 126453166161978) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 1080963973643829302) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 747682203089190920) (lf 119311307530389) (lf 119311307530389)) (node (lf 958565) (lf 972886383511928902) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 116558433779736) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 1008922871206674496) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117012018962530456) (lf 936853181466918920) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293453)) (node (node (lf 101715631349909) (lf 112162400469046) (lf 101715631349909) (lf 101715631349909)) (node (lf 127008023044291) (lf 1080990361923141704) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 828753600833699860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424585)) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 9150639026026098540640) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315742821) (lf 7453232293481722200100) (lf 7315742821) (lf 7315742821)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 963853892469833752) (lf 548875) (lf 548875)) (node (lf 319525) (lf 128649974579244) (lf 319525) (lf 319525)) (node (lf 53331750412361) (lf 101166210834470) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090855) (lf 7453250308979743342630) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918813498284261508) (lf 126452897726536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606373) (lf 4832362554) (lf 12416606373) (lf 12416606373)) (node (lf 119311441649815) (lf 792723697592205320) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 117108257235091) (lf 83567716024344) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926222913568) (lf 963882476215304264) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101288607) (lf 6493920523659648335884) (lf 15101288607) (lf 15101288607)) (lf 3244315)) (node (node (lf 1302559) (lf 15704342592) (lf 1302559) (lf 1302559)) (node (lf 5973286981) (lf 9150611993433217990732) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 6494001593950499291158) (lf 135805726941351) (lf 135805726941351)) (lf 3490135))) (node (node (node (lf 1597579) (lf 14630871130) (lf 1597579) (lf 1597579)) (node (lf 128654538793098) (lf 1117010363385823276) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 882782497342062600) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762365821102) (lf 7674755353052736733222) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695883) (lf 1026938372113596502) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 981902372551442490) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 972868784883023880) (lf 48934106505241) (lf 48934106505241)) (lf 1711434936395595868)) (node (node (lf 84023517546408279781031942) (lf 1026904284635660312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 1117009263874179144) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144037465285836958) (lf 7969732107153134878732) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3309867)) (node (node (lf 1564831) (lf 123158993305676) (lf 1564831) (lf 1564831)) (node (lf 120410282221763) (lf 8855446078252865290324) (lf 120410282221763) (lf 120410282221763)) (node (lf 843849) (lf 882806692369694746) (lf 843849) (lf 843849)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 100060390490166) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 720658405899026440) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7969885249331675054128) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1080990363735162982) (lf 3288604689) (lf 3288604689)) (node (lf 12416639129) (lf 116553870278720) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043093) (lf 972874282441244680) (lf 136903762043093) (lf 136903762043093)) (lf 3514795)) (node (node (lf 48930482233367) (lf 9150638986443679940632) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172895966150788) (lf 1026943867054456904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 6493929535256949604372) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 2885984291) (lf 123159932829786) (lf 2885984291) (lf 2885984291)) (node (lf 59928551710733) (lf 9150593984532266614870) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609002) (lf 891813892027105312) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364544) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362477613) (lf 9150503894947532996662) (lf 4362477613) (lf 4362477613)) (node (lf 118761551708308) (lf 891797393312530440) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147495) (lf 7969876249829001691198) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 126454038577176) (lf 5570256915) (lf 5570256915)) (node (lf 96111964126363120197550110) (lf 1117009263874179136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 51133398212635) (lf 909834881834975240) (lf 51133398212635) (lf 51133398212635)) (lf 3244303)) (node (node (lf 828750302635278484) (lf 136351656640566) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1035945575395639430) (lf 1117021358502264904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 125909316706469) (lf 7453250299084138692628) (lf 125909316706469) (lf 125909316706469)) (lf 3293515)) (node (node (lf 15369281669) (lf 918834384642424876) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 7584194637) (lf 7453250307880231714852) (lf 7584194637) (lf 7584194637)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947482513244184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1026932871938015276) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192777) (lf 101166881923120) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 7969786164642314584102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385041) (lf 139647037456456) (lf 385041) (lf 385041)) (node (lf 1515685) (lf 112155286896698) (lf 1515685) (lf 1515685)) (node (lf 16577650887) (lf 909817289648668680) (lf 16577650887) (lf 16577650887)) (lf 2039929)) (node (node (lf 14295441557) (lf 1080947480969297944) (lf 14295441557) (lf 14295441557)) (node (lf 5033746499) (lf 1035940071326974024) (lf 5033746499) (lf 5033746499)) (node (lf 17114603727) (lf 7305577262904345001996) (lf 17114603727) (lf 17114603727)) (lf 3211553)) (node (node (lf 2080595991) (lf 13690830920) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 9150666036628746534988) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 7453232285785140805654) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342681))) (node (node (node (lf 7158066364012550996100) (lf 15435874315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1080989262411497516) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 972854491231649800) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584211025) (lf 7969786166841337839658) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433759) (lf 1144034161448697946) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 1026943867054456890) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 855777391849848840) (lf 53332287332377) (lf 53332287332377)) (lf 1720444884832141374)) (node (node (lf 118209782145171) (lf 1143997876692123672) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 1026938369496236104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555735073) (lf 7010528436916257636364) (lf 53332555735073) (lf 53332555735073)) (lf 3408183)) (node (node (lf 10625756950164884619280) (lf 136353133035596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314800843) (lf 9150611997831264501844) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121000009) (lf 7231862355198526914592) (lf 8121000009) (lf 8121000009)) (lf 3539307))) (node (node (node (lf 882795696851353733) (lf 1053942377691824182) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702699) (lf 918834384642572342) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 101165136265224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 891817192172601406) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1080992562758418538) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 125351037042752) (lf 136351858475160) (lf 136351858475160)) (node (lf 136903762043033) (lf 108863999754248) (lf 136903762043033) (lf 136903762043033)) (lf 3211529)) (node (node (lf 48929945329673) (lf 13690830892) (lf 48929945329673) (lf 48929945329673)) (node (lf 47834058006599) (lf 1117015860944044104) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772459235) (lf 7969669061156398088212) (lf 15772459235) (lf 15772459235)) (lf 3195205)) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 8486511200076538052698) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 7674701306558673305632) (lf 131407411765419) (lf 131407411765419)) (lf 3506553))) (node (node (node (lf 352267) (lf 126452897726528) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 8486466144289054965814) (lf 11879694480) (lf 11879694480)) (node (lf 1761367) (lf 747685501624123400) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 1117015860944044096) (lf 140200551833759) (lf 140200551833759)) (node (lf 14698569883) (lf 936857579513495560) (lf 14698569883) (lf 14698569883)) (lf 3178773)) (node (node (lf 972878685320454292) (lf 13690830906) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 48933166964805) (lf 8265096220299510841420) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369535652) (lf 7674737328758622568468) (lf 15369535652) (lf 15369535652)) (lf 3178833)) (node (node (lf 30239724199971) (lf 131948912001068) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448523) (lf 9150639029324633423974) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 7231916400593078714404) (lf 7315497005) (lf 7315497005)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1117004865827602476) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 693631310173929480) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735727) (lf 909828290939273254) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167016476820) (lf 123151745351738) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332287348821) (lf 765703198936973320) (lf 53332287348821) (lf 53332287348821)) (lf 16712122584)) (node (node (lf 47830836387863) (lf 963853888912883736) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235326147) (lf 1144026463994478664) (lf 15235326147) (lf 15235326147)) (node (lf 14698602655) (lf 8781316788803793485836) (lf 14698602655) (lf 14698602655)) (lf 3211559)) (node (node (lf 10805829783) (lf 15033172040) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 8855401042256591503444) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7453250300183650320406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 16644137080) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 1080992560946429996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 792714901499052040) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 7969849217236121141290) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 1117018059967332410) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 936842186350477320) (lf 66526963769417) (lf 66526963769417)) (lf 17114718399)) (node (node (lf 7896026202252887867526) (lf 9150539907251877609496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125908377247941) (lf 1117010363385823304) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401054597152) (lf 7969786150348663422988) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391803)) (node (node (lf 88521290481808) (lf 125358553464916) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634058124478226456714) (lf 9372062998708729348180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991345) (lf 828753601639006240) (lf 991345) (lf 991345)) (lf 3342703))) (node (node (node (lf 319495) (lf 9328656442) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1008906378532159542) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 909809593067159560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 891820490707484740) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 10200907800) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 136347495497792) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 130854232637448) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)) (node (node (lf 119307280507029) (lf 16643981356) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217785703672605851654) (lf 1080989262411497544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 828750302298767380) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260804) (lf 9371972930014716657754) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857655943338) (lf 7969885240535582031904) (lf 130857655943338) (lf 130857655943338)) (lf 3375485))) (node (node (node (lf 1400971) (lf 116557292929096) (lf 1400971) (lf 1400971)) (node (lf 16107577488) (lf 9150593966940080570422) (lf 16107577488) (lf 16107577488)) (node (lf 12618104419557713788950) (lf 882793492458504200) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986667575)) (node (node (lf 12013756563) (lf 918817891967926296) (lf 12013756563) (lf 12013756563)) (node (lf 139650795946142) (lf 1053968763756265536) (lf 139650795946142) (lf 139650795946142)) (node (lf 6241869909) (lf 1071967769371164680) (lf 6241869909) (lf 6241869909)) (lf 3162391)) (node (node (lf 10404369013426501148682) (lf 16643981370) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5436416071) (lf 9150539935839179931724) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 6493974572352735019030) (lf 7449927719) (lf 7449927719)) (lf 3342673)) (node (node (lf 127005875364007) (lf 131948912050220) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 87969184874504) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 8781442902787499622436) (lf 62129856897071) (lf 62129856897071)) (lf 10201686040))))) (node (node (node (node (node (lf 548869) (lf 918817895927611416) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 123151745351724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1958095) (lf 972859990736568342) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567638062) (lf 7969885242734605287460) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000834017446539126980612) (lf 119856096297032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 9371981917422762115126) (lf 12282388643) (lf 12282388643)) (node (lf 16577667287) (lf 1071944679626637320) (lf 16577667287) (lf 16577667287)) (lf 17114783975)) (node (node (lf 10182981044251920580612) (lf 8633895965198249279512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028256) (lf 1117024657037197376) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101288663) (lf 6051198665889813790732) (lf 15101288663) (lf 15101288663)) (lf 3326231)) (node (node (lf 119857371897994) (lf 15033172032) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852101) (lf 8486529206778466173004) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 6493992586751244533782) (lf 131407143526567) (lf 131407143526567)) (lf 3539285))) (node (node (node (lf 1597575) (lf 1138760) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1117009263874179116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 792710503452475400) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 7453340380972290916390) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 981902375839809622) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 139646433034298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 891803990382395400) (lf 66526963769431) (lf 66526963769431)) (lf 1007723)) (node (node (lf 84023517438318590189256710) (lf 963853888912949272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 1035944469373550664) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465285902542) (lf 6493992581253686394892) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3195179)) (node (node (lf 1302683) (lf 17046683720) (lf 1302683) (lf 1302683)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925799) (lf 828753601236353050) (lf 925799) (lf 925799)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 100064886734902) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 936830091722391560) (lf 14295916739) (lf 14295916739)) (node (lf 16174940336) (lf 909828291610361904) (lf 16174940336) (lf 16174940336))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 1117024657037197370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048106303450790821912) (lf 891809487940616200) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3318163)) (node (node (lf 13745439023113) (lf 8634085116382599184408) (lf 13745439023113) (lf 13745439023113)) (node (lf 954875284410613892) (lf 1080983764853276744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 7969930265536739541004) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 123156108083344) (lf 119861129461846) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921869) (lf 9371927891819419615318) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930565173291) (lf 7969759139746015428640) (lf 59930565173291) (lf 59930565173291)) (lf 3506547))) (node (node (node (lf 1677795333) (lf 136348770959418) (lf 1677795333) (lf 1677795333)) (node (lf 16040583343) (lf 1116992771199664182) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 101165404733448) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 1071965575314260038) (lf 958549) (lf 958549))) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 1026937269984591936) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454570648) (lf 972881979022753800) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326221)) (node (node (lf 119307817394325) (lf 116560447045686) (lf 119307817394325) (lf 119307817394325)) (node (lf 127008023109831) (lf 1117019159478976584) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7010510426915794632724) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 6778363941) (lf 136355548954736) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 7969741127546529169444) (lf 7315742797) (lf 7315742797)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 1008889888475185176) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 131948912115756) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395977) (lf 909818392046288934) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 828759099599880230) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112159850864778) (lf 126453166161992) (lf 112159850864778) (lf 112159850864778)) (node (lf 12416606357) (lf 125351036977210) (lf 12416606357) (lf 12416606357)) (node (lf 14430134471) (lf 101166075904008) (lf 14430134471) (lf 14430134471)) (lf 16577781943)) (node (node (lf 14295408787) (lf 963853888912834584) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 981896874993221704) (lf 1597507) (lf 1597507)) (node (lf 15101255887) (lf 828743704692031500) (lf 15101255887) (lf 15101255887)) (lf 3277083)) (node (node (lf 2214846491) (lf 16107044928) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 9150621000632472748108) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 828753600967917590) (lf 131407143297191) (lf 131407143297191)) (lf 3178841))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 1117012562409111596) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 891789696731021320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372026984762097385646) (lf 7969903258232626429990) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302663) (lf 1117010364392734806) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 1053962166686400570) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 1071947978161569800) (lf 66526426882073) (lf 66526426882073)) (lf 2089087)) (node (node (lf 100615582834835) (lf 1035911484024619032) (lf 100615582834835) (lf 100615582834835)) (node (lf 55531042054213) (lf 1144030862041055304) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465017401502) (lf 828753600296828940) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3457325)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 9150593983432754987092) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098341) (lf 891813891624452122) (lf 8121098341) (lf 8121098341)) (lf 3359083))) (node (node (node (lf 11074183301) (lf 1026920779927552054) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 1026920777310011446) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 738672804676943880) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7969930285327948841008) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 117653516124224) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764505) (lf 1071953475719790600) (lf 119311441764505) (lf 119311441764505)) (lf 3547567)) (node (node (lf 48929945346057) (lf 9150666008041444212760) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276964839556) (lf 1035951066443415624) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181475939) (lf 828744804740546580) (lf 7181475939) (lf 7181475939)) (lf 3506497)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 8634112172065223917654) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288167125515646877738) (lf 972878685319921696) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249))) (node (node (node (lf 1138699) (lf 117656804573248) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 8265096208204882935862) (lf 7583703085) (lf 7583703085)) (node (lf 972894631594852500) (lf 909811792090447880) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7674737351848366751806) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608588390430) (lf 981902372551442496) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765696388745191374922) (lf 936856480001851400) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260687)) (node (node (lf 972865490711134356) (lf 139650191573046) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1035945575865442438) (lf 1117024657037197384) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369781444) (lf 882806691967041556) (lf 15369781444) (lf 15369781444)) (lf 3342667)) (node (node (lf 125355399856260) (lf 1080963973643681836) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 8855491123045232099428) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 7969759141945038684196) (lf 7584194605) (lf 7584194605)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 1035940071326973996) (lf 401445) (lf 401445)) (node (lf 53331750363153) (lf 936845487368699952) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 855785095410728998) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 1008918475777507404) (lf 647185) (lf 647185)) (node (lf 1515669) (lf 116553870278714) (lf 1515669) (lf 1515669)) (node (lf 14430036119) (lf 936838887815544840) (lf 14430036119) (lf 14430036119)) (lf 8121147481)) (node (node (lf 14295408773) (lf 1116976278525132824) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 1053954470104891464) (lf 13356277955) (lf 13356277955)) (node (lf 17114603679) (lf 7453151215494289850380) (lf 17114603679) (lf 17114603679)) (lf 3244321)) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (node (lf 5436416009) (lf 8265105231896812109908) (lf 5436416009) (lf 5436416009)) (node (lf 1071983720075411622) (lf 7969741119849947774998) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359067))) (node (node (node (lf 872488965) (lf 15436177510) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1117018059967332396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 675621309442588680) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 855785095679164458) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695903) (lf 1026943869403299936) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 1035951066443415610) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 882798990016725000) (lf 66526426865737) (lf 66526426865737)) (lf 17114783983)) (node (node (lf 118209782210711) (lf 9150503878454858579992) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289283) (lf 1035945568885194824) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 7453250294686092181516) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 87046201075363972919787536) (lf 117661971955796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314768067) (lf 9150621005030519259220) (lf 129207314768067) (lf 129207314768067)) (node (lf 991333) (lf 7305649331493499338784) (lf 991333) (lf 991333)) (lf 3244399))) (node (node (node (lf 1105927) (lf 1080963975187660854) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 954863182198407222) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 855766396733407240) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 909831590682116158) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1117021359777448042) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 126450682888256) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 111063023042568) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 48930482233353) (lf 14227767340) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630687899719) (lf 1144037459110920264) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 6051252713483388846100) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 15235063971) (lf 128657893703776) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 8855446081551400173658) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 7969849211738563002400) (lf 129207851638955) (lf 129207851638955)) (lf 3539321))) (node (node (node (lf 614411) (lf 126453166161984) (lf 614411) (lf 614411)) (node (lf 16107577518) (lf 9150548930943806783542) (lf 16107577518) (lf 16107577518)) (node (lf 48934106488855) (lf 792721498568917000) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 8781560015069509140550) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 819738698689380376) (lf 10403111059) (lf 10403111059)) (node (lf 105015575691422) (lf 1080989262411497536) (lf 105015575691422) (lf 105015575691422)) (node (lf 14698504347) (lf 972886377069330440) (lf 14698504347) (lf 14698504347)) (lf 3195157)) (node (node (lf 1269787) (lf 14227767354) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 8412670172889455689804) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 7969885233938512265236) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 56628540137507) (lf 136347495383084) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 9150666050922397696102) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 123154362793995)))) (node (node (node (node (lf 1597573) (lf 1138746) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1144026463994478636) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 720652908340805640) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485287) (lf 936849888703545382) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187979) (lf 1035944471588290644) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 125351037042746) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 792724797103849480) (lf 48934106603593) (lf 48934106603593)) (lf 16712122552)) (node (node (lf 47832447000599) (lf 1026904284635594776) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 963886874261880904) (lf 13624729795) (lf 13624729795)) (node (lf 17114554575) (lf 6051207673089068548108) (lf 17114554575) (lf 17114554575)) (lf 3227943)) (node (node (lf 12819112095) (lf 15301640264) (lf 12819112095) (lf 12819112095)) (node (lf 50033081294923) (lf 9150548947436481200212) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584145509) (lf 972878684648833046) (lf 7584145509) (lf 7584145509)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 100064886702124) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1117021358502264876) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 101165002031112) (lf 5839151171) (lf 5839151171)) (node (lf 16175186128) (lf 7674737340853250474026) (lf 16175186128) (lf 16175186128))) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 1144039658134208570) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 972870983906312200) (lf 53332287234073) (lf 53332287234073)) (lf 140204243271870)) (node (node (lf 7896026205551489900678) (lf 8265105198911463276568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111747289221) (lf 1144031961552699464) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944727638820388896) (lf 855785093665898508) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473723)) (node (node (lf 1008894837821472912) (lf 126458065109076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478159274122) (lf 8412697199984778100822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 925769) (lf 7453232291282698944544) (lf 925769) (lf 925769)) (lf 3482023))) (node (node (node (lf 581639) (lf 9328721978) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1026920777310076982) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 936831191234035720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 936856486981271620) (lf 1728691) (lf 1728691))) (node (node (lf 936845490254913676) (lf 100065759117336) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35738356244535) (lf 139646433034304) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454570708) (lf 882809985133166600) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195149)) (node (node (lf 101715631349911) (lf 12214288438) (lf 101715631349911) (lf 101715631349911)) (node (lf 98531217821735768226848774) (lf 1117018059967332424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 7969714097152671875092) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 9371981937213971415130) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 6494001601647080685604) (lf 129207784521898) (lf 129207784521898)) (lf 3391869))) (node (node (node (lf 1663115) (lf 116557561364552) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 14564384979) (lf 891800691847462920) (lf 14564384979) (lf 14564384979)) (lf 17114800375)) (node (node (lf 14161240211) (lf 963853888912719896) (lf 14161240211) (lf 14161240211)) (node (lf 1144019320927797406) (lf 1080990361923141696) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6241869901) (lf 972891874627551240) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 17046683706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453641) (lf 8265105227498765598796) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 828750302432985110) (lf 6912794663) (lf 6912794663)) (lf 3375445)) (node (node (lf 819750800901554310) (lf 136347495432236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695947) (lf 108859503460360) (lf 1695947) (lf 1695947)) (node (lf 69826438324327) (lf 882806693040783396) (lf 69826438324327) (lf 69826438324327)) (lf 83572212318232))))))
set_option maxRecDepth 524288 in
private def p28073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x812114c07d045108ae03e822a845b01f41164e8b80fa3a2a117c07d045d0dae032836a8273018409c413f80c204fa0a0c0610281023603c808c811f01e4047413d80c204f209dc0610275061603d8184830701ec0c1418980f606221b6c06506d90dbe032836e86d301941b44fb98d021a7275ec31f1d793a060318e808e43067403081590e413ede03980e502f13ed62b080349f670a646f6408b80f2022a7d5c6830d391cb603a82d7044e1cb43d086e51f0e000c0414f8780ea065c16b8fab02f11c2e03a87190e2a1ee43ed872b0e163e1a7d8c1a103793d560cb8f5d1eaa06ca7aec19700ba0a8c7ae4eb18a8a3ac27d7c04b1f5b01e4069808a86e301941b84fab8e1e089a7d4c54303813e9e296852f1ea7112c27c470f9ea61c3a3a2c7a10e891dbe3a3876e8e131f643844fa580e2030c11d804101053e8e071814502493e8603d81a712e13e7e0ce80ba9d1b07440f747278e4e089a377c07d1d190276377809c9edb01747b64f7781ba0fdc05d497181ba257e1fc80ba8e03257c17389708df704143dc86fa8ddb016404e80590dda1f2c3808f77024918e631c841a9f3b0c0c0d94f9b80ea3cfa7bfc75b0da51b2602c80770d923dfa7ccc3151ef13e5e3ae87698fb61da27cac07d04aa02ea1dec07f07793ca606c81be8ebf027479481268dd3027437486ed0fb21f2c369875f00da001c1ad4f9385760c021dfc07f077d3e46031825701753e3e1c584189f1b3d040db4f89832e01cc7c44f8b87f214c27c4c0eb05463cfa7c3c227001e05e27c2c0a704f53e0e01b80869eff0fa402c83151efd3e0602c8f7f86fe0d72379c6f301393df614c82c49ef701640a581269ef317241d44f77853e07fa7bac6d70ef13dce374809c8f871f843e186529ee30b341624f6f80b200f41c8806c8e871ee43a14f6d81d6065403a82d7054605e47ae8f6b9e561c32118c07d04613da612d86309ecf01840d5848902751d5e3e587568ec71d1c3b146eb8dd6027278dc2d7013a3c6c0bc4f6584b618fa7b1c6f702093c960e88f249ec3016405f808300da3d7e36b86e09ebb03ac0924f0780c63c1a7adc25905f93d66136830c9eaf0b8c182473d8fc21cf27aacf2b0e2d3d4e3dc872a9ea31df43a386e69e9f1cb43d086e49e9b035413a4f3780f2035479b4f4b84ae07fa7a4c6ad0f9e1f843ef4f0784ae3c1a3ccc7e10f313d1e13983049df33cac39447d18fa61f42378c6f101391e063c687a90fe51cee3f087808da30c14368873a8fd71fb43f58ef88def1bdc3ed86d49e8b0fec05d4f19880e14b2393c09d1e321c9a392c7d90e493d0e0e7858303f11c7e3e5871e9e831c5c36bc7cb0dad3cfe02d809d1e5204b279ec7ed0e753a3e06d854703891b7e3ed86de8f83194c3568e8f0f813cee3318ef91e731ab474787ea9e6f012c0454f358fb61c9a364c763013a1b243794f338dda0272798c7cb0ebd3cbe1ff85309e5b01fc1fa80ba9e4f3c9c04e4f2b8f961c02794c7010f961bb2793c6ef1d860492785c0791e151bf63ec86fc9e1b027478686d29e4b098c791c063055607fa790c7b90e1d3c7e0ca81249e3b1f6c385423183a608c23adc7d90eb53c6e3858f198fb61baa0c3c07b030d3c5e05182748e4303bc09c47038e061ee43904f158dfa1f643694f138e2a3c3e3ed86f69d7701f4787472380fe3aea363c6c70e453c46391809d0d8e1bc2787c25f0459062e03d80f703153c363ec86e89e1701240454f09814602941804f0783a207fa782c2cf0d3d3c0e031826303a20802780c07b03150bee201853085f30bec05a82f89dff02dc17e47398c2a1afa367c6cf0e713bf60ed81dd0cc13bee09982c69df319ac7754ef784d60c1277ac67906ae11ea779c685059e1a82366c7a70d9a1d3c1834ef19d7e00d2368c6d10e913bbe1398a348d6b19dc35a4eed8e921cce3f687329dd71a9435a46998cc61a62774c11f054d1f163e286528f071f4c3c14ee78cfe1afa3cbc7ed0f2d3b9606c82748d971b2c39b82a69dc711ec3bf87898fda1e22770c1e104c208aa76fc67d0952047c23e4edd84be08a276dc25d04553b6619e83dc9daf135c34e443587620f72216c42d014e10d276ac67705ce0a92769c01b00620d1a768c1d304513a7e18f8e9e9d9f01fc1fe831f077d3b367668cff06fa33da766c393070233d2765c4030356125c2944ec9814e02dc0df4ec780ca0dac34683689d8b1d84761c7b90e053b0605680b300693afe0ea81d70cc13af603283fd06d13aee1ff83be9d7319fc34185269d6f18fc323825b1d6b101c05d4eb381ea1152758c3f91d5f06842944ead86360c7414986609d57059c2744ea982b203bc08c41c7815e070a0e0c1c701460702753c67f0d413a961fc84329d4702d40e14ea184b618ba74fc07f07fa0ee274dc07f06323a6a74ec3f70a57019418b836a8a4f14ac05b85269d370f541fa83b89d330fdc1b44e978d5a0c143ef87e10e953a560f681eb00693a4e27f86a90746179c748c4ef0d5a1e5c747c7ed0fb93a36130822c9d170764114472f847a1ab439787bf0fc913c635484ff074613c2744c7cd1d0f1fb43f5418581fe06125e5c65b0cae16642c9826503fd2e765ce8bad09422f2a5cec4a709662e72742c447089200d2741c6ab04fe0b7c16d4e8183b209741034e7f89f639f6354843d09dd) (q (ReplayFast.packedGroup 6 0x89c394871f1bca03bc0ad8f5d03f215f467e8f6d84b63d327aec29f107138b60bc80ed19ae025405e8e2c9df305e40e782c999c60b246224e2d980637960e78ce318ba0b5c7ae8ef9044d03b60bc80ed1bca38e410582951bd9389e05a8f169bcb03b465d4dd3806e0e2c1e78da980da30467af808481db03b4602c21302f1300e0ce8fde907306ac09c470f9dda0c12076c179199203b43878c6e8e5b177c41c470f9fee028c06c80dd190233ec156818f04b2092403a805d05ee0bf414f8f1f1d8602741f68fce855b31741568cd68e17005c045440b8aaa15ba156c1a904b20ab210fc60f0bb903b60bc8249039e01d402e8cc901da035406c80dd18de338c6408c31043e33ec16b870b0e1e089c80081b500063cd436e86eb08160212076cc6f02f209240e78cc9182236a410f8c03180a338c64082d70fd21cb4800870b044e000c07682390dba06d439580850a063c843ee8f8902f936a612481cf00ea017467182d7032e0b247b68227188a3174394872b1e6a1c8438f87430dd60a7c0fc82f10c0633f4698c25b04e930460bc8249039e01d402e8cc91822087c6718c3119020b5c7b680790e16089c62e81b50e563cd403085331e421bac0be83e709d606ac76580bb19e6096c1f98cfc982305e40e78ce30fd23db40728c5d188a06740ac81bc981f01847cf421f832e063c6e941799992303c6d48c111c1a32a46f28d31006e02fc7138259200e36fc0c7900b20120374716839700da1f4c36986d50472087c38486df02f205f404280ed09fe3a42804c24d1c62063c05f80371822303c80486d30daa1b6438486df0e32020c04281b50472087c281817902fa1f740768f88a01733246d48ca91bca34c48038dbf031e02fc01b805900e6402c06e8e2d072e01b436986d50db21d9c36f8719010a102c0da500b99923fdc71350079992401c713500980da09ec31e83971c59401e12c8ee49f4709347994e279952379469880bf006e38346d48cc91c4e092c16b819720021c2c36e86d3010a01b41e083971c5a3e8c06e8dbf036a14cc13a9005817210ba7d1ccc901b236a47068de51a6232a401b8e27017e4004369806d1f4635ac13a80d9016a06f40e181671c5e0e542a28e2c9f4703948008fa29bcb32a46648f3704323792801c1ad05ed400616b824b0e121c947ff800f044d3ffe16b819702f13ff612c81ad12e13ad60d68eb49ff714dc20c4ff986220d6a7fbc25904e93fd607781409fe7014c1a34ff1836a021436f87149fdf3ddc1a54eb584ce3ad27f6c5550bbd3fae37c86e09fd3156c2cc4fe788060da27a7c2371e9d3dee36b86f91e563dec0364f8181ca0412709c3cf010933267c08e13042633227f2c53703693f8e14686609fc30fdc2174fdf82be06f27eec04b1e753e061088f809fb70c5c7ecc48506d13f5e18b83469fab00cc1a44fd39d7e07ba7e8c459020d3dae0938f6b02f50ab615682f69f9f1af467e4fcd8d7a0be27e5c2d90f811c3e0bc870f044d3f26202852a992b0a6464a4fc78d7a0bf27e2c31106b93f0e2a281c29f8303bc09c4fbf8ea21ab27dec40501750bfe35e826705fd3eee3c686c49f471bd40824f99810600141124f8f8dc21be40824f898f2e13ba367c3170691194e36786529f0f035c1ed808c9f070c5c1a54f4f808207340418f4f04493e0665482151bca0a5470e4f7b820e127c0934f798d5a1d441834f77863a0c6c3304f738fc61e9c29c4f6181b610ba3b9c3d30ee61f8a7a1c14b1e3d3cee06b808a859303943f442c18582196416447ed81a606f2376c0630dd91cb6125872c8d930fbc36447e984963e1a3f3c0cb1f1d1f9603b8f788fc301dc7cc47df849e3e223edc05f1e851f663528f3a8fa701c47b047cb83223e8a3e2c0651eed1efe0c88f7a8f7b0fac7c047bb80e23e0a35ac6a50d6901b602c806c8b9f1a9c2e745cd8d4e17322e5c6a70b9513be35484ee8ad719942b5417980e605e2043c071010d089603a822482f701cc0bd417f80e605fa1aec05f06b9020e0388082874f01dc1d3435b80be0d6a1b0c05f06c10d7e02f835e82fb01cc0be41f980ba07e2096c05b0259049e02d81268253016c094412b80b604aa092c05b02490e9603b83a4810b01c4042408980e2022222fc66708bd1186333846088bb199c22e422780ea089a1d4c07707511ac635286b085b71aac16d445b8cce116a359c6a50d651ee63e987c48f171f4c3c547658fa61d9239bc7d30e6d1ea63f087de802b1f2c00a47918f961e4237cc7cb0df11d9e3ec8f728d831f6436047538fb21d9a3a8c7530ea11d063a987408e631d4c39847a78f521e9a3cfc7a90f3d1e363d4878c8f0b1ea43c247738f521dca3d9c7bf0f651dc63df87708f5b1efc3d647af8fda1eba3a3c7470f791e563a387948efb1d1c3be47598e8e1d623d0c7a10f751c6e3d0871a8f271ee43c947198f721c62361c7db0d851d563ed87548d5b1fa435647e38fce1ab23efc7df0d591f763ee86ac8f931f9435647c78fc61ab2329c7c90ca51b163e38652802b1b1400a46c38d860052360c6c100293c7e075805b1e3d3ede0c78fb69e97018c7a54ee180fa3b8276dc07d1db53b7603e8edc9da301f47684e9980ca3a621dcc07f0771024603c809083ff018c0ff43bb80fe0eea103c063040d080e03182028403018c100420580c6) (ReplayFast.packedGroup 6 0x3bf40ff4605874e18143d0876ca16f0654075812ca16b1134859c3270cc142c60ac813aa15f09240fc50ad833204b27b5c19501d605147b549c98a222722855c661215310042e8832707751ece3e487b30b95272633789c88f3b1ecc3ce50a780c204ec01480baa14b018c100802b0175428e22190a18d22198284fc19f20c140d62aa8fed206a176284ec3b107c540b62b8856f00a640b284bc2e7060d40c66508e1906f2386a79ec07f00fa19542ef4f398cf615443e047398d0e1ce2774c6810d3d395e01581fe9b57418c29d4d3f89a2426a3c2c65b0ae11b163c286c49a77132c8084d2987e218243d086f091ab08dc1198d3a90ab34a411a8df2908701fc03c842507c121061d184ee907f12d421d845c8e7f01fc03d873e905b19f4774481b8d56409239fc44509f1046e08d8029015204e40a0873f05a620f239fd09710791cb626a90308d971ecc39f45c79e721aca153c07f00fa087a11cc23911aa17bc42042398bc617a4421415b8d563cf208dc81d103e02a401481410272056c11c84cf023508e601480a902823d7c416415b815200a40a08f5f105a02a4014814102b6404440f881d0237046c338827f0cc61aac03f807d1056208c21d84fd05be0a9c39a873d0f861ea4741854b0b8e1cb20adc0a901560bdc01480a902823d7c416815b0d9620fc03f807d0bd217cc84e885482b700a4054813902b6207c08d82388d9702a401486cb027113b621983e08473208c338827f0cc61aac03f807900fa01ec16f8dab054e38dc69f8e570e6e13b43e3823910351b2e08a80a9005205047af882d103e207433186ab023609fc338882b104613f416f86cb0f8d3d7e03f807b1ea51eee01b806d1ebe1eea84ecfed109d426e34186a09f6b3ed43e35099a04a116a84bc68309aa1a827b7c25d03b2080278acf6f1e2a049284ac25721213cf62f482210fba3cf416d509383be0784330509183a20802847c3ef062a0d847cb83a8a11b150c297508b81d61d7a844c0c3019a307a843c14f025542162e1822aa1070364840c19f017541fe06c907d834202ea83dc40506dd41e612a8ed0a0ef00c48278e8502311fae3f587cca0eb153c2b5507380a63fba838c2711d2d35ae6b5835aa0df346c0a78d00a0db036c0698d18a0d700dc1e38084a0d30dfc1af46e39e421b8c0425067899a0d1a832c26305ed418e3d387e29fa3011c7e8506180fa097c05d505f8bb63b3a82ece9b1a2d416e22c84c48def0e3c22c86f700d9416607e8f010a360be282bc0e301d6340a37bc6f7020d415636186d4a0a7029417b475f80b61d7a828c0530069413e2ae82258d1e19820e6c241039a08cc112504d87e615ec1ae504b834603dc0a05049890a411e201836ea0670ff48194d519aaa12146a85045834a097c17b44618a0214e43d2873b06ee1182821c4cb068d09f606a808c84ef09f40528276a083101c750503f8872127422e503d8f061fc281dc6850d3d40e632d856ea06f1114235503584c23b42819c31f06d540c63419022869f0a6c78d4345868a007c1a7502f81ae0232816c319068d40ae34e90298caa15c2813c2950ae140963c287e2a0470b4c3505021888a11b280fc44508e14076222901b867a11c280cc6910589405e2fb86b0a02b1f243d985cea027196c2b8856f00a60c6c1a35011888611b2807c2810539403619e8572a01703c40c15009884a1522803c5550bb13f7e3d285389f9f156401a4fb58f0611727d9c66b0d313ec612f82fc9f3f1d543bb4f998ab2155c01a4f5d884a18fa7a7c1a503053d2630e80ba9e6b3d2434c4f1b8aaa15c277cc7710f3938be1fc842b0175383603c80d3017537b618b83689b8b013404642f185ae0bc26dfc3bd077e0c641f24d9d81b63f0a4afc1a101b6257a6cac55b0bb10bb612283030de21d141764d6d807a0de41ae8d6b9efe01b2664c25b0c7a0fec3154c9580463c02602c1a301ee060a0c2c4f50309300e07e81828e87066415181248e5704e40a0848902e90ab6078819b0305025618b84971fcd01a636f8f351f310176664809500ba383465d80691b8a054471c82ad1ad901a671c8cbb00d20ab61058fb280d332ec6b681471b3a0364601405d812a01740348c6f0e5601746b5809519920ab405e8c8101823c2c61842ad839e0ab2395c05d017a02540a18fb08e53037413d405d9ad6084c02e46038ac63ed22c2c25b19f90b262c2858b0cc1089e06c81bc81db02d40de405d9ad6073c04a8cc9180a31bc64082ad19ae31bc124805d1b7e338a02ecd950492063c0e7805d02860b5c07682c9044e3174394872b0e3e1d0c64a81cf049203bc301806107ce037403c81ab017533f631e827a8c0702d412d813919fa0a7c0fc860305e1365666b8cfb1b2a338c1248dbf9fee035464acc311e9e32526cac18f039e01740a180ed07d633cc1648c5d01de06ac24b813a8593073c07587e8855b32046228145055a0b226b5c095028632a46028dbf02a2055c0a58d6b1c5e36540778f669a6f0c8c1908660980b332404a81430e4f03647d8417980ea092c78d40ed80ea092c16b8726812b33240bc80ed012a32ec05f8d3704163cdc6f64095980a0252716cf77068d37961fb836a812b31bc0768cc9012a096405e8274812b03b471680951862030464040959df205e407680951992335c0e78ce305ae))) (q (q (ReplayFast.packedGroup 6 0x35a22cbc59b0caa165a600c16b21d12ffe1cc83851cc921d61078e488e8f398c385c3791cbd18261c2860780ca018c1098e1a82cb0594032843f86fa0e5c66a441781421c2a20ac4432035103634690c8854319ac35841f7876217620b2c39706fa0bfc03281f7093612f425884bf0a6e129445788a1102e31fc0b2901083ef1054207837d00ca21d45ff8063194e30040308c5b081a105c17f80b3015e015c0138cf71bc6050c0b4816b188631fc07181911f8e11d426f85290a5e13ac22286af08e23fac7938f330dd61bcc15082a30ed21d1c67086bd19f2181c30485c30aa207dc77a843f002a0e9401f8cf3185e0f641dd4feb80c601946538251049e33e435e8ce09f8f01940308c5b0322038c0318ca7016202bc3af8251049e33e47e38ce090eb019403b807319e631b427b88749bc701941be80af0142378c0df8c7e9bc70bfc032837d19ee13a40308c5b081e0e246758d511886051440b88071b2f16d419e88109aa305a423484e890031a1c4004c959f2e0e92446c29708e1222618a83a4910b06548454875815e3252426c68921e920fe1518f26904302147f58106902b433c66a47a3a0aa01b217fcde309360c2c05780a100c6018440a8143038a208434184cd1b2e213486b88891aa221f443a85010f4a1e8c39d8e8705fe223428d888521be20fa446c89521c61ad217fc1431aa202bc05081c500ca018c0308c7518fe31342bf82a305fe223286bc0af0142050c0e283971c22435c0a28d4f10912146032837d19a921260328848909b02bc0508143038a212c42683971c2121261be8c4290432054410884910a2047c86e50dba1a2438243ac5010a75214641088809093212441080af014220540a181c51aa2018c03090da9093208405780a1102a050c0e2806110923544626484990422054424811f11010bfe17f8c7a909302bc050881502860714059887521ce14bc0328c7f00c631d42bf80b10142018442885990b36200432e86bd04f60b2c4248c7690a3365c4284875902a365c4264821815e028440a8143038a0c2c059806500c60184873852f072e384441090d7023e213443a85990b36197435e82caa1af0194030837d18b521d643a80af0142050c0e2806b1c2206c486b4e1180ca0df463f48758b5a21d240ac81505a6384286bc5ad1171205686b830b21ca439c40a88010b5a204a86bcde30616439420480b3016202bc050852f09aa435c40a50e59bc602cc05790f121a2439440150f185a6200a86ecd97109535760308d5ca19f0dfc1c58e5c9c23439c34f4de3a1ce1a7240ac80f082a20526e1c43908b5365e34282cf219d35b61888d6c90af01940318ca71bc608547084849909209cc42b430ba1e20b4c1854d7b8412082c666430b86161fea17fc2ff0b350c2e05780a1038a43c418580611af6365c86e8c61190a05146248299041a370a86ec0af014207146bd8d9700c243740a581510416355414c8dc2a1bb365c0308d81028e357c14c820b1b8535ee031806121ba053c0aa81571a9235ec14c820b1af14376031806121ba05340a98c51186e0a64627c20d189d4376031806118ea31340a48c39053243726e1c0611b1232640a58db89b2f018c0308cad1b2e052c6e150f7a1ee43e445484bf110143e625484ad111143de4078803094a202a87ac06500c2110c24c50e7816602bc34190e6a1e719fc34e50f1861602cc05786a12136439e33f852e90e3336c0a68c54861702cc05780610616439c0a1852f099a43a44388d4f1abb31646ae8c3f00c243be0a28c549abb018462c8c789a9f008c00b811898b331640a581511a9d31666ae81471afd21c68738143061643a405980af0a5e1334243806300c23164438815121bf051c86dc2131af521c618590e7015e02cc2978487099a050c874829718b2126c86d814300c221c46a84c5982860a5c874806500c6009c00b8c59187230ec621857f1aa20ddc620834b219221d40d888b898b3050c8748c5921bd43b60fc87030259437e05880a1052a09d486f4c59828601940318061004e005c6a8814518a2316c2bf837718b20d2c8648832a1d7317c0a28c46a1d302bc05081c4a1cf1fec18580af0166439626a852ea1c72254173886aa1c302c4057806300c20bf416050d985ce1ad46ddc3051aa71d443fa484d909a06c44244d519112200c0d8886a90e3052c0a883851aa121be0a581511aa5208645481b110dd200603280630c2a166a185d0cd09360c2a29ed0c906950c2e18588210a7a1fea3d5d0c9102114f60d8882e861702bc05081c50cfe02cc032806321b210cc29e830b10d620040358c7f18ea15fc2dc8875219221c229ecdbb101d0c2e86c853d0f561d441854dbb80ca018c444806b18fe31d42bf85b91172432445b430b80c636ec63a8211061631da6ddc21b1b760c2e185863d05ba3b9a67ec0b1014233f286fc0631b7631d486ec20d18e536ee109821b1b75436e0318d59042630e286cc0631906084c6e050d784ea191a86ac81310060d5c40550d3841e082c6f850d18cfe1a7a867c06300c20a0416350cd8cfe432e169869ea193019403190c78aa6166277ac6791f763bd2862c6d90ec20dfc1ad800700d93bb67768306a1870c441ba835aa1833b041b550bf880a0daa85ec55b0bc13e4e1318f92a1770f6485cc31907711e8634586be8edb) (ReplayFast.packedGroup 6 0x5bc3fd41c784f22ffc0508545038d1d3e3d3874e8dbb05a40a1814522023212185c30b02d2040c6ae814322010c2e617830b10a233622cdcd3b09b2202a185cc2f04f2166c0b48061185e31540718279180230a401f8cc707820f5466b83ef062a1b7437f830b032a440c63346dd80c632840588057004a1da488383a7210a32ca185cc2f00ae05a40318ca100c231546008c29198e0f0413c83d519ae0fbc18a801518f2216420480e3024e11d423b8cdb06163ac426f8445220613e200ac03f00e2038c0c890fd01821b8436e8f2b002a1d9c0fa812490b3331c1e08169185e3004614803f00c23154071854518f221640c890fd08ea1b847958126998f05a408180b30142009c00b842f068e34ec2a2885980c230bc62a827902d2040c0b68c7910b2150466d4c2f870a09e2600c0171f0d215e138830c909b151c600483b87220e5c738480988ae041a303c53302c911867c790fc84f309e403286071f8e0a544268857041637da13cc06502d202c4050801719aa202441d8c7f1cba43ec67a8461018203346178cc7205e109413c44618a6601940308c5b028a118287dc53300ca018462d814521f53976032806118b605a466a8809107631fc0c880e3028a049c79587170dfe397467a80cf02ca06d272ec06518fe02cc050842f1cba00fc0238c2f07b633aa72ec3c10dbe019487e8e5ca20f01d40e786c2a1ff00fc87ec0c1010920ee032883b189633da45ec691059520ee032806118b6052487f806500c2316c07181270dfe3c3c00b80a12212038c01f8104901305a4032806118b6335445e880921fa33dc0a484ab093e152441d8ce100ca018462d80e300c6329c3a186ff1e1e028400b91072213022c6175107807e041a41dc0b1015e0bdc05780a1037a0b4441d5105820e1be43865103815e008c0c150ff80ca018462d80af004606540c18c6ca1fb01940b4806118b643f40a18145220231fa87ed0ff21fa440605780a1037943fe0328cd502d643f60b48065117a14cc63f880919ea43ee067846180ca018462d819101c6018c65380b1015e015c0da87171e561f2c3a1829f08c1202645e806500c2316c0b481030a8a31fc0a285410a8a01940308cf702de12ac24f881710121a7487bc65708d943c601f88218182208245ec8bd01660284219806519aa43c487b50f98cb611c287bc06500c6329c2e085ad0422233c663863d0b2d43c616990f0a1eb0cf481c8470917b019467a8475016602bc17f81650a5e22f42dd88bb0b52200445c50f188ea019487b8cf721cf0bfc27350e589d2139c871c44308e143860328c7d19060dcc63f50df9aee33ac1c48cf4a1bb0dcc65550d798660dcc616508b998a0dcc66550558b36335272ec417185d381603280630d1a16626bbc37d20a9021e11d80869aa3154c2b74d29841e3432625c0af014205ac0de4c45988a33541c78e5c988b0e0c1ba8cd290eb21d47104c4187020e346754bff80ca0e14766482f87220e647394747841638120b4c1690e8e01944178bfe987702c405782f6909b09ac10788568e8f05a4032882f19aa0e0466d446185ee33820b4c4610a8205a2206c0b1014209ea0b4c40d02d21d1c1be837719de213466c48af8baa08aa3a3c16900ca20bc66a416988c21034032806302d20ca41c583790a821d1c715820b053238120b4c461081a01942a088af02d20e5c45bc3851cc522be230840d0a82019441788af219e397a457c4691a9d213623481691a9d21262348118905f0a5c206459b86ee334a230c461105d134e1cb83991cf1103603284d3188610341cb8d74881b11842698065188602cc05780a1073235dc2a082ff117a10cc2d485b5117222dc400840d0a5d134e1c2859b09a60bfc3fbc68309a21a72269c59b00c630ec23087f709a622f42bf85b51172103445b44d380c22134269816e8fef0e0462487f718923544424459b8b3622bc17f90f709ce3122457c061186e213461c88590fee312242cc14d08ee202a426c5430a8a31241bd8c468b37018461b8c3f08c2166c61c816b18920dec23b8c470a8a22a22cdc061035e05bc2cd87f78a8221222cdc461016602bc17f87f7115214bc29484df06ae111445c84710b3621264248c468b371abc0308c370322018c61d80b30142015c219842f0c6618541ea83db1896311460d8251018234a2230c0b3015e028429981650b360bfc4268859188e3124219842f0782354423084df0a52111423883d5067a22ba230cc4900c630ec0328c43004e005c267848706ee15fc620834b219211826b4c7611e623b0c7998009024d354605980a1085e0f0421984e909ce1054221847107aa22be6228063187601946218c95114315fc46088ce90b314cc2cd80651aa20a5c66a484d8a660bfc2cd80b3015e0194031849b097a12c42528d69114222bc467884d21ea14b4348902110b235440f98ca6a0ab0ddc6774d51852e166c6a8829b191d1186230889e8f57205c34c85a90cd2204c2da87aa9aa3166c17f838106ee08346a8501b8aa615c26a8c063195a32846a88ca4918316a42da88c09fd7196c32a84989f8f02c405082749c93154c2b94de389ee3c02304c7690e39166e30482970b3535a625e84b1094a22bc450868d21e9166e1c2859a992b0c541f780b3015e15dc400852f0a5a11d42758c9506c1166e03280630426)) (q (ReplayFast.packedGroup 6 0x1f2c5f785f117211f2e2f185e70bca2e2a3d5c50513551d0e348868f06d9181e34785530b2518162de85a716cd134e766838509a517163488497058d166e2df85bd16bd14f65db8331171d0bee24782fa88f30e5429b841c88c3074c0f74415834e402a206c55f00690d4e18b8e9886170c4c1e183a484f3076476d425187fe13dc29642438ac20ebc2ec41f584ae08020e5c04d0115071e1c383cf008603141f58311038e430c3ae8f310eaa1de419984b50831071e1c383cf0086031425184a906663e7c20c4169894612a42578bae802b09e41c2801500c2018c62881f5189d0056617801480af0a542b9401580ae00540e381690396439c12182ff09d1090e08190e28397015c0e382790a8235da0b2c4fd0876116a02bc057002a071c185827902d202cc050806302ca072c0a3825104860d4c6258c75190615fc46788c1067a0d562a0842e86a7009c00b835301360d221a9c14704a2040c05980a107820d4c69d90e919060f542198c9519010d4e0a382510486139c8808541190509460138017069609442a990c91c0a1a6c272425180c620cc2bf8cab109a31d2121c4d705fd072e00a87fa82cb00540e38169020605140b285330486139c274881704a210540e5425182ca05a40a281c70936005412187ab0faa1e9c02b88070a0614e2121c1650a660bfa0fac295061505960b48145002a071c1858279004e005c40781650d36134426b853d21a905960b48145002a203c0138017102e05941a581f50cd219b4864881283eb00540e38169028a205c0b284e5093609e403280630d321f34743851110321ac42fb85970af6204a0b2c165002a365a0e5c5b51021059600a81c7093609e40b4810300ca018c0138017068e0d2482184d70b36435440b84790b2e43242fb8687103202c63588e890d31026e2a9902680af0df413c4025807e3fc200ac27902d20c2c0e38c2f004a026c1be816b028602c4013801702ca0d2c1a484d909b6133c1e0801503ea072c67d8c831866015c066824280af038c058805704873d34665405783220c541f78077016602bc02b82428397050c0b58165004e005c1a584d909b6133c00a81f506920f0407180b3015e015c6008c31183e01dc1f783150396064461380cd0487090c1aa876906a60e920fac063195630046114015802e009c1a483c10696115c0718063007e00544108c74802b020400b802706920f0405980a100ae0054641843303ea094463b90890c0d094603280630c7a165c45041f58486094463b863d190d05960b5814301c6018c02b8027002e0594038803f081a33ec6558c8307de0c540c880c1002a0f041a3845709b2136c08388510dea1bf436081f50f9510360b2816b0286126c032806300ae21641e0833d08c21034319863d084a165c3a1801517fa2fec6408c8707de0c542bf8251113e22e430285010b8a418c29f474380c601942cb8caf0af620ca230c03f01c6018c3a1846118e91d0e0408057002a31dc84482430c0f181c0ca819918c631ec0118f4e8c0f015c01f807101c60d5436f8084802b00fc03880e30322030400a90fc82cb05ac0a180e3016602bc031805702ca300442c8c31183e308c1e0807707de0c540c881cb184e0334121874306aa11d43b483a5082315041a9c4eb0a51072e0318c0118460194206863d0afe165c419416582d6320c0b28fc7199505960c88cfb07de01dc0318cab0286038c02b80cd04863c9c14f82a31876339204dc025185e071c185816b028605a405980a1004e005c0e5809b068e0ee41dd845709b2133c0b28353011a30ca0b2c2790822059444b441180ca018c2078411115222ec1ab88b9082f18342cb4353807e13ac0718c830322041c37a870902f613dc638409b9f8e105a00ac6e10dbe3cac1aa812701360d4c00a4417804a0f640e381cb185e09e420b807106fa30ca20bc025038e072c617830b02d6105c7088c82882f00941ec83c1038e072c617814302d2038c13c806300ae064420b8c331846309c06786070486331c0da4417832230bc0a1816901c609e40318057007e030487f8ff10dbe181c1aa8cab0486332a0e5c3d510b1009661781c7061605ac0a1816901c609e405980a100c6015c7e381cb004a105c5ff81910a8210bc1e083d706ee32946628c2d0486033487f86df06a9105e13c81c7185e00947e3830b02d6050c0b480e300c6015c20b8c5507de0ddc6528c7d198a337c1218191019a20fa62ac37719d9105e20b830a8e870644066875e882f0b3461d402580e201d40588025082e08a461241cb985e09e40e580711a55072e13c8c2f18aa3f1c8458243038e0c2c0b590e1019a06440a1816901c6015c1aa874300ae33bc18880470d86072c14a8c9686ab1bfc1aa86ea8e8709e46178c551f8e422c12181c7061605ac87080cd0322050c0b480e306e6181c3a1830319be33540da4743848603340c88057004a06dc38b8cc71e5601d43a18cb71dba337a695c41721ad33560c880e300ae1c5c6638f2b00ea01cc3e58cb718d60a7c822485181c61d7c3b384750dea2142663c7170e263cac3b3835586aa049a62ac06321ba32925ffc37718f9216605980a1004e005c21784d9068d21464288106841734cc1058d2a90a3115c26f480b8e76116a36ec4550cc1071e13c8385038e0e0413c41c78dba05a40818061038e) (ReplayFast.packedGroup 6 0x2b3a5cdd15522a612e42518b3c87570f846df83ab0e4524e625b84c3127123fe5cd8a05098623fa5cdc4ab095e23ea59ccb9b096e128459c4b9b965212ac5cd5159959a12ac57151578d1a16528aacb9f127a12b459651539266127c4a05151907212628a7c31706d9172e2a785ca9be3323c6f0820f1be1452619891488f0319d43c086b0a29b354c359514b814e14c28a4c32f1635451e198832f161d109e21d843d173d107e213841f01752e662538b9889e31a9c27f84f0a28b1a34330840d8aba10328a1d0830069450619b8470a27f110c238913d80a60d2489dc03303dd1e063c0847c9db71cec76d47b18cd61ec289cc0531fa544de2f985e5147d44d630a86411ffa18fa49fc4bb094224fa77ccef907a53e7e1fc85288bf70b9c2fd8f9e97b72f6c5d84ba58a0213ec5d251338d0244c6168869e946b1a147824a339466178c2f485e5146944be28084fb164144b61ff85289f7b100474583be8f3b1e742e5406580ca3ef2895c03308a938162668fb8971338145c451299a6e0dc2888c2650ed9443e8878b1f09522492599d1111666128c4955127814e14ba744c6991d121aca892c4bf1659448e05b842ea24317d488a511f889a3a5288ec4070a51446e34386bea23309cc4fc5117889a357276dc7a50fde3b6a88ac1b11eb33d643565113889a1982888c49f097224fa887c4a5097e24e2886c69f0d461a0c2704edb8cea3b6a76fc43d1dbd442e3398b36a21309b486c510783a21662881c7a90fde1ac2880c3ff07752dee0e990ae944b2dec2fa85e714492dee5bd85e9142543f600e8033068d08962a98224a1f72c2c2818b22a1cf439c86250e9896612dc25d892a94e319c43368a70a1cf12d425c8b54a1c72ec425e8b2e94fb29f42588a6697b3140427e8bd8a1af435c57250dd84da0c1286bc4bd1599432653784b714b943164a48933096224f2631c3ff0a5d13b603c807f013e02b42764c31a19230c463190c4a193437486b90c8a1c313ec5d150dd972e2ebc2558b22a1af128425b8b32a1ab0da42cb50c996aa127c5e650c5973e12945964f358cc63cd2861c4c1094e12f449350b588863572859d0b3095e130c59950b3925612ac49f50b1814e14a27c2c0b91f0934ae69583e2a15f09541155099817214a2789c1071e2606d2278c7dd0f2e13c273fc31907751e663cc8e7e8f371e6c2f385e90bc6286a50cca190bd2178c5204b939726179c2f48a1c972728fc2fa8b92a11b195c231869c9b7736ec359508b8886133423550898b3216547edc40506d12fbe3548fda97231d2c1864a3d864e15ba50ccbf90bde28fa3cdc79b172217d451e479b8bda17bc50c478b88f61e2c3cd45bb97de16bc2dd8b5a97df2fbc2da8b6a946742242f785eb146542265f785f31479421630c859704ae1902841c68f20eb157c330506393b613ec4e85059888a11ac810831900a20d22822c68d0cc1410e4da850313b526be4e98503135d40fe2228053009e11c2813c26d1d2d2e865d084ff16f126ee4dc84fb137540562f987a8978b10ec21c8bc49ba70cc41978b16877b374c1de4edb8d623b6c29c4ff18be20cc477049cd89fa14044e64fcf87ea3f3a7efc05306953f6e21d8ee097b713f42808bda9f9f10941de4d979eca365a7e3c50112d13efe2ba857106823f3a77bc2dd1ded3d967b286469f3f36ec66a4f699ed2191a7c9c68f058d3d663a88f589e9f0b44270869c9dc3199c84c4edb881217dc31f4ecd9ba60eea745c32521652f2625084b3179138162f28e049ba702e40538dd29cbb18fc3208e1384ae384606e827497132e242f985f114312e2651985f5171138162f485e71429374e13a8dd2935b0d1c2b949a9935a26a428189ba935b141428089ac9bef012c0464de3864e15926e9c3f5080219126cec3f50775365e20086309aef099c32247b38d4e153c2f287b29abb1a243304d338d021672695c3bf07ea0f92676c5af0b622db23a7c74f06191e663cc8fde99ab19dc17386b299970c9c1df4cc78d0e1672662c327063215ba64bc1e103a615c264ac4b3096e2d420c5c1a30315321e06d8432990342d41df4c7d8aa61a042c94c2f896a30ba631c4a7097a2c7a407ceb30cc11fae22786608f73203c0b943099f7e0c223d8c7eb0d31173e3dc87b10b9d31560cd80ba989f1a9c80a4c4b896212cc5af4825802a20925ffc66517fd30ee1308640986312c4259849d167930be258849d124d307e25389389803066c0e14bff8d4e17942a790148e5706ac3954179832e05e223cc0cb08f1235606590c490ab235442a4bfd835a4162178c24b05e11b2606586c8810f01040434bfb870a35da417c385105d2ede0628e12971f09648414b8b8342423240bc0c51ba51f961f887e48fc30fbc3f047db849a1f6a3e9c0370fa5076e0ed881686170fa41854251834e09424d5c1a71bc5233e0ce90b09183179483a48bb83523e4a35ac2e70d6922e6280903e915306846ce4185834e0612450c5d31dc1227e12e8e8a912f0ef41dd8445063211c242cc34908d52146203884d84c202ea41fc4031fb520ce2098538904307440ff481984ae0812374c6e9000200346b548178552080a409c1d10405204632f82c6901f04fc7fa8174900f035c04747fb880e06b435e852c8fab073c85747ab89fa1eaa3e5c7cb0faa17b42f58b888fab)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9638d86e49caf395c05d51fb807601b2438c87102ae052c6cf4cbf997e0e0465c51f9840a08041598efca3ef00dc04151f581d6049a8f9d093045147c61ff84f7217147be1ff90b8a3db424c76e51eba0b213e28f4c4770989479e18a83ef06b9465601b806ca0cf17bc2f58a089ff703ec0a04e7f87ea39fa3acc01b0eb135360d3818298a706ac09f4c3d9a9a314c61e475980620d22373c7590dcd262e4ea88ed0362262a7f2c0cf1fc907660ec825d03fd2f8e07b919497672f8c5d984b317d9287e1fe831f06e1286e4c989dd036223d250ac37b1ff527ee1d884f893db03bc09e48fd84ca08123b2c13302e50e6e30a859286a30fa420d409ba3ce026c77491ea8137026c50d85bf1401026e8f583510d02026a1a8d1eb06a2026e50e85b7013628521a8d1eb23d20d4450a85b914010d467dc849b05a623f44fd89ed0aa6406c6a881ed0652280403590670c82191c2fb86150c32102450f88210cee0b9c35985990fe20d443b2839aa0cf357c7838599062e419c1b451eb942e16b450051e9a3d228d450e51e98b56285c3478f0523cf28742e08a00a3cb154c8c4901aa3c715741b28598a1a70b3414090d32309478633586a51e69477e28d91dd87fe0ee28edc55b0b2947660298d38a30b0b348c251c9894247247d9408987de017c03b81950dd61b7c04451d79dfa080a2c6c03901ca031c0bd858d00d947561f7831506b536a6072818f02f508b61c783cb1b510786116822903c217628e9c0f713551bde01c86f6a3a30c441ba8459066535360a8814b1a99473e2aa85da9def3bdc32251cd8c1e19028e5c60f0bb5396e71082a31cb51ec63d882ca8883038c220847c8f630b743d848338a0620ca23dc43908f53d0606381b31e8201b2152c27f05be0a928e4c7cf0e76370a8e3c65d0595471687c85729f9f3f3c6df51c3a12608aa8e0c58f224923561f588d485e3065c17849cd828a47022e5c5e50b9526ee4e689ba810f030c0434ab38d4a2aca3ccc6a50f31233e07788cea0ef00cc83b4f398d4e3ce27bdc1491ef53c9e02d8f2685db064c1764d6980b635a28e0c1911b0146fe1c5803d00d935ae0a588d506fe3b0c3df8011000635aa442c073110940563329014a37b01447698118a37715741b446298d0e18a435f51b984e63a5a8dbd1350e7146d60288346a04719fc26e902281b7036c7a251b389b211b27a4c61b1e9146c612d907e9ed33da431f4c959672141c64a8b29097a2eaa8d7c07900fe0f8a8d6c07b00fe13e28bbc82f22ee33c28d5d15f22d50abe1578660a35304bc16351a78cae1964080517d8aae0cec2b751598aea15c42ab834697df13f45f74c5382a205146294883895e130c441458d9e3a1b52013c58d0cc1005e00b8027068d31862aa902d18c1444e0d682fca1f745540b64b11a1f614042828b10a1931a3c2cc4a7da19229f20cdc19b1e012c268be8b08935b15644d650ef8d22444a869c1d11df538ce140904e9bdf184c8cd8644847b088411e4deb8b562b5a62cd159094212dc5674ac598b231e48778c3e8f331aac3538ac489f713ec3cc4ab38d521aac5594d558676111c2384d3d8c1a176a3f5c68d0fd531868bd8c609a6b434c321485590aa38cc69a823b1bd534e603f8d549a5b34b471a8d3d046e37ea696cd2d046608ec69c4d2d9a5a08d46f751a5a2be42828d1c3f90a5d468604f80ab04e9467e2cb91571d79467612a822ca143112c85050d5a2ae43526afc0b91abd466e12a825b0bb5466612a8228a247028c8915197a1a619028cac1a30275464e029856ea32345b47fb4d31a1a634c26afc0a704e92ede0218bb69aab0c6401a4bdb97b62a7425b8aa897b712cc5ed4c61a00e15548b489ad803a00cc4d64c4998c2357c624814b1aa9463e0f98ba89b03038c0934c61a31a31840a88d80a31b05140a38c84a3170c941dc5175858e0b0c0d4813aa193432425e9174a31345e488fd16b223d21d643a8cdaa30f196c27c514b8146452a8c2c1331df640648c1c2630401318e63184f8a303099c318517f88060daa8becac905be2a2a183c2e3060d45ee2aa90070bbe074c8b45179850242828bbc37719ed45d652b8a5d0966299a871c68f22be1982525ca4b21c545ce8b28660a1870b8c5224df18b562da2395c72b02d908261048df0a167430c8594bdb897a2a5a5d2cba517b545c6163916f81f619828b6c0a501460bf28b5c6910fd545a62ef86130451459e50384b31405459614182850069457e143915e9f0f01347c35163942228c42588a26a2c306ac0b950d3814a029c31842098412434a8afc289006945761fc842ea24b0994100510fa21e24942608b22a21f12ec259892a9d1319ac74440b18cd602c2873c64d08b5438e54982eb14a5431687390c5224a2eba104c2150412328286bc691089e0a243304bbd977a443c87148bd8ff614b429381ab11793bee3488efa97d3197c1614a7d94fa29ca569cad315ba2bb42588af495a7435c25b84b315a52ef65b98bbd09622fa2887c4b709662d5a617cc2f221d434e70790d319811ba602f86e88d271a4c3304a4b85ce0b8c52540f581e603d4330515b834214ba8aac19f05f92b8e5718e0f042633028a9c60516ca16ac5b74ed583e63b52571c211123b086c650491b9236454c25c849f1239246e5718acd095a246a8a9c9190946) (ReplayFast.packedGroup 6 0xac03d8cdd02f20ea45e584f88753214c46990d910ed05e666e807f00f615dc2d685a709f233740bc80ad015602a432d844b0c5e14bc318869d11220e062a0863e844702a405690d10d3e1a0c0bc85308187084c10d82191bbd01be2bf8cf880d301a403791a1229a01f451a88d710ce21141108cb104da21e2037d1a1248601ba044cc8b011230841198c26811308d411b8c8c80df01a48a6807f00f201bc03e807b07021fe442d88d710f2046c43385c905be31a465a8c2b19c6330c62b82230442030c1f7819501d6022404e83a31e4205ea1c0c81f00d202ac1d485c90b6201a48a684910702232a2e4c07d00f632e49268c6c870315fc1c045b18aa61a042cc882120350ea605680ab0cfe0084054809f1cae431c41b85ad104d0c1e03c807d10a909ee16986a282f301fc03d865709f101a60bc806904f60c1c1809240860f2344180c2cf21a105e6034827b02f228d4468417984f648fc2bf85a5015602a401588c910c60bf443982e30402328a034c27b247e05e41c0857f00d20c1c46580ab01520c04248430780fe01f42ee406991a6214c33b80ab0056081c02f80ad015201fc03c806f00fa01ec2fb86310b8601741f7830110ee21941738cd5060e30ac6348cb50fea063c06082490ea21bac86e8068870302ac0158207015201f403d8c9d18ca0c0465182d710ba211c173886882f302ac015820700fe01f435781790702327465485c9195e0fbc18a857b049a182c46188cb0f6e087c79888cd0b620d720bcc179070315fc4474179911e02ac015820702f2046c6284179815600ac103807f19520c541f78079184601ec632807d193a017c05680a900de03ac0ca86bd1946092c16b838108ea11dc65681790a5213ac0bf87111e421dbc04e83a9018603142e18c9f199232aa0bcc541195603140bc438180fa327403d8c6519460b5c016801910be168c1c08377118e22b46568ca5099a0d2a317c07f00fa177a248c11b015600ac10380ad00fa170c31884910c5e17242bf885311a60bac43245c9993a1724657462f996a17246744491815600ac103807f19c63174654862f0546214a13dc49104f621ec03f807b09f2195c32d859924961a7c4274491892209ec91f80ad015200b400c852d0a6233743468c25113215041a58bfb1125226646388d91131309622184cb0931124643d827b015a02a40168019184a12442448f5f0a5a337446388d910b2226246cc84311b1226645188c7247e00b400c834d11320cc4449838119e1309605680a900fe00a403d81410a620aec8c390c8983b11a41a5487b84f648fc4278cd7015a02a403f807b19ba1cfc7918c1d1f4e01f403f8cbb00f23094340802d00321a741a5854110f632da60eccdd0e7e1a0403f8079005a006403d82d7183a31bc659869d06961504635887b87be2fec43d4f2399ba02b4054807f00f63e9c39f8681005a006434e834b0a822fec42f4cdd815a02a429687f70a61335e03f8ce300f230ac340802d003232cc76b869d069615045fd8cdf07be21ee1e5887a996701fc05680a900f63e9a462c6811e09213e46385b9112509ee65987390156027c66b90d1059e09ec66e88c510e6213c431827305be330a66ec5b30b72224266bc8d9118d32ce9038f2321a2235c03f807d1966335c35e85c919b93c8e79182cf248702ac05482f69e47231c791861511b316cc46c4f23815600ac791859699173094645823b1961481e343855b240d48fe91f924300f631b403e8cb9249e1a1c92286bd248d493e03d8c6d00fa32e44339249249b0b5c6705247a48e3382925c0ab01520aac1805249815602a417e524785ae219a922c07d197201fc6798cf90b2617242ad88d6a4871a0434f82cf015600ac0ff8ca7003208340f78c92a47f223c92085a5247e02ac0158201194e07cc167884ea4831694463523fa1a21a7c05680ab00563cf43428631040e33e42be8ca6911f230c2dc888ea47b40cc6f283e0a0eb0cf487c900c92f71a1c83a497792f614044bb523b806211446a6cd4d09f148e64e1850113b548de28089bca29b01f403f8fec860f0b8c8a68306a46b13dc7574f7f9efe4752919c3db1b8948c60cc8d80a45f032c8df522b885648aa625cb4d18962c92916d1b10c7d48ae0dd8548a3a3011c8e852298d1e0b2a913c6770d4a0bac2e352258ab6176a911c60f243d48862b78571051a014c0f586611eee114c01a521f8c7e47f4320521d91fa2064320521b8ab6486630f85daa42f03c44d55215835a14a2909c2df24231aac74b520f890a3af2906c2f502750c9619284f3077d482e222846d2413105427c42b59dfa0ad2903c61f0b253f5600e8fd4856b098c15a81fea40b01240485203867a11aa8d5d1ab006946c620391b0a4031a1c30f8594a3ff11144fd51fd9ffa3b9a789c0e303223c4a7f4cd3b09963b8e028846a9b87370c21c8ee29d070bac13f82da908310f44204d3d8ab634f273bc42507b938c63068d9497d339542bf8e169607195c5f44a9196062a441758a508c57101c3154e2984c208aa6d1c67b03e60a921b7c3f706dd1b4674182df0da135866a990968c5f18bc714857b1c6118be2bf857d1ced18b63168fe90c5d2fde1ba8459132d2fce5f985ab0b6e16f45f54bf397ee2fcc2d38bec97ef16942d98bf68e3716e45f94025818235846d1818f0049)) (q (ReplayFast.packedGroup 6 0x2cc29dc99d0a0626521b0c675221502ce4cf86a50a75011624d8831162202cc1b080448a77199480a87a908fb17c450043618ce61ac41b087ee808b2c9c0228b1506622d6222fc68522610d864cf8999132e10e439d845b03b70cc44ca40b396d216945b040218936005c34184d5099a0084323883101662d5c5d2893504d60c3456f40b3933a18fc30685f7225e238c05986b10ce619dc7828a6081671fcc3d3853b03622602010c6950042005c2668019086a147432386830d3e122423f84d50c7e1834308826b1eca005441880bb23f202cc0ed430d83621d3c29d41db8d060a2c8558f5281672c442fb825122da02cc0ed830d15be2b344fc8acb149a2a3433385f5244d0c364d38b110d4a436452e8a5713d62954333912083b724d448c90d9120502ce8e38661050e45a200cc63f0c223d9432380151062006405981a705fe02ec06a81db04a214bc29683e106c1076e05981a7003218fc30888310fee1bd429840b38c7e191c00c83290936005c30685f7106202cc0ed87f709ae1bd4186892f124a24d449389290cf21bfa186c49b10620c345978b4b16d22cfc21d81650cf21dfc3c4847d023e28d4534430d84d6126c3a387870d621fbc3fa873b0ea205945988ad108720c343c0814508bd1d1e5938b1f0cf21ac43fa8751159a3d5c54b41db816618fc32383290936005c30685f704d620c40ed8527099a1d1c3fd87a50d621fcc3ef87a7164644bc29d81b115991fee3c387a596ae2cbc5a58ba502ca1cec3d2853b0fd306c456f47878ce62c9c5a281650f0e2b5c4118aa08fbf1fcc3d387ef0e7605945a0912f0a7606c45684747925e249449a89290ce61bfe358903d02c9076e31f86111eca191c41881db0e8e3c5c17f4361868a1a0c2aa92210d3d02ce31f883100c2136c3a384dd0c223d940ed8646808b2d3c59b8b69164e140421c8edb08b5005e00a863f0c223d94323860d0922011426986ff003241fc41887e9070a0df464180b3035a069c6728c7106c2005c26b84db08d2149c62384eb028a3dac1ab88ec802f18fc3068491008a0df41c284d3002e1a6c66c40178c7e18342488045106202cc0d687e9070a0df467286471eca1bfc00b8cab0afe0a8c7828a8714a2170e1718a4886c311d42668017195615fc12782a3216e1c1438386c70ec61f540fc8cbd002617541b083ef19f502ce31f860d092201141be83850c8e134c37f80190c223d9400a88310b860bfc05d801701aa32ac2bf87df08ea1a0c3fb869f016614b402984eb1e36423c1a283b119f51f7e7b2863f0c22183424884d30dfe006400a80bb10621f7a3f4c7e90c7e18342488045070a0df462f47e98c7e183424884d30dfe00643088f65002a20c40d5848901761f7e8a586f50a5d1bfe31f860d09222fec0224491a092411c24a869c85ff135c266852e816702cc14a8f1a81670d141a5831907c1006600c802d229a12441a5406189ba13542934045802a18fc3088f650c8e1edc83f860d1062134c0308cf518fe0e24675804501661fdc71385308167033c29685270ff606ac0d38475099a338462d8c6d002e03ac65380b305460fa485b8cf30dfe175478e8fff1971011641886470c7e3d94308860d002a41fc63f84eb0dea0bfc6539095002e324c22b84cd08d214bc621818d0356069c0228c5b18da03ac0a2910502f51bd631f8647002a135c2868eb701aa1bd43a3c3b12152081a37ac3e1068a40d478d42ff9062191c31f8f650c22005417f84f7034e3adc29780d50d0613341f0869f068a155491042ff8b8631b40ed83b12152175465c81cf040e1334234852f188606b407287e919c1081e816834483b73c5c7d340b38a5a149c3fd81ab034e11d46708c5b0fbe31b2030c0150c7e18447b286470f6e41fc1cb8ddb107620c42e180610166115c266846908c614bc2938d75035606b40d381510072368473784f91b62038c2ea8e3f020e400437a40b38c7e3d94323860d002e38ac059874700a60d2c019831d063245a2059c8310c8e3c6c31f8e2722f631841d88f1880c318fc7b28647072e20ec30684d7042638ac00bd0951e36005c103801d00660d2a00bc6850d3e08040ed801d1fdd005600a8831112a005c323826b0166436c03040b3802e191c4188895016609ac34d886b21b23c1442540b384d61a74342806190964364435401785fe1fdc05980af106214c42a285410d4600544408017206e0b4c43e80611006353c2518c48802f0bfc2a0869d0d46195c2128017106f0a5c2364831a1e60a9c30792230c7e150417f44f18bce13c2305c5530c2a1a1c30585929053110c82248238ea23d5a40fc2cd201d056e13f82df02b5129e25384a1096622aa253c89b094e22721cdc65b0cae0e6a40ec439094211723fcc2710da11ede41385c100411ece41585050a0220a442188308f3b0cf48d74021804220f2388c4cf022a4042317c3a30bce1e742774021804200b4014801900564304340869d015a00b47ec80208c1702b4016851106d1172633287b28b6301fc03e90bc8753196432e8592844717bc838417984421b42034c38510750086034883d146a088c01080a9015a027c0558e57042605e487982d3092200a400c81190751124605680a90e7e135c2668528875302ac05482f70236208c40f881d0ffa0b7c6c881471acd05e610d802100fe) (ReplayFast.packedGroup 6 0x922448c02f03fd21ee124823f005e08ac685824b1a221ae6448887a804f161c01342499a12093c68882491a1600bc76e45d38d72174c33047f38d1e07ec2ca400987da0fcc1f88d191a2a345c03f87c48007066402d88d30296000c53086d30dae1d6c37e812b024a11d4004801114b634741b88d1507d61ef443585770fe529864698a5d872e01b2001c19900b6234c0008007000600ec0928d070e0e3cac84a87630aee1ef468a858f1a3a296e1f682531e65293e12d8f449497200c6864a49818e055c0364a4782c23a3a4fdcd6906b524a636387d491b31df420c48d78426306a469c0cb183523461b98ff8831b306c0c68864915f22bc68b48cd8192306a126c8231a21063660d818d1a0202d4687889b056220820c6cc1b049a306c05a82190436341c6878d0d10420ac4680818d1dca3412463c32108e109360a581a11a09063660d80c7031a02d405780a9049a347446582191a0e343c0e88821212a231c15982a9053e15dc2c38d150cc20e140d38d0320ae3d0c78a87071d86344c3b186d910a601b422980070f7a0d7468c83ef20b9232e60d88c984363432126cc1b018e09340d38d02918f02d42c79090849b093460d88c91a2a0fcc46588c69193306c46488cb83a2226a464c0eb049a306c46383ed07e2346468b889b063e063405b80b5015e1edc60d8821053e3c5468980531d3a34e48af858922d60da2463c0eb00e6063405a86ec849b306c12682471a16343483c889a91870a7c0ff48ad9a32037410a8d0c915706a40a0489b8432341a44cc24504a6343468e80dd07f63e4244ac14308ee049468d819102d63412300c063057219847bb80fb1d0a1152007c3e906260e9a005c19900b60a8c0058f331e7e1c7c00781f88017002400590ec839f08fc12b82591a1234440e782a303f21c0c85b44b19a3a0fcc1f88d151a2e121468d9225090a3b3c80885070a363ee45de8601192a2db45f284b11771224610c8c1a911f03e48b7488181ba34641f483eb07da345c68a8d1d063e125c7ed487d835a1af42ea84f90a6121ee6878f251a0d21de0c982450ecd21ce0c18d0290d701d41258f3282bf057c687486982c6343a432c2131a11218e158885d841e342242dcd371d31215668782b11a11214e7bb9050909f343c1588d00909706ac09d40d181a218ec20e48478baa09e241dc2b11a1d0c961ff8324906f04c416248238556343a401c20f18351fee1ea8e7e8fe73dbc68547e9842a341a3efc0bb1e920fe432247c38f8633c41bf8e748f870dcc1bc8cfe8c271a9c30947bba18a443c87484c3097a24ea3d2c3031b8d1e1e5488ac105be2a1a3c0ca8315f60b7c55f474f8e9e293c1758a8e8e9f0b9c1718a468b872a4417385c28917122c24086608e8f373c63c814f1afd1bfe5258b088deb053c0aa81571a9108ce37a82370466349237acd1f046a361a309c6a90d562aba095c14b02550dc620291c10b1e00cc1b8453d8a7a2fb2308c3eb0a6e0dec20e434d80a60d32281c0bf0f750d461e1835089bb3dd403644919ea2106a1b0c60d23b50bfe3af8d6900220d6a13dc27b04260834647427b9bc208646504211841a084c64d41e583ca36cc1098c7283cb08641068c74803332cc05d4015802e006434e85410d3e0bfc00a8e130c82184c30691f9243a11fc16884e08187095c13a4015802e006434e854107f2005441880c30c7a03748ae8e270a5a3e541d885dc8187006434f80b3852a011605980c3008a02cc0618c8c804b0804165401985fe005c00a88310caa1a043418f3d0032008424884250a8a150471786a30356143401285df23de0a5c0b781e4804b005c41880190caa00842158275004907961088c4922ee238a012c0170caa008441880190d023cf400a8e2f035615042a2868305fe0d8413d802503ca3c6c26e88eb11c6168c47644dd98920846108849f893e26dc25c8998893f12b425189968423238c472849f11cd009679e8017002a20c400c8655004238bc1b08545084a150435181ab0d02124417f8025052a3c6c1a282111b12358c0a28db88423140c0a681531a95009679e8017002a20c400c8655004238bc0d383610a8a109410886410baa1a143408e81035a06ac2a086a30a66124417f82951e360d140124211a05e0074114402589ba140c012821104363222281cdb51b6e2fdc6ab40259bf237d469383cb004913766c48dfb1b72380c6f38da5019a0c0c7aa427b802e20c400c854104f510d617390c286c3005c41880190a820a5c35142ff802e20c41b083f90d3a3b5c26682ff0a4e448c0d391fe86c3005c418801909ae195c41b86a28167085c10c820d193d01161088c888043466c309864080331a0c32b83f91d7214bc89181a713f5005e00a88310c8e18fc7b28611002e1a743418f3d20fe152478b852e802f005c31f860d0bee126c00c840b00421fdc26b84dd008a1a941b086b10fde10d451a86b10fde1a94059892f124a24b44818667087215343e1827f121910d658f8b35086a405450244358a0a13f45868435166102ce35887ef01662c9c2d28b2481671a9421c8781023e297c059901513d502ce28284fd14aa10d452d40459062269a010c0190816126c00b863f0c1a17dc41880210a4e10d402284db106202cc5ab8935163a2d8428185f10cca2a9c35587e91b5502ce1b086b10fde))) (q (q (ReplayFast.packedGroup 6 0x48c6828d110a861ba460d86c71a3a345c2c1831500ce257c68c820f0f7a34343b0907f1d863b2444a8d0e80cf150c0528c008027047468480671a22004c02dc2591495004e009829f00ce293c6884013800a34543108d0108ea016c12480e10025019e0028d150c42340423a811d1a12016c12480e10546004e12680131a3a05fc3758f2703f20d6408e8d090c42340402d80e103e21b0c0338c1a83f31884680824901c23c9c02d8f330e3e3cc408e8d09000a211c68a4013849a047468481771a06001468a86211a02016c12480230b0609747998f310e3e200c0fc8d0d00263e84176425d800a345408e8d090b0617dc0bb8d030062008c014818d00ea01dc41a8d0b1a2e0ffc27b83bf0176452c2eb8cc6849b093468681cf823a073a126c11d1a12001468a86211a02016c124825b04aa3474685858300ea3c443ea411d800a34543108d0100b609240c6811d01720974131825704ca342c6888d0d1a3a01d40cc88cd0de61dbc17882ef1a0a093423a84770a52150c68d424d983609342bb86211a02016c08e82571a1a2334124825d1a1601d41318d1103323ccc79880051a2a0e141af42ef823a097468582651a3a01d412482571a1a23343108d0100b6098c68881990de61dbc17887670e261bc43a28f331e5602e4070818d06060bbc3df8c1a849b047412e8d0b04ca347403a824904ae343446686211a02016c1318d1103321bcc3b782f10ece1c4c378874501720384017818d049a34141818a8705df066423a85290a6214cc35781b7023e0bba178c1771a06001468a84eb09ee1f8468b424d823a097468580750492095c68688cd0c42340402d82631a220664379876f04ca347405c81771a06001468a824d08ea11dc68d85430d8e3abc68b84eb0fc1093608e82571a1a23343108d0104c634440cc825d1a1601d412480e1005e2a1a08ec11d0822001468a86211a0203840178c1b06fe29842bb835f0ec23b0c0ff829f215a093208ec41102ee340c0028d150c423404124802f08ea11dc68d82f1023a306c0a58d050a861b1c68b83fb0d910bc660d86211a0211d420881f50492038401784b10dda0664688802f05e11ba620386bd17151b1e1ff92348963001468a837f02ee340c018818d00ee000468b806d07fe13dc1dc86db0a520f043be8533083110460fa81771a06001468a86211a0209240708023005200bc0c68d1912be0fe468281911836052c208847508ee346c2a0852909ee345c03b86ec882305dc68180051a2a1884680824901c21d7c374807706f2345c68984f71d350fee2bb820082ff00bc03a8077115e342a0bbc41102fe34740bb8d090c4234040ca8073000a345412480e1004600a40c6825b07f61b1c05d80d901ba306c6828d1902960fac793829f09611b1e0bf84071a3910466868177039f200c684417f82ee34243108d010e0605fc68688cd0d8e306c15187c51a2105fe38180b9000a34540bb8d090b061884680819501c2063412a82591a1634440e782d7054611d423b87db0d8e346c38e88d31e3a3464208817e8e0707d43108d0102ee342436382a31a221c0c52746c7800a34541f986211a020654124807300b61bcc3b186f10d8e05dc684858301c23c9c423c1f900260d740358c1a8e07001468a83f302ee34242c186211a020654039805b0492008c014818d053e07d437886f30d8e1d8c40181f91a1a004c4b882ed86ba0df468c41f5804600a40c680bd11a602ec1fc8d1882ef00bc0bb82ed119a07d468642ed82ee1c0c017884704ba098c12b8d0b1a22343454182ec908f05dc530482387f215042944703800a34540118029031a0fcc1f58d1d1a3209944b888ca82ef00bc0bb826305e3208c0ff42ed800a34543108d0100e6065407082491e7e11dc68d8f270286016c16b82ed1f5234120bbcd1102ee001468a8621004600a40c6870304ca0bc41f383eb10f602ea178c621000a05dc381826507f6161c2bb8d01032a01cc68a805b049200c400d8023005200bc0c686f10de602743a287631d86230c85b8475080e02ec43d837d06ba0c5468b82f10d5e14c422990e303fd0bc617888471a151c0e8d383a90b26196c08040058c42340400287031a120a8c6888c1b053e06343e282f6949f063417b47c584b234a2381cc1b000a0a7c0178f4b119112c61518fcd1a2104a63108d01004600a40c68ffd01ba34447c882a31a1100162018c1b1192001468c803106d60da40118029031a1c0c06e8a4f1f2a12c2002c03106d615dc1b486210492234c2428d1b1836086c094906f072a34343828ec30f8a1b1c36c8d0900da00140fc47c5805e06343818257151d04a63108d0101c211d4242906f02511c0e3108d0101c200c43e2825704b209546848d111a160da41b584750aee42b438187d48f8b1884680824901c2008c014818d01761f1405e80d91a32306c682814b032204947938ec300021b6452e4a8f801234742c78200918700bc4614a879e7e2a0e14f82028c43188452d8d0d04ae224252dc21b18351886310889191ae34221fdc0230052063405e88d301760fec68c4621907622422c8c5890b221982124c23f005e092431081fe90f7346406e88ca8c43296c68e887b049206341448a830b0e187c310802722d6114c2984a83849208fc530c02f0401296e124823f005e07fc1298d111046) (ReplayFast.packedGroup 6 0x483416348558cca199c592404987624824229811900a2012484e44af895e12ac49c44af90aa12bc25d8b1e90ab24942508926909f48b43234847985e2ccc591893b095a2e5a41dc5471ec11d160288c1c84671d141198d22906b154c8224819893203bc8a84803858a0b1c13181f08fd336f46c7814b19410b5e70582d71c2d1f8614091888fb73bf489247d587d6106a373c04306661b9c04247c59c2218fa3dec3eb1ad51dbe0c881b48ebf054c7f2475d82a63f422c6c1510b191d1e2448c528e8b02041198d850476366a38fcd3706d11c7600e802f02311c16131900281db02940764703805e00cc87e8fbf06951bde0288fee8de3034c04746ed809a3fba375d0e70d31025e3ae86d506b6025c03646e983524192371c2df05d62b7a365c3f507710f261e183c91ee51b2607286f68d8f067c82981c28d87027c05481c28d7315c45f946af8b9a1b2c16d466b850238cc8a1419b81e2066a327c049011918862db8b608c133f8c34f45d788a6114474a45d1943607046e745838c1e1a2435f4243806608a41178261048515de1d8821e899f010c06086e302f51306017801b03dd08461088caf043237a21fdc60f0d7d0cfe32d81ed068615ca178c33f08e10bbe14082cd02220a72159c3fb05de19bc336864f0cd2144435f88a51782229c16e8aad15de16dc5df91b7056609cc182874b0e7a0b6c10e91cf05e22f0a25ac55d06ca164a258c04f02e1116e14082cd1df50bbe17783fa88230aa40fd916b10a50fee33588b50cda2f7c3388a790cde2f1c45985b717ba0d7e14091e486b30f941f08319077d0bc61108a2885df19bc33685bd056618545ea851117810ace4e48bd682d305a415984bb09822e5a176c07f07fe41f2159c169179a05a425a8b9e84bb09744a4893d093a2502151c1a72259097612e893f127509762598c1e84af195c32f82c4849b1f0c1c58cf6849313fc2f383a31df22102031c515245602ea01dc063007507e64388746831b133c80841078df2041a0bfc2211d05057e17390dc825b1284096413989ce11b2096c4390662141422d41298762177a091cbd921c22eba08ec3dd1e760f8a050c2672101019e0788f00802703340bf400b809a34e2004c3d91b89000e44880091a0a000c033809f1836063435c8d11048a22646868d19023a0282004c06701b2232a001c0031122019c60d80091a0e22b40058d1518360fb468e858f0259002e1f583f31a32004c68e400983a2019c0528c1b0402232403380a5031a03740048d191a3a0fac2c78d148007235c68486b9183621940058d0d0006028660d8f071135002e0018c1b042a083c0058d0703a23422005c067014a306c10781ff1a11000e68888d700063422002c5430d8d000e00180731a0600140c6818280070a7c0018d010332019c05e8c1b00b23ccc79580a100162322050c0031a02019c60d8005031a41b46828f4310e500ee0e888528017019c60d80d90251000e001803b1a11000e41d800b0006019c60d803b1a12048c34680a08077000c01d84971a2900ee01d875b00ce002c06e8d19000611d460d837f07d615fc1af40a180761d6c033800b01ba34640018475014a306c09185770eda124c68a888120d100ee033800b0006306c46b8d0902461a3401d8d1b09063bf47a588d710a900ee00180671836002c46b8d0902461a3436980d91a0a037468c80bd0142027c002839502ae00ec8df8d071a263c1c0e882b910a5002e60d8d0d10ba00140c6800b107604e2005c0030266343403380a50016306a001c005031a04ec4348005031a050409d80671836000c68c906d01ba05d44318d0c800700140c681410276019c60d815f1a1a03646828175000621920afc409000a063409d806704d6057c06f41f582c204ea0e7c28d10a5019e52d80671a1904a608e8d0480cf019c2bb81ce80cb096c03240679836019c031886480cf1edc60d8005031a084c10c8d091a0e343c7c88f0703a20acc1f382a900ce214c68984031a2a35b40a18129044e34120f8cefd0401073e60d82130432342484a8d0682ff091c799417787d60dcc7e2412d831a100c464825702464292094c14b109d048e40c80d91a0a037468c811d9a1e000e14f82b1055634040018d10807700ec5248d05042a036468640ff8aaa15ca033c7b7119a34344698d19031a019c4b880631121019e60d88cd1a1a095c432405b870a4132009cc1b00b6004c67e8d0c80b71edc0c688cb0047096c4b8401380c62172005c8210fd100160c68029004600c40028d1502ee340c07e80ff00160f9c1f983ef07d6347468b8d1909ee0efc1dc85d10cc21adc128841f04ca096c5258d088017002c0fa801302ee340c0028d150c42340401181cf1a1a3e8468c805b1a0a35ac60d405b8016008c0e78d0d0052357c83f400b8026047468480051a2a188468082490246019c68e85830016016c68841238172004c08e8d09000a34543108d0101c2024c46988cd1a323434094825b04aa04b468e8d0b0e0a160c49440678026047468486211a020924070826704c23444685819905463e6a009c11d1a12001468a86211a02063423a84771a36004c46988cd03ea346468680b90a8204a412d82550a52347468585830faa18241784013800a34543108d0108ee346c23a811d1a1205dc68180e1004600a400981910332)) (q (ReplayFast.packedGroup 6 0x2d62193c8251ffa1e8215aca9f154a2a6c54b83310be217845f7416582ca2c4c2d98b1882cb267c0b285b3168d05964cf82b50f960c9c42a85bb02ca2cac0b283a309fe1b3452e87e30f2e1e9c73e8b1f0a2220645914165874613fc198843b21e6126c0b28f890efd16ee27f899f056a1f2c19383d310aa2ca45b58dd308762b643668ee109363a9c1398e97059e0b7c53143d3953e16cc551432796360c9c5958b250b5e2cb2193c2b50f9621543668327133e0f4c5a38b6b16de167e2a783a308760cc42828ee109e22ffc34b8fca87a7267c1e985af16910f4e15a899f0f960cc428288550d9a29743e487af0ee216ec1d185cb0c6a0f4a193ca9f154616bc55242b5856a2d5c4318c1d0b3e2f6442a832717ee2f945f64bf7864e2f6442a8be5168d0c9e5ec8bf710aa0c9c56a4bdb805e44aa193c505064d2f662e98bf28bc32a5c5ed84a10a222a622e9d2071d3e218a193cb5916ba1b3452e873321a2368c1678a5e856b174c74f85e107fe0ee41938bd90cfe198430f8d33056a3b9a2cfcb2b164a167c5934bd998362f642d28b6497ef2a7c551859f15412c6e58d8b190b5e2c4a2f0c5d31d3e481c5f945d38ba617845fc8bf7183b2c542d28b1297ef17845fb85e110aa30745f28c1f8b4a2c9a5f2c4ff17ca0cc460f4bdf97be2fba60fc6cd21e6126c8128164983b178460dcbd916b92fe62e98bf30bc3156c30f85e08ba7174c5fc867f1dce424c5fdc62504512fe64318bf297ef2d0c5a38bed8b3e2d122e9c25f045207840ef85d297cb17b42f88b5c97bf126c8794bdd965a45245af4603904a180a556c56123b92a3e5568a8e97b3169c2d98b588d9b1aac4b9453f8d9a14fa3d1c03d018e1e8a5ebc6a91d212f5619b846a978f03747c84bc381de04ea447c88f02752f061888332977f10e444a4ba59dae135c87b4b9b87d60d6a5cbc4eb02f5024e049806c970f396c6cf4215842a32b22ccc59917da16e45b345998b5a16945af43a98cba196432f859922220ea2105c25f04152de60e8820296d303d423388c883a315640e8857096c718d431d8e508b7716ec5f88ced17f12d8603d8c548b371c6c2db859b0b822d7238dcb610e362dba5b0c5b30b3527ee80d834a85ff0ae409984530c01003617f800d13f52d5e27983ff23152d56332866717692d2e742847084bb43bc8d5416982d20972599c68f16212cbe8c191250f412c760c3810096230a047b844538cc2114c228803496132a2458382df158d2abe35f85308e531ca405c8aae90670b4c7534819a1e6126c419452ba1361a0c7dc908b2022110c38882cf0a56206257dc1a10a912bbe2338eb295bf13fc2a885f90c5d0b46168868509b61a82568cb9d17ce2f4c24e8bba9597139c82c4ac1913e3aec1614abf88a60402428c07d10a125fe58a8b79065e2e1a380c0a3016e10ca175c70105d625fa503c4b70966281a31bc505132d0abe73d86371c9d06268af82ae815f300c0c480af11a24592120c07504823cca557c0dd08652ab623a90b316aa12a44994aa791123e5c8ea4a91884a191c1f080d503952a3e8598941167a12fc5e64a87830a10542364a838cb219742ca41cb87c2072c1ee4a7994f22e342fa8a3694f317cc2f88a1c94c344dc51b85e917e129762f687dc94b7480c32d900c949f129421e8ef48e1f0b7c3878da294970c5c2354a47886a2a9a514c1a7030d275e2d589a0829b053461b49c985fa09646bb499384e6279a4c6c65d0cb604d408049878b6e170456a4983a2fe3faa4b7d01b0aa60cec07a88c8928b251438b49479d3e462c24c47c384ae098c3e1470185d61c024a2cf2b11690bae4a2899305d625824a2c2e305be25ba455c65d100521064c18501130d1e7e4a285e5128d1e062128646849f1644163424b849e092c705474f8f3e275a1e6c981036226720d2c1a518050f163a787808417196432f91c280bb179c02e83cd078a082c61944fb81f222aa0c4c0fd0311103e20783a309f51e2e21e878b1081044e2078248821b043408980349187063c461458d831e1632095c19102551846067861091a30eb491d423d8bd208f2420c4ff10812006400873891130fbc444400f8786003a374c3eb11a10ace29982b285770aec37444b58d1a12d24afc0dd0b0924fe0ce8a4683eb06740fa493b8ab6480249cc0bf232924a634691e2924f110c7f448ef805a41da46bc281223d234e0718f7a919b0a248b848bd880e22f2400c801226905260a4918c895f12bc5cd4287850e420a463c317118d213675e835307c110162ec85df080a2132465c0d31b890a8e27b82a29193013c77848c3818206d245ac19523e9204611a91f6846309842ea82308f87195c408424d849a1f0c1c1837b06ea33ba126c24d116a0e3c1c38cf4916b39c41ca8cea849b09347394815902a398a459c263040922be38287388f3f23bc0d8898c86131aac18443c98cc612cc1e444ef8b422d8a1e4c43b0fc62fbc3cf83c909dd22b634184cd0d39229e16f882c914b19b479a46fb8d0231f4863901b04ca208204ec6fb0139226e0fd81e291330d5c6e1482d84fe20b244ac6671f69224633a82e31eae354c77548819ff63fd4236487b9ac21ad2126c24d1cf121ce222903f1fa521c62d389a0802f005c7b44869868a0d2c02683e090cb1a3424c48638c3e365242ec68b0586) (ReplayFast.packedGroup 6 0x4044087840d0fe600d2596c443153d2c3e5238b0f0c32126c3db85130f5e1edc4278548961f291c28987b7165a07f45874b2d948e0a04289868f0f6e165c24b82cb15aa2c3e3d7863e95ab096432048658b1e161c43281370572428478c4a9f9dc611b22d7c6950b8216ba310c5c10c412a363db8425109e40223d8c4970f6129a6464847094bf06b405d40a183760282523c6950b352916087803485130a248d449f383f64322466c8cd22e924ee49d899d913e486a4cdd23713a520ce2268aa08bc317844cb46e3961e266a0a2c1451e25174e22291ea8b5f16dc625452b876e1762277c1d9233d136e277899682cb05948338b5c886b10d452684350dc62a3221aca4705be10d453442f7a12608ba096c6eb146a1bac33f8a9f025a0bdc2908a5f09b6146c439899d027e2a3454e8a4513e6243454c81e704da06c408f8d791e52361a17bca9f14be16bc29582f70ba514ae375812d0a46133429544db89b620ca54fc6eb025a19fc76b4a5f8b5e1bac56a8a9f14122cb451a8a5e965b09b416f83050da21d3410e82210e6e2d6c6d18d3d16b118de16f863685ef0bdc39c499d933a26022e7c2210b9d2ca6201871e964716ac5ac4b218b6e267a278c4f105b108ce119814f011118ae31586be962b110c55045af8b5e43cc2cd4b0f89fe26522d7c5af21a2166a4b9c115103d16be2d782cf0b3516be09685af099a136c26b8b0f162a25cc4cec963133a238c41689988b5f267c2d789a4912f225c6a642f7835a426417b45af8b5e268a58fc0a51d452c6e05380b703792c661798628962b16cc56d4b0f953e2b545a68a5f166a24b4416c2df03623bb44164825911e0b2a17fc82505fd2c2e4128b6895af20945a54851904a2142556c82516c1114e412845284bb209412e48c9904a2322086c825021925be412896e831320940c44405904a1012427c825109d0d7e412835e8baf20942eb42ed904a0bb2381c8250e0510464128410881b20942064aa1904a451254dc82522e519ae412866a80c720940314a97904a3cb2005c8250015214e4128852839f20940e74a95904a4762011c8250045028641280a08fbf20943ef4a83904a438a532c8251f310066412801894bb20948fe4a55904a487a06dc82501b525fe4128f4892e320948d84931904a34e246bc82511ad23be41291a48fc320943f048af904a459220fc825083d224e412915e911720947df4887904a427a43fc8251f29217e41288ee9033209483f47d1904a41823e5c825171d1f064128e0c8f5f209471747a7904a3ad23cbc8251ff91dce41289708ee3209475b4697904a3a5205dc825017500d641280348ca720947424331904a2f2a096c997025a146c4cf8653025a1bac28f833111a20da42e986150e7217ac2cb82ab21a10cc609686530dd6267c3b8850b0bc21dcc34b83310b4a2cda34bcfb90c2a1ce4270852122660bdc45780a504b2165c7f0864286631a5c24e84390d9a3b8419885a512fd1dce412888b236e16945a747718ca620c437547418bea2822375c99f0d8b16dc4d245778c1e0ec42bb81f703c21954357c25f07f511f62f9847c8d2f17c42f28b168ca7268c2d9899e8c6f088435745c98b9218dc5854651836224b22f0c50113391726282899487a70a0438f412d87a604b4592882510fe46dc60f412d825a0f4c42a85c9146a17ac4cd899f0bc2169456b45e18bc226822f5c825236e490c39c45e188761534366896304fe19ec3298da28b93209442f85c9153d174e2d289a08b9346dc2d28aa08b774684320454f83a6472a29cc5510d8904b64cb83d3025a14e42a789a48a7326ec42a899f0a7217cc4a945a1845638a412f86be8a9f12cc4ce4539934a260436687e30f4e16842a784090a7226722a7c6cd0d5a1d444d086151dee1ce2096c3d3025a21542788843133e15e42cf849b0a9e2d242d088011689167e21285490756034c7d681cb003e1c8a2bcc5f30bca2832278c42509e1153e27e843b0d9a3b841948e77073a2f5a278c60f0c7d13be27e899a87a70f4c59585b316490f4e2cd885507a6434436682cf05a613bc5a38b5d15b6283c532893109fa17cc0ad85a5222a2dac5b28b5310c6481c3fb8ebc89df16cc3668b4315aa282452f84fd05be088a16dc04d1f5905962f585f3141d04b6096816510aa0b6c5878b0b162610ec27e84ef162e179451a8a950cfe29542788b151f7218544578a830b2e100c242871e89e309fc79c44ef8cfe0f2630782d987f60b6412f81e116ae47b216dc997104a04b40b2899f05b6221c2d291b716890b6e19885f117bd0b6610f8aad239504b60968994856b4734193863e825b215436682b516862c845a491470be214143e387d10f0604b45988511168212cc37542b5856a059442a84ff0b7617c416d82d916520e8c2a78c4f0442280a16cc85505b20cc42f886cd0792167c4498800879313fc3668b6d07922fbc5a8851116710b6642a843b0d9a13bc5b68b670a9e0e8c2f884ff189e172427882d90af21f02277c5f10d9a167c27742db8b7617c427f82b502ca215436685d3165a1ab43a085a1164e38c439c8d3d073a0b7410e8bd70ca20b6a2e9c5bb0662059430785f109fe2154366863f0812172c1ce87728b972094307863f239a0a9c2ec8ffd0caa0fea2ddc855164a10ec2dd8e9316b516ee5af85ab0ba6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc5e744bb84f206a43db85d109760a040f581ed0ca608942c944bb8ba209e4058868b03521edc400917d0f6e12ec0f58b4c8c0b15b431045d18352406c2e84601867215ba1e9c2f5106d09e630d859304f202c40d488ef20361a2c28a83d3218e181c14082250f6e175c0f681eb0aa615bc30082950d7a0b1213cc61b0b2623bc058827910c63af4903441181ea046213cc1a9050202c411285530c3623bc26187b70d161a542b784df1252406c01d827901f6104415589848823104413b8b330c0a07043d249858c0a38ea4bcc1fb058524a62a990c7062e42223d2ce3d0f4a38d230dc0b10c360c9c35e81a90f6e02c4345880103d62d3414082950585186e05883270d7a06a43db80b1100217442ba88ef0d2a13942b88559169a1a2c193861b050244a433582cb035604ec8538ed30852134c4eb43278f6e18fc193864090b317046f5462b8d1618ac42c86be91df2a7c5ae485984ca0b2a405c5bd0b562bfa335c2f30c3a1e8215cc33b057110462e0841089b717bc2f68a1685ff2b842fa89fc816302c42c980b105fe136c33581a90aa61a3c3d5c7b722fa15bc84481fb057119ae0d487b70886132c493859308d6154c19d8a8289b7136c05885928c0b16f42e08b6b1546088450744db8b7a06a4058835f0aa615bc194868f0ae207ac14087b703da114c2e084db16562dc48e48b3a8b53155c5a045938b821a5430285ab16c9130e2de8b9c89770b341448696882316f456d42b98aa60d0c29d40b185fe06a4208863f0bee3d9432387b7057245f425d889304ea3b942a4849b0996452c22280b1044a2c9225dc01b068612ec5ac441185fe06a415c841116b912ee8be87b70ade196c32a8a688823108c215917d0f6e1a3c6a8901b0aa6014c5b480bb0a26216215cc1a905fe0ae42088b5c889b0a548ac44118f6e354480d8053082200c418d866a8823354480d80530aa61a3c3db908916be224c0fd8f5d0f022a44229860d0c2e3cdc7e742b983520bfc3db8411026604d426184bb03520bfc2088133026a0ae4261844d0c7e191c5af85551a61130e7b38a8c889b06a417f87b7084a113425dc01f0aae1f848ac444d83520bfc20882b9084a2c942c990fd169a0ca40998b4b16be15542b68507089a12ec2d4826b008912ee26184bb166916a67d991e110161f5c512843b0ea225e47ab89848b271edc0d481350ade15d42ab8696889b17243d585a917410ae634885530b2624a422682b90cc110460d482ff0f6e10444778f1b16fe2d1a477c8ef16c3143c7b448ef8d2210942a08b6088231a443db8d512036154c5b485931252104414091132031164e80d8b8f0c8e3cdc2e98d5100a61a442a985930f6e2d7c4778dbf15212e3e2a98b690d22164c3db842b0a2602ea5bfc55521ad12ce25984a116fd1746166857105de17425b7ca650add17463db85d1025e29925b4c68f0c3207f42ca480b9f6647843e7880b14492d868098983093215bc18b8b5f8ade3fcc2b842ff85fe2d762e089d68ba319742e84b598f6e15d42b8834314c92d4e3db8a6510a615ba5a7cd5f0a5d2d368928e5c969716ac2e0892e96930cf481c92028ba319542e84b478d2e155c3f04b458b82265a5a1c7b7111715d419c888a968315644344b358b562c9a2e8c2c70ba20b12598c7b722fa0cf487a856f0ab204324c1c55713052cb6214842101752c962e08df08ba307448c142ff83521edc3478d512036154c0298a9f165a2a7c34a81a91aa2406c59282ff2166139c029868f068e404c18b90c70c0e08942fb82a90162174217fc0530aa61a3c3db82ff165b45f442cc85921110bfe02985530d1e1edc87e83472026137c18b90c7044a3ab417f82a902e12c9654f81a91aa2406c02985530d1e1edc19c9089112607ec22985269647029c05b81c2953f06a41afc7b706bd2a1e2a987e0948f3d742128d9715210ad63db860f056906a60d488bc948b16ac5d949af8066007c0f7498787fe219245ec5b70b822c8a432c4452411164e30b83670b25217e051912690b307ec29d47ef852e0b1a310c4630cc1174e306863e8b6b1114330453b8ca62a0a25acb99174d0d8669e889f06c10e0626084548543007c42f41a98d1e291c33187b7096a0a041c089870ba6045440f84c110e6200454f8621156617dc30c860d05421fbc0d480271d1a00ec223804b1a562e243d489af0b6a14ea2e9c987070212d4523869509ce42cc432868f0f6e22f40fd88590806174c2c9485983f61a3c3db85d307a6164a2e9c65b0aba21a423641a9859a0a0434782c3058e06a417e4381930e0e042fb8a470c2a188415087ef0d4a183433180b109362a3454385d317121ea4371c5c10dc50e064c38a47096a0e0442c4987896a291c4c38865164921a608b8a4490b33d7442c8868964b12d45238a9f8d1e397445e4a4b834e13e2434c68f0b2621a42238a4a90b3196c2ae8a9f10b12c3e2cb8595080646ea376c3dd0dda0f824c3c5c10b6e2cd42508b24917b165c2ca855d10d33a6431f47b18b12122a25ac4b5148e219452387b70f62200431047b1896a291c72e82810d1e1ec42cb48658bee185405886208ca3261c2db85c10ca22d323f9c8691ced16be3c080d5075512d652387b709362c3c2d784b50c2a110c1408865117a40848508a9f021e103225acb0f0b5e126c25a87b7165a) (ReplayFast.packedGroup 6 0xd2365c60f0d960f2432286552332472a210c4250842228c8e58655242a0fea451ced1016a14a2365c3c90d96228a1dbc3b710d12b6e085812f02e1271630189c50cc200cc75949c58c0600d474585d917f6177a19bc1b112b5047619b8e8b02391cd639f8ada85670acc4e246078c1e473431f919900661b2a16cc60f0d12146c16c45c78d56181a2bec6650cee1ea42e387350af924064fb8901105a28b2577c99115c306c44ed4adb8c0616d22bec57d05492aee2728e99105d2ac624584e4954735cc66f81511ba129ae5358c34954341ec1b7863e83030604080499790a60a720edc99703b6267a1bbc37719be0e14734437787220ddc6704985a2c21ee21a1c3431309288e55e8221146d284e0a0816c93af08d471b48b198f222c46e5474197762efc5e944fd977613f45f045619772275c55543af8afa15ec71242438ac2090c1d746a58d4a440a23eca230be217cc509441388fa1d04589432f975e2eec2098b7c865b0cb41978bb49447288c2fa8b7693ab27544e148a38caa228a45fc5df04c21762197c32b065e2e32196c32d065e2df2458c3791b99228e8b485d88d532f1444a43b7876e2192253c6a90d562ac224ec4a7114622fc24e88b0875f0ebc2ef4a9f86ca0ea2547d17d0d2d29ae5358d46951b121c330487190e2268a541c5c11065274e23491bc8727014c4e94215842a0e641c6839319dd10162aa8404905f45dc4178c4094eb2a0c53a8379071639ba541ce6b19be0dfc73448338b5a278a372c7eb106600d21eec3dd206601a21c4c031069508ee242806883d33334727837f1c990106020823b1f4a1b940f44215842a0e241c88cfe89df183471884ef1a7929fe2ac857294eb33841b98ce494e310c40344a6b872a0dfc6a24a699d7a41ec8034a15942a3282527c0ab2121129654790b30949053e710814f1b1d2916622880c846f360c6c582371a412896512857d0afe399a512ce1b0af6388a037c06f194e15ec6574a1788c2177250ace1b06fe387a130c2610451283e26986ea8bbb176c2ee807f0c05085673a839719e1083e10a8d7b1932083c6fd42159c2a08546f34a0d80a21042504c55104fe293a503cc991c120dfc703406f8afa01ba500cde11a5e08dc70549dd9c8a390c1bc8cc093a744ec1a549498062007c08c4815885a27744c3424d86d20932402c2371845000e01c8037000512b648084ad145912de32d8657096d1c2e40283970712334a25fc81513a61c2c66c44a5929212fc2528940929325242568bcc93bb027c056843293b32e7c08f8a72901b203473049d78442289a4eac4fd13a1274e867837319a514e645c84390cce19f413f85389107100c1b488d10a51203666d83791cc9201666c83911cbd12ae441880d095620124e0d075067a3554695804b0116029c06b83bf1db126ce2128e7715f63cba3f6d009084a26cc57d87ec92b3145c421866b00c525564aa84ff12b126ce21283aa881b413c2068a82931f139c81047a589be38820dcc5530f4905d626c846d02ea05c422481b90281262628b85af8b5e1dc24c3c6010d2e222a473c8e70956238a4c2c33b115d258607687c08b5340343ce85a920e912f625e89609307263c0d889d8808702fc02149698aa6260a45ec8bd0b31204605f88108e0700ac38148ef819e23ba3dec0c70f79259e21283e4924f0c6c577460b8c162002300c5570c0121f63318b5489f70adc27d422d880e21f2021c0430459235e32d88d691a700e44694703803a1c0a364c1550d9121de06688768c5f13fc31748ef87d6285245bc28123090a3e14791629143262447581b113a512f64b481b111bd0a3e8b38a07097a2882141c65f051e0a0a41bc865130e0eea3ecc43109a51eae2218d3b124e043c550455d8aba445a141d141050621a417888ae855f2d8c15747a58d0e114a3c3c4470d2d1b8e0198321066119be13281d103fd19363538bbe8c3726fc28089d48c33270428089d88b87170c3c346079e6a1934338866d14e2181c53544b5979212d2303cff114fd06a633681a88bcf16dc2d58aba8bc716dc34a8a448b9f3f1c4b344bb8c32165a25bd107066109e613f85ce8123170404889d6835319bc3388a748123170425b85c1035201743db80b11002354480d917d068607ac4348653012211b413c849b0bee12ea2e8c5d11402179c50645d18bd217d458b45798af228242f48b5a80d301a486f443f887e22dc66c418d9cca0e1466d410d821a06320d4c1a90b8212de2de89a2894312845b585e9141d12862f185ef141906a65a287b70162200402e86950122174459c8c591862126c25b84a1151a06a22e8c05d0162024480d8d510f6e200413c85f70b8212ee21a8e89134d024680d81eb1aa2014c3db85530d1a0244330844f10a506a65028b3f0bd206a2159c50113b909e63208f070c7e0d4c2cb41a98942296458682e70a0a1f62058c5c1164102463db83a906ca22ba02ec1a901621a2c477827900ba0ad40488592813703bc42540918aa61eaa02ec05d04f202c434581a90f6e45f414081eb03da21a432986610ada2b5a02ec1a904f223bc80d85930ae202c419388a10aea0cf48548559224a17dc2a5865b06862d6425d86950f6e043c048846d0936139c28b850b12fe061c309842b0dc60acc79a805d013617a44d942b38c9a19bc33682b31706)) (q (ReplayFast.packedGroup 6 0x18c2cf872309b21fca0bac50b00fa015c13c8bf300c602444ae8a6102ea172a13cc057053a01f40f6821f04f22a44365850b073a1c8a365c0310632259c7d6872a84f3142c0ba8279084f02445c9895d1386199c213439d8aaa2b1a13cc17503d6183c2aa86cb239e00c44d680b51bde05042a2816c843f25d402bc0571179080e2d28b0082df080c0ec81dd2395058e307821f0bb21954357413981ba10ba02bc13900fa015c2858163166215dc0488ac309be30c414a881302de0e745078aed13fe294c5808af115262c14333867b0aa210e42f48278941f02440bc416f82de282660284f90a423fea409cb1f1dca0814107416380fa015c09c850b02c6204a4edc8a9109d0ed63078555239e401c4d683b513b5204e14a8f1b1025058e048860f0aaa473c80383b51412024430790072042058c14a82a3157e2d62504c9ad13b702942178dee935b3b444d6822893b309b44fa440f9602169c58340578272015c20789899306024437581790b5a2c024c1d1cd1abe389c29448998c462206048881382f22642311c60f079219548e585d907fe47742948033016a08a2207c13900c6103c21288431311103e09c805700c60244530895d081e172e43e8426881f01f402b881280c7183c7ae85ca80af04e403e805700c60244309840f166205e45798aed14a62c045788a9315ea2b745828667141105e64ae826d12fa25b40bc89e4881f015c03e813900c602448318b931322257413681bd012220f408991c503d607b4329846f093627444ed89b51396269420789e48227024419489d113b626d44e589a502262792031c60f0766155407f91cf200e3a6c8f78def0c8a2cc477282291c4e137c017814102dd015e09c807d1102015c598829500c614543118339115d188e2b98ccb1ced018e4ea84250c1e15546f780ff0c8a288c77283290cd2402424d89c31396278c44c89a480af01f409c888100ae20f4031895d13aa260a213c4a713a226d44e5897d13c625b44f28427074619e4311498393222e4c30ec26d0379018e8d984d90cae196c19f8653052a145c357806303c6187413186be910302443078f5d00af183c803855523de015a409d1b309b2111c28b888106da05bc4548a0e827304e45f941bd938625f44b68667242504e614a8f1b0122279c2d389e282371c0c101804480fb046c09c82d5053a260c285807d0a9e204c3078875207e138c0b481bc90eb130450b407d853a142c0f581ed0a9e45ec307807d18a60a8c55f44bda27a407a0dec1c11c42373c25e81f31315046e04f80a9023606f416a8ac50ff9188e2a882788ac7188c50e85ed148104e616a829d0ac604e443a84210a9f024441644218c1e0ecc26089af0a9e1084451c6451e6e41e41f280530bb90ece30781eb0aaa473c58483b3114521d613b816909c6204c16a8874827322f40f581ed0ca604e22a7c3c90d9619542a745638ac6024449e47ed89ca1fb249eca831349158e2b182d5053a26bc2ab8243076640d485c840a8ac7158c4ec8561117a024416a829d03da1394257836d0b3e0d1c40689a48ac302442b08a190cce24f24ecc56305aa0a744098983117a024416a829d03d607b434b865308da27642a38a73027e389c5714a73958a23ca4ecc64718a6389c58e498385aa25d614e881312e9158e16a829d130615542b181ef00a6012c5f989670d95260e4c182d5053a276453981ef0982014c02584550cc22bfc1f28abb0dd529ce16a829d130627645398b098d962b1e21091cb1bde3b42539d0350816287c74d84e509a6454a4ecc1d303d6472c5f9498385aa0a744c1865b0caa15542b18471131f13044cb4983930622f416a829d03da1a5c329866118a628a48d3498385aa0a7440981d3239625d613b8ae2905b20b44c8493d93222b0c4ea87dd13cd1f8e222898f0e7e25ec434478d965a190a354c41f07c1048e09181690fc61aa43c68a73127a2e7c5d78edf17451fe63338c0713b224f22b0caab14e62bb45138bbb0ac21fe2484c4a702461aa21e9c68b07a522be3918a908b4721f491c815b0b4604b23e3c97515f11e0e25392390f061f1a453c6dd0ae51e0e3c189c3139622e44ed48578cba22bc1a085728c0f181c4ff46af8dde1abc511482d905a23ca3eecac70fba242439988a68ad723cc2b5885713052b7e00e808a957b099c8894a8180d204b251bcde30cc10cb61968bdc9463270c5f789d08b47168c4f14a23a0060fea4bacabd05be2a020adcaf917e22af4540815b146d25965118bf0929f177c2ec86251da1252e41b8e8b10c9212e345884b058923064b282df12e91ab6356866513bd1ab647987a915c22e422b5cf790d5a2c222a6c56b118215345fa436f86de20ba437c86f21d524064a78937129625044a1894d087a2b7a254cae11396276c2548daa8c0f27c44808a308b97172c1e486070caa472a416c96d139625f441689da914f25b44e588a712f92b0e35586a715851bbe3778ebb0d7d2c8627487bb1891215e42b8ac784462572544cac7129e2c1c5448bd3105a2f9a42bc6ad15c22422356c6ad1ef21d4442b89f705be27c257fc01f0caa2bfa484c91705be2422311c5f50bde2e521d9c3b30c46176258bcc3d1ab631dc0a38d7c961b0d0c85a46dd9eee1b7257fc6b723ba1762301c50b0b3d14ae417812c80fb177403e86030a56) (ReplayFast.packedGroup 6 0xa0446687c304010cbe273824f06ae139428a832f088e0da41eec39b0b350e8e231812d0a820f721abc24f065e22f2127c05706ae0e8c253828112f612cc0f78053052a093a25ec169041d10ee02b868b1dfa449421d44a5894a015a127c2810982217412782bb10950936126812c849f0a043458295049e14aa259c057094e0d5c25984a50cd61ce417a84b5235a200225ac43d0a5209d405687de89670e8c02b846d201e129c1ab85171632089c2528739055612bc10744a786ae22f21d1c3a309c9129602e871a88fb014c746443d814642c221dc057201e0aac3d044278d163d9c16543a389ce0d5c02b868b050211c489c900f07460aac77e87a10843009c89243a3874614546f685970c2a087a1d1c0570d160a047bb83570cc20e8c2b28fd50a1622bc10f43a380ae1a2c2858045074609da207c277041d0ef689283b7a3061afa1dac82f01222692113d1a1044e1dcc2a4439d8de2201c2a44365823e13921abc0570502089402e893c85ff19e41ab878a83c3078402b868b0ddd078644f80570d160a0417f865b03c2074c7688edd016a20920f0c05705fe0d941ce81e117e60ece279886283c319ac2bb860f16ae07821cec0570d160e744c183a38c1e13c21cec89f043d0d9602b878505fd0cbe32d857308c6139217fc68b23da47cc31287a084f304b44178de5042a04b2138c42d1501090e51f89ff14821a9c8dc421f84ee0112101ca3f145a193451341a9932606a20fbc667065e305a0dec10b022200d20bccb231d5d05d66d189f080af015c0ba88810d12288c2c1860f15a905d60bc817500ae06f404889e682f3166c0fb81790b7e2b720d4c26f13fd05e60fb817902ea154c02b86890c3e267480381a90b3907de0ba8057012206f62ad861f133a455a0d4c1a906ca187c2d8855b0d12123c6ae8a9b03da215a0d4c36523bd05d60ba809113ce05d40488203141e05d62c989e70b26080c0ba859300ae146c4ae826f20c607dc0de81750b26015c28d895d04de129c83181f70e2206a435642038b4e2c020fbc5ef12b906a62aa914d161a102a0bac51100ad048e09189b7087a26e2094cac30446264202bc1290bd6015a0b7c73f0aa60d0c2da41298252056e4f385bf134904a6048893b00ad048e21d8439138d044e0898a770cf22a12089c67b0cfa2f4202bc8bd00ae0a44089411fa03a2702089c65d0ae1015e0ad80570206044c091812902de05d40fb811f0aee283a08fc1230252015c081811f02b6044c0b7817503ee06a450741f784062be20d4ca790c1e48e443e882d0222042c43a85dd043a1abc35d895d04da06a43e38c191d2d06a613681e718121cba0bac0910aee26a40d481750bc6171c2f3417588fa05d425a85f1096505d634c87cf0e7620740ba85b7145505d62f985f5170105be5f981298246044c0ad811f00ae040c0948163141e02445618af514a62c045788a9315da14e458241638aee0ed2094c16302de04a40bc840e82531554094416f8206058c91c856302de2bd45788a9315da199c40d88b882df058c1ce89e682c702442aa816302530ec40948c97117d058e0d489a902c6202c13b816f0d56305413c89d882df130c79a4163835205d456882ff02ea1a643e687d70e661d441d190dd0bea2302091c15b00ae04544168057023e056c08988650246058c08a80910aee2b2a0b1c115038227b439f8117021e299414d85b50b5215cc4e984a5067607e4766816f0d762e1c46f412397e609dc39f810f022a048c0488ac314322a24303816311a21a5c2d441639322410c2b582711825048e39f83b703d63c6a089c15b024607dc08981f70246056c08f80570206090c0b1809118620ecc4ae85e9043d0ece04889e482c715543078163076603fc8e583d509be37bc32282291c4e3b943dc871c8487056c0fb89bb0246188c0488991172618744ae41f78246056c02b811503ee0a6c2d4898883ef188c2a7412397e607dc0ad80570206048c088810b077a090c0488a190841090e8a68243138a1a5c81443bd83ee056c02b8103077a158c210c7830cce270a1dec0570246042c08881f7012215548a689c5205240b44a7421f9212270a091c1f702b6015c08189ed09c605a42c986071512129c3fc85ef024507de5f98057023e056c087811509ce454c5a4881509a629a40fb415b917a015c0ad821f0536042c5a1415b80ae087c08a815b0a16109a1d1c9fd13ea28e46d189ee843f015c10f829b0b523c6c28587ed0ac1087e08f815b043e142c04889b5132225741de89e504da10848ce83a3044225f21d1c3a31c71108672383a38746274210fc50b03ef09dc0488ac3172626d44c889e704e6304c4e884ff0fb9056e1a78056823f0a5c02b41139306108203ec1e70a9a169429e4063823e07cc11b405780fa015c14e8063022607dc43e8bf3043e024491c815b141e080a210c0910b45087e260860f084214840a0816d163e22a4772864483ef13045f981f71312111480f8d4d07aa191c7b28e271dca284a0fbc4bd1131044e0318057053a087c08988810c1e15541d981f70769044e10f8057053a07b40f5806300fa2cc46aa84db1d9a044c39f8a0913b605b2089c091107a044c56b44db8aaa472c0108228873b09cc2b189a9037909e61398c1482eb16ac26d406380ae0a7403e8279135e2fcc0ba850b084a))) (q (q (ReplayFast.packedGroup 6 0x1241af80408093010402b868b009202a48488f03015602d4335851b030e2fcc1408b470fc204d47be898c815302a445e410f83a20802054c05701520124345810f0e3a0ef2087c785087502a6024804100ae1a2c14090a30886077421083b68093012414d8049052e09ea024c117009202a408780910b31043e02b80410982149433582d9054e183c59688a28153010428d80a9009322f40208057022e01240878511023a1eec15a80570082146c291866b023e0d642148275041d047e7a6820e823b015c0208511022e146c02482d900ba15d45c983290f7628c2087c049021d045e5f980410a36045c054c05700821edc1408b4701521f8208bc0410092144408787bb081d043e020851109d102a6345898d026a061c17a82ca8093010428d80570502428c0248525030e263402b866b0502404421386bd01131f1432040498082110c02b82812146087c0eb804903de0bc489f40498082110c02b8281214615b4238404180820a6c02b80490cd60104044871d0152080430a8326815304a4044805709c601043458281097a389c0f4408980ae012433580410d160a040878117011216a414b811d10ba212c44f82f5057602a408f87e30969047e02b82810d160a5c3358803088a12d2054c05705021a2c08e8843006a07ec0ee8efd074616d48e5859e8113010408b810f00ae0124335868b050202244a580a90e721854150901b05ea047c0fd82ab10d23b0404f852904ea20f43228349025a1c7c2558541101902a6020805705021a2c0248089129619ac08f8201005600cc77e846508ce29fc054866b0a2e14543d7824c823f015c140868b0082043c14b91748153184c5c48091208623cc4ef866509522642044c117021e1cd41e4404980820a6c02b868b0082022412780a904f20a040248103023e05a4048923882d305a42718a3304ee0244561820313be1d040f381a91bf5047e285804100ae02a4140868b0112093c02482791466090c4a48eb3004e446c16e811e809325242ad8049101d04a602b82270081047e43e809113aa047a054c0a9049e0224020810304ee481444f921b0f3604a402b8281049e010404481e084f3154c50685728153015c127804101121c74081868b050209dc90280a924361e6c0f0812989c605a409441e19292142c75981e0815308a476e80a8849f010414d80570082022438e8b2f0487015c13b80410112089c27184bc844f1a2c140851703d32f0c3f740a981520b2a094c9a91a5a0244101411f93ce04a412140a9816a2f0a044c4a500ae02240e0811f0082043c140822703d20a8412782990d2e02a409d81f90ff9093e020810f00ae0a0408f822703d208942338e48844f480c52d879d0f0d07a60208117021e015c345828103d21cd44a541e98082043c02b868b050207a43308447044e0a6434b8a4f1199089e020805705021a2c0f48661124e15ca0f4c041022e043c0f440898b360104087805705020224150850b044a249c72480ff8f6e1a5a044c041023e145c087813b0a1603fc0448927088e09e2044c08900ad03fe02080570d16145c140810f0276142c08b82270cb6249c22380ff0c5615d414c8f03119903fe8a6869701fd089e02b868b050219840f4c7b714c9047e273805705020104232811f03c308942cd411f8082043c02b851702761194044c68b05020a5c401404180820cbc127865b03c2015c04491cb0c06047c39c82f511060e6a08fc8bd00ae093c32d80890cd61a2c140822707b902262cd824f008207a4044901b06ca07a404481e1049e196c0209219023e070417f80fb1642238c2df88f085ff0784127865b008207a490c811f05fd07a65f980890082093c32d857103d20d9627685d683d3093c020808903d20bfc07d805703822c841abc05d11e50bfe119898683d301041978473067a22f2044c24f065e010402b850b0a2e14540f0865b0112486458c83250b36047c0f48233805200b422a41e9883e1aa43e085488113093c1b288bc80830104044815b8c2a16ec400408983c2010490d809102b5010645e824f00820f743db85d68083093c32d80570d160a040f480410cd60224113d091052a2332020c1e1049e12cc0f48041065e09dc0b481c1012224044c8899315c237220f4c057049e1a2c1408449067e1e140f58b52808322f402080570d16093c32d8517111e142c140808903d60d5c02b82810d16093c32d850b00820a54044c8a71da615ca020c041065e11cc02b85170d160a04261866b049e196c44782270c821af41658fd50401010602b868b049e196c28b888f094e093c32d84c30ace0cbc239832900ae145c1ce868b05021454894866b03c2223c26d850b044e01040f48089095a2842044c089046624cc49b8941128625341ca824883d30e7447f823311cd01066968041142228fc51d8a1d145e0bfc516404192aa184c0f4820f040242940e4842b008107a650585d1114901060f48a07008229aa1c0c9af0701130e2618bf289b7196c5ab85de89870d9412744b396ae3fb21eec785049d0d9602b868b0cb6145c44784a70ae10cbe2738057065e1a2c12784b30a2a0a0438f83dc865f12cc0f084c306ca093c19784b30a2a182c272844708c611245478369013e29c441344c38c3e473a259c4e7117a093c19780570d16196c28b888f094f07ac14a83578cb6) (ReplayFast.packedGroup 6 0x18c0ed81e709c207720f3c1db05aa0ad403181e70d360a2c550820f084a2a440348703002a0c9451b420f868a1504823806883cf076c15a8063208e077421284d283bb411c1a2882e83b70a5c0ed8063025a0b5415a81e7068a0b6409e81dd09c2005452341dd83ba070413c82a683bb40242128b1b01da0b6c39383e115f619140ee83b10c61079e031812d052e076c16a908d174a11b434d91d7008a389c5a741db856a018c0f382d5052e083c270921d008a076c7ae8f6d12cd076e096843505f2011439385c908260b8c0ed8aa2841f04b45d2901f0a4d079e031812d056a0a5c23981e705e2487410741e7825a0be421a81c1108e17847018e6d1bae22842b481e705c60cdc4fc42f1936640244b381a10a122582107c8550b92104c171820f18a609e2171c12d086a1b344968935120624bc48c857d1219083e36680ed1dca0b8c1078a03140a128c47d42e3835e03b4772820f1eb2246a15ac063056a21c216cc01b07110aee2a190f2856b16fc2d685b917d5093e380882282370dbc10a406385aa046c1278063056a1a6c15d829509c23c6c2a082988577135c1a1833d0c0a3c6c14c912323450ad616a829520550a9e47d89351206442448c411b849e0a9c16a869b04ee0ad414a811a856b0d0c231860523ae0112153c29505aa018c1278297054e046e13b811a854f40845d285268543029480242998c7e34c4323428985d60dda031c2d504e2018c8794279893e3122138c8b311fa3b9a031c24f05aa018c2a0867f09c20d0c19e8605085a095e52a895f0089018e031824f852a15d2031c2d50cfe018c27083430c0a070409188e3079a0792091c1c103ca16b44c5406385aa19fc62984d7052e142c12b90fd1da6073c78d85a1049e18fc32385711eca17dc7a6854b0246258c47189a11332018c4a94123824616b44e789e10c5e26c2127c2d518a6135c14b850b04ae0b5433f824e84af261c5148285052a1e14080424fa1fa3b4c0e7821e833f02ec607819f04ad093634286a083db350c61483791a8104a66b88c3f06f235ba08fc1291bfd013e0f6804f03d6047c3f041ed85020a740f581ed023e0972121c26d1ddd043e32a810e823f196c2ab86911126047c01a42399c4e357c29841dda2960772119c5ff0bd21a920dcc8670082236c43c924905c606e44224227884a0d62101c68f06c107860f0895a84032f8c0d581e283ef3af442683e283d3111428f889683c7111463141198232403a0f0c50112ad077679781ca83af02d405b863083a313642a441b9a3420c1a0d4d14d080905e62238bd482df408c020416980b21e8a057c96f1aa101ee03d80ae82c7063c2674129991e0de4700411f826a200a08ec0b91dfd045e0fd82ca821f196c45540dba416408481b8319106d02c623f85488157183c8e740a988c6132c34940a183f6226c7c98b0302623ec203ec0b100af3c6c048404b8c1a156c32080211c22174a024c55b09dd0106024815b0082015c02580490a4604cc22d82cd0e2219ac14083d30d1622dc7b790a51006077422591cb1902074403e84290dd901f602b8041059a0124025871108b622dc14081330d16200c7b781dd2396112c28881d11376184c04889df171221f43e487ad00fa169451d404b8092056c45e80570502012402581eb03da1a2c02082cd0cd642441448b528097012402b80410cd6012c0878057103e042c08a82ef059a1a2c14082c702ba02a40b18ac1014229940f184528153015c3458281114e2994050d1a1093a083a025c04100ae012c285811c8097015c02082cd0502207c08a82ef00921a2c163815d12b24562024c0410156012402b845b026614440fd82cd0502012c05481ef0222014c258816d1646321c050812c8153015c14080ab0082012422d804b059a04cc28881fb0aba207c0de86c302e6015c140855d08b607ec40f81bd013e042c1778ec10a221d14096843301431ec4034404b80ae0a0405580410092116c44f921b026614441668711044a406c21b844b11ae184c4dd82390d861d940b6849b020622544154049823e015c02082cd0d1602a40248e8d0222014c02581710a560aec1b886be8093047c0548057015607ec024828103da1edc0dc404b8156015c3458041023e0124025850b09bd012e08a887302de407a024c11f0536047c05480ab00ae010434582810252009c2c3858f0c3e3ef40258381015202ac02b82810082047c09480270d160b342c3858f0c3e3ef402582330c2610dc31381fd04ee0f4c2b78049065204bc56d8b1102da126c16e81af01b63ebc050835913761e6c770805d1322279c0d48aab03ee0c22025c449088e045c746804b00a60f8c23984d904e1045e34b856f1662181408b4129859a1e8415d817102da150c0bc40498aa601242b7411f808202ac02b881f022a0b3414082ef0216166c34582250aa6229c2b983b31c5a142c56084ed113606e2055c057008202ac22d88b721a6077435c40ab81562fca08ec81f022a1a2c08e82bb0d7e44945ed8efc823b0b341408b1110062f6c8c140ab8152015c1408041059a0f4c345811d1e0607ac84881ed1622449405580b9025e1a5c5328aaf08a2198208ec057008202a440f82ef021615c40ee8a650156080208bc0ad013e1f6441340a980ae010413b82cd15c501262b686dc808301240ad859b00ae)) (q (ReplayFast.packedGroup 6 0x1640c988770191036606c812086c30fa470e40d9813e029c0528151194200dc06c8e21076e037470f85371492055c36a86d90dbe1c644618da706fe38641b081b387820f1c0d9437f994203647108037076e292436a86df01ba2edc70f417d873a0cd206cc09f014e029406c8e1b0792037c0a8cdbd10320dda06fcd2f194200dc06e8e1f07d60edc05e81af02a20c9c06f81630dc21c3438b877904d624e436988171c3205f420c88c307820f1c170cda7036747c470e417d80e2037470f83eb00be02f460585330a6a10f42758361078e0f4470e84f71b4e063c0d9817d0ece0b849084361817a0212193c47509121ef46c741639b7a0dfc65040d981b2048669780d515c50366053883f1c3212141db80dd1c3e02f41e783d31c1e03646de8ca106c2058c7118121143e44a470e86b706a218cc750416387da0c9a090ce1901ba387c1e78081076e02f405182c90b160f7470e83df07d21064299885f087a434430f86bd09d613d404882c31b4e2e147fd8a6d02c604846c743619b7a1de43bb86d70dbe0ef41b043dd87ca2d5a1e9c0dd1c3e029c24283b704d618ec823871f1346162c32142b381b20dda0c5cda709d6062c6c74151806e06bc1db80dd1c3e028c04f8f310dae24e452481430fd205441598e211aca03bc5e184750d22120c3748b9b1c320c3c0288469119204621e4c0d506ed0ef66de8037076e028c49c8a4902861fa4710848d17850eee75e8e1c876f03741d9ce1f072e3282141c28304110df61be8e1a874732841c28e1a84630e4470c40878a06021c11a8de10462382a1cec56702590e6e8058da68713369c07089aa87030144424437f82861fa40a884890136359206ec0dd06ef247470743739b4e30146c743718912363a1b0d0ff1ac90ace6de8ca10fd205447e08d6481931dd438980c90a6e06dc139847883c306ac8d1411b83c20d8408d82b30b9e210435a87f50ea2046c159836102be173a08dc3611376010433f837313360dc430d851b0aa6406c08d869e86e70dcc2d9861886e71ecc400861b06e30d842e7884103c225dc1b7c26d0e1d0d8651a836086cb1a147a7903a86c3017491c4101963603b45568c0f02010d7e0b581c0865b0ca473b832c869f19ec3398a8a869313dc8ee434387f2297a197c463069501d603a8fa2864f18d420d4325805a2a7c37241d983b2473a171c5530d02422441080b904ca0da463e42bb959e0b8c59b8a0504da0aec52c870f15310c2617f8307859e0bc217fd0d100810bd62f48636849f1a0451a824e85e30b4c03142e385760b8c340824e85c72cf4048855b0b7a13bc59d42bb946a017459e424fa196018c34f420786fe000a08bc65f0cae045a001c00300d902a6103863f2152093c200856f06320eec2e980a920590ad64be89cb13d222444c840a980fe213c2b8807f0ade18fc7e484010a92005c1a18295015210fc153c05d1349081e1038256851341e432042838cc23afc07e8a9484af36743fd8a3c840f102c78d805300fe0c642aa8257049e0a0c8d18b57040e121c54d428380421eba103c3f5081642e42aa8207069e408212bc3f5081642e42869122849f093c1fd867f0081093e662910084872d9c5b985ff16d908060a1898a83ff080402090d105a6406c0ff812c8403056c80d8041028619fc34e8747040204b413b8b170b7216fc1218af6841f1fdc0314201857607020f4d0bf1bca18fa0f1c495091e3afa0a9c3e907861f9a0a6c3730fa9052601e806d245e031c6e0413d98921bd409e814902a6313209ec6f5029a30e2091c1e9198608646f94063852a018a08dc28d0d0218240f184b7104202e438f406380c6406c08d82d504ae0a5c031828b0d02048c231813d0e3e16446af8044827b048c23186810cc22e9409e8277040201142c3820e840309dc022876d016a02e429741ff8b7223aa09ec6810cc2157c09e8ba5210a07fc0e081e50b72228209ecba503820604096820105f210d409e827703d22c5c471413da10a07fc2cb80450c2e389c2974123974a1a0480f8181165201a4091815b049d048e17c828882370a2c16a8063052e095c153828309c2126c34082b50e060d1416c8fef027a013442683310cc2156c2a18123023614542a0850b06b1046e519832902361fec6a682e311d22fbc47242e385f209dc58b82eb03d1046e17c827705d6046c0f48e4a8247056c3c0842505f209ac175812311be238486c88f4856b0b540318257054e0a0c27086811652150403442a78d0215d4494870303fe099405c8ded18f90a0e0968953134e258c884898084f3085442d882e84af0b547dc8062841f1c1477341e9842e086c64841e38cc21b8c84440638f6e0a5403141839bb237741bc8c84830304b42934123823621bc6ea411b872e0df4670406382360b5415a8063041e09e434d8123052e0a9c23191d703060a0c1ea825703c6149c6a681812345078e8eb813f03bb389c02241838eb2448c0c181e3106207a40ee41e383c6149a153c29702460b54107811b056a407c90e82570a4d076e31e8a5c82470b5413c869b041e046c0ed82b5154201a423191d7024509e608d829708e60b54846846c841f046c16a82971749079e14b847283bb10f48ae411b83b60b5415a806303ce138455081dd02360b6426983d50d3a43cc32b8d4d0a4d046e270811a83bb) (ReplayFast.packedGroup 6 0x386c038800b000246d418c8e1d02923714697410d8db2002c1c188d51272387c1ed8d2e81eb01440388f8301b203cc08685530fd603d43408c310f49043618b917e81b31edc0288f83062e026e4c3834680e3002c06c8e1f02a238840d280710135032623a8fe680e301c470d8155062e036470f8ca10196054471080c91b1e069400580010a6e36f420181a106d211d420a8da7116a3b0c36c893923f634bc6f0807903c604340df41559942036470f81511c4201c470d80c91b1e069422b800b1c3240dc91786d30dfa06d429b81551b7a11d40cd41b5801648bc36d877d0db21e4c262815308ea0eea0d2c395194103260a880711c36025481b8eca81370454495407182a2388406c8e1f00020694064809b08ea054471080d91c3e363c650800b11aa01c47618dbd033722d40cd8da68193026c23a80d91c3e0fac00580010e7e06d46c7851d0a3202ec11f8ca10196221406441b582a2388406c8e1f000206960d285371b7a06840ac81c4834b026c23a81511c42036470f837b08ae002c262879311aa328204dc1511c42036470f837b0576045404d41558a6e36f42018eae8243002c49c86d90db61c643be812108ee363c4678dbd0a6e230c4778da7078e0d2470e4121801624e436c87930da61bf40a484c51c3a14dc6de88cf069204846c7409b88ee026c6c7415181b2387c0aa83c102a1058e70d83130775055606c8e1f08d238640aa84570016328401e922f0daa1d545e083331c360c4c0abd20f1c3905561c58ca082a311a470c8001029f0f3c3278d2e8257292c8d140d981b20376000915c81b303640bc80dd1c360fdc095805108ce0cf47638fd304f504ae23586570cbe110c42d40dd81b205e4710812b1c3211ac81b844301b904ae06c8e2100160f6c1ea833d1a5e38740958ca107060524096847503c105261c180fc82570f5470e833d01b238841e08d8f025605061c18ca0825711dc005812d23aa2a9c3b084eb07f214b476181a7024322d46d340fd9efe24e206cc3c108ae11a408a81c11c3232846de839101b1037674c8e1b06ea0aec23b8d8f03563e7a06cc0c7007a002c03686d30daa1bf43aa8bc10666386c187801107ee0da423a848d0f7e363a069c0c509220212005c3770286002c3938dbc817b0fb44b88e2281470f3c373400b80163282006c001053609d4104400b835e055c0b18e20800303641db80dd1c3e02f400082b31b7a037c0058e19194204840a4803d0da61b5436c87090dbe1c640068da7176e3d040da8d2f0a66035421e8e0f09d60c0c0bd8e1701d6034a006c00b1c320edc06e82b3024232840a486d30ea6036470f80a301fa3c044d5800c8017002c65040df8326064470b80d389f6363a005c2b31b7a000406e8e1f014e04ac6c7800b1c4201c46f68e1a80e311dc3de400b856636f40958d8f0322048402c80d901ba387c05e883f1c360fac06f80d51c1e034c36b82411c16077c038807700e638746d380fd001501c606c82b31b7a20fc70d80df01aa383c02c812b1b1e064406e8e1f07d602f409080d30dae090470580010cbe01c470b80131c46082c0d2822c81a703641db80bd00da082401c80d280e30acc6de883f1c36037c06a8e0f01ba387c1f5812100b221dc36980708257036400080a301f20a040a041218566000406c865d0cb2028c0a1888f0fd10036275814e8003036406e8e1f08ea003470c8001194248bc36986db0eb61bf43a9877d0dd2386c24284971c42363c09588b51c2e369c91880fd1aca04846de819b09d613dc0a7c30b1c39048629b815313563872064c4151b4d00060a1800d1c32036406e8e1f1942032470d83eb024203e424488391c420adc0e38e17000234ba090cca10192050c06c86590cbe12647d487e88193121424b814e801b11d406e8e1f001a0fac1f48e1b1c3a20fc24b8d8f1942053c05380a5013e054465080710da61bf43df88b5071101c665083b712720482006c47501b2037470f800d00e2388424284891c36363c0aa8ca111aa3b0c06441558286036465081471aca03cc1c04071801a036424d8ca100e2055c0a781551b7a0adc3908d6480e3003423a80d9076e037470f8ca100e236f429b81b71b1e0adc24b8e1b11aa1e4c264869500823c220dbc0dd1c3e01c46de853705ba11d41db80bd181630340c8812b0e0e3cac3be87950e2e11e420c84c5036e17b428291b8825701c46de847501b204ac45a829f17fa369a038c47501b20edc05380a3014a1f0469789390da61bf40388d8f019322d40d28da680e3036415b80f9107206ec363400d88ea036432e86590cbe0edc05380a5013e385c0008d2f019236f440c8ca11c1e09140068e2100e2065c0cc8da71b1e125c70d81d512721b4c3ad91d5050638720eac155055a3592038cca100b201c406c83b7017a1d9c369820912720554069c2931ac9003670b809f014e02940648dbd1032383c12280011a5e328402c807108ea03641db80bd090a122470d8d8f0332003437981470ec608246b291d503aa03cc54a8e1c8193385c6508193000234bc0388475076e037470f80bd00b200dc1938e210a6e055c1bf8a490da61b6437e87670e320b94461908706e500061db80dd1c3e02f406a80d31942383c6de830303260c9c710837f00020322193c485064e386a1bfc53702ae3e3452440c982ae)))) (q (q (q (ReplayFast.packedGroup 6 0x386c1fb80671b1e03bc00383691d8e124c3db88c904f5001e00380f300e2010c70d832108d6007c0338d8f1d5200b407786a300f640245b7859a80f703cc00386a300e2386471080431c360c842358ca1071e0c7c70e832307ee000432784311a5e15bc19683cb0b6e2c4a033c0431c36002c033803101e2369c03d80dd0da61bf406488b480f701c470c80f3071a3882033c0711c3203cc7108067071e3282033c4151b4e019c6508dbd00e238640798e21000e14cc0058001007a1b6438c80fc80cf01c470c800700021514030ce1f00f632840438060807b00f45244043800201840798e2100e238641ba80070a66002c0428e1f0086363c23b82bb0a0e144c2a280671b7a03d46d34043808601c404080d907c5010e0798e2100e2386400580010c9e34bc0578e1d00863282057c0010c9e34bc0428e1f01e638840038533001603646c784770a8a36f405780f5928a230a06cc0f31c4201c470c8ca123a604aa057d2171b4d02160388e1907d603d4650407181e6388400385330016021470d80711c3e3e1c69780af1c3a0364650893902921b6423b87191b1e15140d58dbd11860e6a06cc0851c3603cc0a08e20815f021470d80f31c4232841c180711c3e328418c83d51f0e34bc0428e1b001624e436c87190f2602bc22b91b4815f03cc71080070a66002c8f484c51b1e11d407788cf1356040a038c0851c3601c4057877880e3021470d807101b203cc710837b07d6001c2998ca1019610641e091b48207369c4618dbc81b303cc710837b07d60c6470e80af0ef232840038533019605640818418815f03cc710837b00161b5c6508939021901c6079800100e200c418c81791c3a371469783c7010e3282038c4571c3603cc710837b001600040578ca100e2032c0798e2106f60fac003853302b2106469783c1024102be22b8e1b01e638841bd83eb000e14cc0058475098a1e3c3c8875b0ef2475470e850707fe477485d83c11a5e031420c40859942049c0798007010a387c1a98d3f01b2119c05784252406166a057c12701b2119c74e83530d1a014436787b7015d02160428d2f024e0c5c003808707820f1c70e83fd1d3e141c1b44087801603cc710839512721b6c3be86d90e321b5436f80bf000e14cc20c83ed07d2388c70e89ab00fe021c6d38e0f118602f46de4127862e002c07080ef01e2363c6d3819502ae34bc06481270e0e1df465081599f0e387c000864f01e63884003853301960e540aa4157862e03bc6c780f11b4e065407080f31c42002c06481271d861b646508399127103ce0ac808502ae38640288469062e03647c191b501e607dc91e85530fd5055e00381570a82387a0abc159194203d41f4815682b300040038ca10a66002c70d81591c3e28541f580cb01ea3864234816307821064038c7790dae01c20b1c0f51c32032c0038533001600046e291b51a5e0c6449c8e1d0db60f1c46c41598a82001a07ac0070a66002c07a415587820f641b0841882a3382c4088e0e829f387c6508395142a1234710412b9b4e001c299800b071e205c49c8e1f0db21c6446185451b79044649c80bf182104360428d2e81bb3284005893901b9040e1e38d2e810b00047854037819e002c01b89390daa1b6436f8719010a41ac46183c105c103d691786db0efa03d207ec8c300c103d603d87e681d7000400982451c461e9c70b40dd9a5e2b8c79b827a80f700041e0814e80e324e4030cf0b1a5d001e03880dd000e36f40b3910d01e9001e65080071c3201ec1c8806080f7001c70c80010782193c69783cf01fa387a030c0dd0016238c0ae8d8f01ea135415d90d1132a001c70c847500c20c440b1406180e2037423a84e10222002c65080071c3200f4063806d0daa1d54369849b0236040c199843908ba1dfc3c4806101d6369c03d8e1b08ea126c23d9049030a19a41648b0e81d71bf478f867d08f5018603880dd09c2002c65080071c3200f4063806d0da61d4c07a806109d622246598e1d05460eb46d381bd00e603ac0e4816881fb00041e083cb22460a8454b8e1c81eb03740038e1900e2137c2748eab02ba36f46508d8f01fa1b1407a40fd9942001c11840f5807a031c23a800b000201b436986d50dfa1d543df8011066a0f04193915d1c3d037603880dd1c421eec618800108b60104569828f14fa2ef41738e171fee09b470740dd9c42001c70c80711d4e426c42380fd1c3e149c275800b194248bc3698753061638741ff915b22c214ba003c0dd00e2001c7108c31108e03d470d80fd1c3e0dec15d84771b1e0564126898481fb3a9c1fc91a322b6458206ec00700e2138426f80dd01fa0f54868869f0cae04ac03040fd80e2001c07a8a151c3e03f426f40dd80e2001c26f80f501ba387c50a80fd801a268c868863b0c6a383c711825b080e4104340862c801b18fc00a90d1080e3ba47b4400781ea386c23a8007194203f4086816702ba36f46c787bd1c3e0a84006410d800e274c07ec47501ea386c650810d1c3e328400583db1a5e0f5470e838501f90436003810d064e36f2086c00b01ea386c23a88d51d86066a003c47501ea386c7108ca102a20f040868ec302aa387c0038dbd03370144038800b000230046d388b51d52363a003c3eb070623bc3bc8f310dae0d6c0038a4882ab002c1ed83d51a5e052470e415181ea) (ReplayFast.packedGroup 6 0xfbc18a80131c3201cc02186d5000e3594023800b00da3282039ce190006387400585330a82387c0308ca080871d543b480071aca011c0018e1d0002019470f83f9085e0f0402183a480cb1d543b483c30616010e19a84eb0ace0602009c0091c36000c70e80071aca11d424491d50102363a004c1af000e0014242806520923ba42428007107e137c273901f1d9605b2002c485080615041b49049118e3ba426f40038026483c0018d2f000e359401b80091c32011c009800b019a0f0465090310221000e03d83d71c3e002470c800b000a010c0018dbd00f60f5c70f80071aca002470c800b018a369c03980e5031e02141ff807f000208fc05d81ad1c2e094c1258e230baa2b7c115408587d6017c06780470139020676289cc8007004c0018d2f01020fd41eb883a8103387c04080850085021e05a8e1f1942032c02c8001010e385c0cc8ae3017a21fc4358e0a810f1f2c57140858016002470c8ca1245e1b6c3be86d30eb61b5c06580590102000c6978013000205dc0438d8f03ea0584042819d027e006c6d380730132065c70b83ff05da0bcc5c5409987d6002470c807f00023ccc11f80bb0802388c2fe8247029a383c047c3c104f9021e1f580130102002c0048e19194248bc36b80cb00b200042a182a305da369c11f8073032a3cca040c0091c32002c002c0050da648bc650400588ea002470c80130eb61ba42428e1a800700140408013194202fc2428ca108ea002470c8013000e35940058e1b2062000c369875b0dfa3fe404c8d8106e1001600480051d7a40c2002c007001235940028ca11c32011c005811107820362002c0050025010e75e8e1a801300246978043006d021607b81f4808703c4009c0071aca004c697808507b238641eb8e1f018a369c072800700863592042c0131a5e01ee000808e802738840038d65001600fc03d8dbd018200dc1fa80131b4e13dc74d8e1908b2474c6c780e3028a43c429983c104a20a8c3448946802701ec6de80071aca00dc71080e5031e02140d580130df21d740438e190e2a3a6c78e8b9680271c5c009407b9c4201fc0038d650016328405f80d31c360e0c49c80c51b4e1b24068803700f63862069c1a1194238840698da709ee061a069c31f017e001c6b286c901fa037470c40c589ee28a2051cf7f00d9016e12a8e108023328401b80071aca00fc005811112721f4c1e086d30daa1d6c78780a300223e046d340119c1e014c3db80071aca002c06280d31c4603843678e1b00b60c3c008880906990386711856d239e1fec70e80e11c360c5c1fb90d51d39038618a805a81a700042c240c59c1e014c0038d65001611845bd81d30ada04140038d6501c2038c4988d8f0bb2068c01140a380a6001c6b2803f001608d4705846103a615b40828261045e038449885d8806f2b8c0038d65018a038c6c780a3006e034c65080a3000e359406280e51b4e387c01f800b03660442069ca15029e0c5c7c28368818b028c70f80071aca00fc00580c51c42034c0778ca11ec624e2077c37b01ba386a069c0c50016001c6b2803f1c3e388470e83c719420e5408840c59c3e03140038d65007e002c65080d31c3a3e3c83540d39942028c70f80c5000e359401f8081001603bc75e8e1b1ec6081a051ce1f0016386440b8ca0806f387c06280071aca00fc00580f31c4200dc70c838708b22edc05186e10022041a01bc0f31c4218cc70f80071aca00fc01b8e1d078e0fa40d280d2806f03d406e80f31c42387c0818dbd0a6e00dc650410381ea037418b8ca101fb01fc0038d65007e002c49c811107823a7c1a484eb01a2369a07ac0f31c4218cc70f80c5000e359401f80810016386c1bd83eb01a60f041e38e1d00fe0c6407a8dbd069247bc6d384eb1942034410340f587d6001c6b2803f06f6034c1e38e1d0782002c29b86110ef61c6446183491b4d03ce3198e1f018a001c6b2803f0016328440b8e19076624e408886d30db60f041e387090efa387403f80ef1d7a386c1f5841d0a660a8c8f78da709d636a40688dbc8013000400440efa41e03bc70f80f187aa0332077cca1018a0df470d80071aca00fc18c8475001601b436d877d06e2002c46a8ec307d601fc0038d6500021ef445a92311b7a369c70b82ed06921e9c12c83c11c4618e470740dd99423af4000920f1c420e5470f8e9b07aa141c8ae40d1800e359407286d30daa1c2436f80d102f503660038d651b4e328405f800b1c32205c3648e1f1c420fd441d40d18002065c70b83ff110e1f2c0a840cd87ea00041aa40879c42021c65040afa1fe34ba009c001152e0fd40038d650e1a3edc0098e0f10fe096416b4013800e3594072818f0e1a05ec2758001152e02bc711800b00ce385c12f80131c360c7c767905f0ab63792009c18f00e6017c1f98012815f002c12d82671c1e019c70b4087800e35940c7875f1c3e021406386c91c32025474d8e1b09d60e0c2c64085831e001c6b280e51b1e328406388d30d921c3470c817b00f713ac74d4067819a3e72032c067062e14cc70f80071aca002c650803901960da405b83e7072e13743db8001083a034431a8e0f00ca388a038c00b035606846c7876f1b79019e70c85331c3e002c65083bb00c348bc7ba8152808738840058ca1245e1b547878fd0800f00040388e1900ce363c07780610086)) (q (ReplayFast.packedGroup 6 0x8ca036c3e10396019606a8d3480c308ac8578c3a80bf0a1434b885680b316b4528404395ba2244552403d9a622b8a01bc5f71b75008e6a8901b0df6014c7eb401194420044572401394aa0102008c037002229bc55482df02361aac0118ba70cca004c8134037802600445378aa905be1aac08d8baf0cc6409a011c01114de2aa416f86ab023609b401b8023175a088c36883050c920874110874d17561cdc90d918f054900de0088a6f15520b7c5d886771b761b442fb821d0442473c5d54023802229bc554827f113a20c44008a5517562ea42fb855105e9004e0088a6f0be617a42fa85ef174e2eac5ba8bad00462ebc78d8831081645ec5d883d50cee191c1358012804717bc5d685e9175617cc5d3801114de19c4136801394de2aa416f86d1060a08743a480ab239e3a1c80b8bb0802328d402e8bae801f09b4005c2e71b75002610286870ed9001e02287db000e086c10b8c9a800f333c10c8dfc800b278c37f8be8800719b41a740018002001470c8ca1001e001c6b2800b092e121424781711c4211bc22c838f124900060048dbd0002000c70f81a11f85000e0018e1d000a386418980071aca328401c800b071648bc03086d50a660192002c00f062e0324650800f000e00040088e1f0026363c9198d2f00460e640028e208047001c6b287b71942002c49c86d30dfa48c470b879715c5004e04a800e8023003c02f800b19420e5c0038d650072032c03686d30dfa1b5c20487b7001e00246de8001116a369c20180871559003e0088e1b000638740038d650016003c70f8ca1142a00e406580a2801f004470d80091b7a000c70e80071aca002c00785330a8e38846508149070634bc8ea8f870ec238643c9905a801f00440048dbd001e06740018e1d1c360c540038d65001600040df8ca102c200e47108149070634bc8ea80971f0e1d843aa8e190f26474422c83c1098e37dc03e4011801236f4007819d0002070c70d80111c4200246de80031c3a0fbc29985451c3e0dec65080091b7a000c70e80071aca002c01c80cb00c201b470c86db0efa10641e083c7119634ba008c475001236f40078007000207d40b0802901f603e4080400f9b1e386c0018e1d000e35940058ca10072003c1d1802323a9003e0078ca10022363c70d847508ee38841c280091b7a150c0d080071aca00e40018e1d1c360c541f7800b0026387c065806d0da61b6c3ad87530efa479c44483a7007a106a009ce1b001236f40018e1d00163ac400984eb07b62224697876b0dae24e2007c0071aca328401c80111b1e000c70e8e1b062a0fbc0048dbd00163864818803708ea11dc0d08e210a86003c70f8eb1234613ac444876b0eae05f2007c0091b7a06840018e1d07de002c91780cb0da61b6c6b687530efa003c1858351007b17e4275911d1c45004e0048dbd0002004a008c0091b7a00041e080110026387a01bc0471ff2008e3b087631d861b6c0498d80802715148ae40118782000c70e80091b7a0f1c1e18d2f11963862004c0031c3a001c6b280091c4200441f78e1b0026328401c8a490da61bf40118e19012a0c5c6c780c91399008e00480031c3a00441f48e1f07e2388c0098e21000e3594650803914921b543aa86d30e4a000422c831306660f041e583a1073e34bc2c680791b4e069c42880231c16383c0e68df71bc1004e0098e2080230024710801100270e6465040118026388c0088e170326002471080031c3a01dc0038d650002328401c80c71492010c36c824b0e32214401b8071034e34bc29b8da71c3e1b247c38e18806f064c005803700ce257c70740138022385c0c980091c42000c70e8077000e3594129803d1a5e00fc06080131942010e02c80428027001c6b2803d1a5e03040098e190022385c1298193001238840018e1d00ee328402c83831e66386c469805f812a363a01ec0131c320024710805f19420e5401e405f8022385c1298193001238840018e1d00ee001c6b28ca100b200e406380439e1a292201ecf871c3d004e0088e1704a6064c0048e210006387403b8ca100b20e3c0638f0d007900460048e21000638740038d65000206b400983f90fa2382c0088e19008e11641898ca100b20e3c063803d0da61b5436b87530eaa0ccc1e58d2f00f21e9c71180750fca063c0c8818a802332840048e210732031c0038d65007206b4000801307f21f440048e2114921b5436f8f871a5e020c0088a008027002471080031c3a001c6b2800b0002387c01b80cf0a6e34bc650803900c20e545248e190db601343be81550119002600980090745004e0038d65001600040218ca10072031c03686d50dbe004c1fc8541085e0f041ed80ae8027002c0038d65194200e4063806d0db61df436987090dfa1b5c02180031c3a002470d83ef00be01dc70f80371a5e01340098d8f01c60644092876700e6069c0d68da71c2e0ba47db4013808600dc697804d00f2387c00982bb0012386c0018e1d07de0c5400580071aca328401c80c700da1b4c3ad835d0cf21b6c3be86d700be126c03b8001181630340d58073031e037c0c98da71c2e03dc82587a7057a388c7bb8581006a072436080e701d23eec220407380f2000c70e83ef062a1d6c1ae805f00ee00043b3823f01d602ec70784071c4617f4047841a8087010c0638ca08087000c70e80091c36) (ReplayFast.packedGroup 6 0x125c914408f8012464403a829500ea0aac022408b8dca154c0f740559bca3a6414080090116015409a916d2451015604f8de51d320a040048055006a1034249916d022d015603a829501ae015403a408b81ae027c6f28e9900ea0a040fd85890dca0a5402ac29700a901d63a180090e163a646f2807522da022c3a18de51d3201d4004924907ee0a042c481fd0b2222ec245819f02e63bcc046c1f906ad022e74c82810b8901d6140901900ea0b0a043c00905f10216109821b12be363203ac4930b2101b665f8399070a3902020caef11e50026020800902de0bfc167820e801301048668008807f268c13791188013023c17f806300da12140048075010a15d2004c12d00ea021404782ff00c601b401f8a81010e11fc75280a500120112042c08f05fe018c020806d010a19fc045828d20e615b423f866081170104036808f05fe018c0468271011502362428041010a19fc1d4855d0126431c41a808d0e060cc2049cfdf0e8a07fa047c3010081023602082cf1e4a09c43148820811700fc10f4087807e1ca411d406da1e6010201fc15b008219fc87982ff059e0b4c145883104e2021401f807500c604b428d806d0a46320402291a103b601a43768344810b0b3c16984cd00c501fe16782d309a2018a01fc04105fe0b4c87980750aea0b3c80d82710ae215642a5800503823c6c030807f04d646847138a5512fe17dc06a8747107e07943a78085007e23742f482210b9a1ed4398823d041a086464e408583ca0804042820d0afe084c6494085810a0cdc4a84085846e052c64e8805191101fe02082ff059e01d480d8271008901d614a82fe80db010417f82cf05a6018c291867f1a6e0dac2428fb8807f00fc03688e30b5a01d4489403f807e01fc48a403f91c60214488800500da00fc23a85ad06ca008c489403f810a244403687ff121e1a0c47185ad1f5628d401f8912810b16e4471407f8b7e238a036c91700fe24440488085122a01b430685ab122502162de891680ff16dc48b407b915a0c1a027ca87009d003e33b800e80cf064c033403986360cba006c039001901e62af89f280ef197c0504073859e1fdc17840479f7213441274043851a122a011c0431aa2011c19d802280db01cc78d4043a0361804171401380f601e40368077156e010c009836480f301e403dcab90b822a7203cc06d115a45f451a8047156e01de2d68a9c80eb3814127406d953a16e455a40439aa21bec18b8047115a010a032c6812195011e171901a80271a0c34f82cf153a004c021cfab0d06218401fc5531aa2008c37d80070672120454d40138b5a2ada006c03f008e30b2002c0050a160014006807900da004c0188d4c802700140368507001a01e403d80430a8246b4286850900ee1ebc1b4801300ea019403f882e80cb0aec2e889a70cea0192040c13d052e07e203bc66f178e1902032c4bb134e17244c0806504d619042fb86b10d4a1fc4333864b0e6e295c76a8b2680eb003402180050a82004c06d40659302269c86c89628087001400685090a0e0da403d807700ea004c3238f6904d6406c6a8805300ca0d1c0e882d5087e010a036ccc500d901ee006800500f201ec80d8291044901ee03b807b0d0a24f203fced31a9901ee002800d002601fc2a080db00f501fe00280130a123da203dc00d0026001403c825709f214346018d4d180a200c00d844c80f31114809406d801a004c88040658fee00347748fb90d02135c4948e2d0552008a003d1930ae1001600287b700ca001c4008fb904721504323400780ca00143db8013061208e400381d70c8101960208005001a08e403b87b700261904003864703ae10246a8832900d9001e8a58f8b0ee10016002851100261edc03c8b60800b1edc3fb8541002601e42878065000a155c1b5807b0caa196c003856d076901ee00287f70f6e01e42ac8b4d0a261ebc032825b00ee01fc14a8210800b1edc3fb85110a261ebc00980790a1e15c42b78e9d000a190403b8bc7052a01fa002c57104ca46043f082950122001203cc68d1aa2154c80d800d00f234ec8be8b0a80f3014c2a98347202643f48bc832480cb01942fb85ba80cb17dc31f85f700ca01dc03c8e27084610ac7c8807b00fe14440098295203620cc121407f8a22150403f82fb092a125c4b485710522198203fc597144a278a03dc423008214c203cc7f70c7e29547138f8a80ef004c048406d936a27944e5824913a101962fb8640801b1094006850b0a2e210c00985ae801b109403287f7060e0032032c07700ea402480d9049084a004c03d8065011601b4785801f06820ffc83a83bf0a0e1434272805705de272408986ff14ea090c03c8a6680f701dc212801320360f841ff8f6880ef109400980770756141c3c0826b01220ad203bc4251e6e191a03ac5450c8e3d94772405f8ce636ea021c2bb00862dca009c0770f02004c03b8555084a37bc772401380ea155403b80131e6e03542b983410115004e03a8077084a15546f7827500ee10941f083b112ce453402f914b0c1e004a02fc07706721554212914d00bd01e65088b73001e2b7203ac78100ed017e02f807480ef3c6c81a8077229a191c215855500420d0c054407780ee02a466285552336357c70883b90a162af431f40778aaa177c83c8f1a80eb02c4546854880e70a248e740718ce6))) (q (q (ReplayFast.packedGroup 6 0x2d40eb8088802f005c00a8005085e04e48cb402380463ee480d85531dd2010c37d40258c820034337802500c62b8a012c641001a19bc00284cd0166443200fc005154240cc0f483631fda180409c8f68800f2b3400385bf15d500762a981d90b29001e0038ae90b5a2b32003c86d003a2b3400385b915cd001e1278ee90aa6406c0f58007051a022a00ec00d15da0124048401b9b2631442bd80851b31003651a82a70036007c2a0800c8037007400d8068803f007400d882e801b003414a800d059e0b3401387bb004a070400f801d0036060a013c025001a00740f34025801a0b3c166801d09ce13a4221888c803f010402b8024801b007c14d800d003a006c522802920764392006c01f053600ac00e801b148a12fc004800d116224fc58f915505822ccc017400d803a006c094801f097e3f7400681ed0056050c0d7816d180a04c401390ff0dc21be408280e51b5e36b41bc8c66804f030425f80090782009c15086f91c223b4417e86e10e2e2774041806713ad00ae00e801b005329142a084be804f0424082832b01ca36b200fd03b003e007400d807d11e601ac82a401f803a117c2ba801d0036403c522815d023e002445e8b3322da3fdc10b89dc803b0a0400e801f004e00a4177881f12e605747f78ef30d1e00aa014c027003e0a040298029022a3fbc342868f117900a600f802700a607bc1c982d1005200e414388bc8053007c166801d004e00b4098800908da2c0c7ad8ae2804f007c1668029003a0a047bb82bf0d0a0c64013801b006240d402e800913c600f45124031850200a48148f768053007400f812f01fe207c4b9805702ba46d477981b91115009e166812f050200243478553044a3ddc77480ff103e015c03b81b90379007e013801f00361a3c00e80290562431a014c5530d1e0a041128f7701f600a407f829c8053119c5064027803e1a3c00d828100f200a43db8031004e263a014c01f118a00d4004801d0562006c01984172192196c18e87450d1e44e42cb8617007600a427380450f0209ac02e82b4808b1d640ee813a80531a3c89c8d3b038200a201dc34b068a1394274804d0a0e089a01ac01f0036007415885970066134c31e80b28067007c462859a805b0a04158847d0539007e51a801e805300940f240279eee21a437b40258ca2010200ec025059e007402e87b7003600cc03c802d2036166c1018061004e01b42dc8964804f0a0434780090052009c231847f09c900a601482ca804f009c320863f1abe389c5e34033804a0b3c00f402d852a009600e8281001200943478f93058a07ec9248031207600b2018cf77053a01444348411006a154c16c402d83f61a3c00d8281007600b416c804f095e13940c6402d85721302012c01d00360a0401282c520320b04342802b212210fc076808d0a82139a015d0291179009681d810f004a3c0c004919115c50076004802b059a007434786850caa006c21f8025053605b40b891550a8e2c7a015c01d0d1e0b3416086850caa006c21f802d005e00ac0b6402f82ce151c40f8b1f212100b6166817100570a6c012c5711179007e02e8832803b2c441668281058e098c004924922aa05b408a80510dee042c7bb809a80370a04004801f062e1d0c00e802b00360b3458882c72492098c0de90fa803700ac00e801f062e1d0c1408009003600949248853006a01444cb82ab005346440224025803e0c5c00482810e8600740158029004a0dac00d82cb058a16248e081fd059e4284414802d0f6e073a016c31706d627ec026800704520d142ed83591c22025a014c3171fcd006e18b874306520a040048029003600b46f6914f1d7a3f6c74c80b9014e02dc08e82cb058a16242c882cf08a614ec21b8ab306960d1c25784e50352030c3c682af00ba286427e8ee1177500b618b8743050200240168025817204741b38024805b113c18b801b00521d0c140800906d61644165916d1fee022c022402b812a007a00ec01f062e0074015802f005a157c532903306d637947ea80a7039500b601783170e860a0401680310066124c33040339bda02dc09d4031862e1d0c1408009059a04cc6f6914f023a25e2016c02f0056007418b8743050200b40a180310c420d2c34b8119059e2ac2018c02d028600ac18b8281006200cc58d81c106d61eac1b44033862e43f43a1828100120b6c33080ed247a455408b4031810200b6015801d062e1d0c140803106d607ec16382cb005a0622018c02f0056007418b87430502002408e82cb16220b1401d81fb059e0db447990a300ae0d2a016c02f0056007418b874305020dac1b481fb162a116c163834b059e23cc46b8056803f01540198031050200b4190801f081a0c8c12e904680ab023c0048093023a0da4240836b00ea01541678281044a0b248c8809881271d0c140809304f2024c1b480b700ea0b3c166874309ca02744478bc321f1027603a82cd059e024c2728369015a0db47ed80550e860a04165859103f6194c19f8d5f0133190c2cd40938e860a04047848d09020b2c04c836b017207c2047c21500ab1d0c1408e991bca023c049805503fa48a424991790592156c17b826881330a04246848b0b1248a202ac0751d32379402a83f7011e024c1678281052a1edc72480bb026e48a42c780978c82166a049c08f1bca3a641408e1103fa) (ReplayFast.packedGroup 5 0x3417c82eb0245003e00a800e80230d7c0084025804a0042011c00d010d0086008802302d6009c0e0401f803e0082001c047000500160028002804f01cc001402580fe000a011cfb90005008634e8002803f1a0c001401d852a004200dc00300f60042007c00f19cd005e00182d3002300340018ee9010e006c66880170022394a00bc01b010e334400b8e551d3a007200bc0870036005c668401d8002396200dc00d00063ba4001801b000a09dc00d8b7915c5006e004801980160f12000c3970001005e1c28000802b01ac00040138b5a0002008c3910001003e25c800080070024008800d0006004c13690d9001d000e001895c8027000c4c84011800627a2007c00312d9002e2dc800080071704000c0030002002c69f800f049e2682005c001060e00043fb8003801a260400489a7002e258c33b82e7002a004400189a304e63d1c2fd800b0e962d442fb873d244a087474180128007000412780030e5a1d2c47183cd212d005e4b1801711c606c443d400380021b340028e0510aa000a00bc01100ca000200ac0110002005400b89a3000a012c4cf85e514c5005e2f789ea802b0044000868105ce19dc00a8165094200fc01b801c802b0004002804b0af100464d0800f800216944cf80050b4e268a000c00f01221bac00785bd134600340248000801f2844004800d16e62b74533826d001e057c2fb874b0e7a2a9437586d102fe08748e78b6c8007046c3d440018006216400040038002000c2aa8021011217dc0088015001e16ac2e08a0a802b00342d5896a8023002459280018006155401080890bee003490e80050012278c00080110b5a2dca008c00d000a2574002800904da1bfc02f40019e3600140068a5303e60a540004003800a02444f180030b5a2b72001c005001a002404889e30006487417c86ff002a00445648a8b06de290a00ac5f7075e18fc320805b003d0046359805f0fe209b439b817513ed00160028009001a008c00a8299004e468c3968fab093600941358017099a0044003811b061a239200bc017001a008c00480150532001401391a30e5a3eac012826b07f210a400c825b093622a4244860103d2487422b8667023600a488682970056006c02c8a4c8057242c48288f700e2241a00dc30d003629ea014c00508ae005c00680230012005414c842907f218040f4921d23461cb47d5848911520064886802504b60a5414b826b0052436450d81e48053115c08d8667001200a40158923124201c447c402b803608040f2402995b216b457e4017801a008c00480290c7e101c00b4029801a008c00483f9002d006e03782130036052c0a38d58804f)) (q (ReplayFast.packedGroup 2 0x5c007800100162282000c0090f32005c00f802900463de463d80010a7e1e7a009c00b0035004600980270012003400985c3003a00ac007c0050046005c00a800f004a004400588a118f500ae00b88ec8037006c4de40298036046a003c01b000d009e00d89be803f006c24d801f108d007613b8009003a) (ReplayFast.packedGroup 1 0x400e80050012003400c8005000e005c007800b123d0006008801d00420024006800300960bac00280130cce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28073 : (runProg 6 (evenMask 217) (s28073,get4 s28073 0) p28073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h111
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s28073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3998 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5247 u86 86) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6003 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,(R Z7524 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z247,(R Z4478 u100 100),Z247,Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5497,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2217,(R Z6787 u68 68),Z2217,Z2217⟩,(R u121 Z3046 121)⟩,⟨⟨Z436,(R Z4782 u86 86),Z436,Z436⟩,⟨(R Z1605 u93 93),(R Z5645 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2360 62),Z6884,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨Z638,(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),Z638,Z638⟩,⟨(R u52 Z1826 52),Z5719,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2625,Z7198,Z2625,Z2625⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4070 u14 14) u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R Z5270 u86 86),Z1032,Z1032⟩,⟨Z2059,(R Z6717 u68 68),Z2059,Z2059⟩,⟨Z2863,(R Z7593 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5527 u93 93) u100 100),Z1355,Z1355⟩,⟨Z2245,(R (R Z6808 u28 28) u68 68),Z2245,Z2245⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z509,(R Z4833 u96 96),Z509,Z509⟩,⟨(R u65 Z1700 65),(R Z5664 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2443 111),Z6904,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3503⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1874,Z5763,Z1874,Z1874⟩,⟨(R u52 Z2668 52),Z7273,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5310 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6740 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7669,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5580 u93 93),Z1388,Z1388⟩,⟨Z2261,(R (R Z6829 u28 28) u68 68),Z2261,Z2261⟩,Z3317⟩,⟨⟨Z545,Z4874,Z545,Z545⟩,⟨Z1757,(R Z5680 u100 100),Z1757,Z1757⟩,⟨(R u111 Z2485 111),(R Z6993 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3596⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5018 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7418,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5449 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z6760 u68 68),Z2162,Z2162⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7744 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,(R (R (R Z4738 u14 14) u78 78) u96 96),Z387,Z387⟩,⟨Z1555,(R Z5605 u96 96),Z1555,Z1555⟩,⟨(R Z2290 u100 100),(R Z6849 u68 68),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3375⟩,⟨⟨Z579,(R (R (R Z4953 u14 14) u78 78) u96 96),Z579,Z579⟩,⟨Z1791,(R Z5697 u100 100),Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z7084,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R (R Z5047 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5835,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),(R Z7491 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z971 20),(R (R Z5252 u86 86) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2030,(R Z6363 u28 28),Z2030,Z2030⟩,⟨Z2850,Z7557,Z2850,Z2850⟩⟩,⟨⟨(R Z271 u14 14),(R Z4486 u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1277 121),Z5506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2222 111),(R Z6793 u68 68),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4811,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5652 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u111 Z2429 111),Z6888,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3441⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4985 u14 14) u78 78) u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u52 Z1830 52),Z5739,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2655,Z7211,Z2655,Z2655⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4080 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5277 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,(R (R Z6721 u28 28) u68 68),Z2072,Z2072⟩,⟨Z2869,Z7612,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),Z4594,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5544 u93 93),Z1369,Z1369⟩,⟨Z2249,(R Z6812 u68 68),Z2249,Z2249⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z517,(R Z4841 u100 100),Z517,Z517⟩,⟨Z1712,(R Z5668 u100 100),Z1712,Z1712⟩,⟨(R u111 Z2449 111),Z6950,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3521⟩,⟨⟨(R u71 Z748 71),(R (R Z5002 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨(R u52 Z2674 52),Z7326,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4318 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5426 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6744 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2933 57),(R Z7693 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4692,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5586 u93 93),Z1392,Z1392⟩,⟨Z2267,(R Z6833 u68 68),Z2267,Z2267⟩,Z3328⟩,⟨⟨Z550,Z4887,Z550,Z550⟩,⟨(R Z1761 u100 100),(R Z5685 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7038,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3614⟩,⟨⟨Z811,(R (R Z5026 u14 14) u78 78),Z811,Z811⟩,⟨Z1930,Z5796,Z1930,Z1930⟩,⟨Z2735,Z7440,Z2735,Z2735⟩,Z3841⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4420 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1177,(R Z5453 u100 100),Z1177,Z1177⟩,⟨Z2177,(R Z6770 u68 68),Z2177,Z2177⟩,⟨Z3018,Z7769,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4743 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1564,(R Z5612 u96 96),Z1564,Z1564⟩,⟨(R Z2294 u100 100),(R Z6855 u68 68),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3382⟩,⟨⟨Z588,(R (R Z4959 u14 14) u78 78),Z588,Z588⟩,⟨(R Z1813 u100 100),(R Z5701 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2579,Z7100,Z2579,Z2579⟩,Z3663⟩,⟨⟨(R Z889 u26 26),(R (R Z5056 u14 14) u78 78),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),Z7500,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5256 u86 86) u100 100),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2042,Z6427,Z2042,Z2042⟩,⟨Z2854,Z7581,Z2854,Z2854⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4504 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5516 u93 93) u96 96),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u111 Z2228 111),(R Z6797 u68 68),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 Z480 90),(R Z4820 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u1 Z1663 1),(R Z5656 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2433 111),Z6892,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1834 52),Z5747,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2659,Z7218,Z2659,Z2659⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),(R Z5296 u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2079 u100 100),(R Z6725 u68 68),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2877,Z7622,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z328 71),Z4616,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z5564 u93 93),Z1375,Z1375⟩,⟨Z2253,(R Z6818 u68 68),Z2253,Z2253⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z525,(R Z4846 u100 100),Z525,Z525⟩,⟨Z1729,(R Z5672 u100 100),Z1729,Z1729⟩,⟨(R u111 Z2453 111),Z6965,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3534⟩,⟨⟨Z777,(R (R Z5007 u14 14) u78 78),Z777,Z777⟩,⟨Z1905,Z5773,Z1905,Z1905⟩,⟨(R u52 Z2678 52),Z7378,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5438 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6751 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z7729,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1430,(R (R Z5590 u96 96) u100 100),Z1430,Z1430⟩,⟨Z2274,(R (R Z6839 u28 28) u68 68),Z2274,Z2274⟩,Z3341⟩,⟨⟨Z557,(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96),Z557,Z557⟩,⟨Z1765,(R Z5689 u100 100),Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z7046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R (R Z5034 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1940,Z5809,Z1940,Z1940⟩,⟨Z2757,Z7453,Z2757,Z2757⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z5468,Z1197,Z1197⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6774 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7798,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4748 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1579,(R Z5623 u96 96),Z1579,Z1579⟩,⟨Z2320,(R Z6859 u68 68),Z2320,Z2320⟩,Z3388⟩,⟨⟨(R Z596 u68 68),(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨Z1817,(R Z5706 u100 100),Z1817,Z1817⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7130 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3675⟩,⟨⟨(R u20 Z921 20),(R Z5220 u86 86),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R Z7512 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5264 u86 86),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2052,(R Z6535 u28 28),Z2052,Z2052⟩,⟨Z2858,(R Z7589 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),(R (R Z5523 u93 93) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2239,(R Z6802 u68 68),Z2239,Z2239⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z488 u78 78),(R (R Z4826 u96 96) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5660 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2438 111),Z6896,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3472⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1838 52),Z5755,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2663 u116 116),Z7226,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4108 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R Z5304 u86 86),Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z6733 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,(R Z7646 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z5570 u93 93),Z1381,Z1381⟩,⟨Z2257,(R Z6822 u68 68),Z2257,Z2257⟩,Z3255⟩,⟨⟨Z540,Z4859,Z540,Z540⟩,⟨Z1744,(R Z5676 u100 100),Z1744,Z1744⟩,⟨(R (R Z2475 u47 47) u64 64),Z6978,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3579⟩,⟨⟨Z791,(R (R Z5013 u14 14) u78 78),Z791,Z791⟩,⟨Z1919,Z5784,Z1919,Z1919⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7407,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5445 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z6756 u68 68),Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z7736 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4724,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R (R Z5594 u96 96) u100 100),Z1464,Z1464⟩,⟨Z2281,(R (R Z6843 u28 28) u68 68),Z2281,Z2281⟩,Z3355⟩,⟨⟨Z573,(R (R (R Z4929 u14 14) u78 78) u86 86),Z573,Z573⟩,⟨Z1779,(R Z5693 u100 100),Z1779,Z1779⟩,⟨(R u121 Z2542 121),Z7069,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R Z5039 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,Z5821,Z1957,Z1957⟩,⟨(R (R Z2766 u118 118) u125 125),Z7464,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5487,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2209,(R (R Z6783 u28 28) u68 68),Z2209,Z2209⟩,⟨(R u57 Z3032 57),Z7823,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4771 u86 86) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5641 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6868 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4971 u14 14) u78 78) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u52 Z2618 52),Z7188,(R u52 Z2618 52),(R u52 Z2618 52)⟩,Z3691⟩,⟨⟨Z943,(R (R (R Z5235 u86 86) u96 96) u100 100),Z943,Z943⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5869,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2826,Z7516,Z2826,Z2826⟩,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z5248 u86 86) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6005 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2842,Z7535,Z2842,Z2842⟩⟩,⟨⟨(R Z268 u14 14),(R Z4480 u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5498,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2219,(R Z6788 u68 68),Z2219,Z2219⟩,(R u121 Z3047 121)⟩,⟨⟨Z440,(R Z4801 u100 100),Z440,Z440⟩,⟨Z1614,(R Z5646 u96 96),Z1614,Z1614⟩,⟨(R u62 Z2362 62),Z6885,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4981 u14 14) u78 78) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1827,Z5720,Z1827,Z1827⟩,⟨Z2632,Z7202,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4072 u14 14) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5271 u86 86),Z1038,Z1038⟩,⟨Z2064,(R Z6718 u68 68),Z2064,Z2064⟩,⟨Z2865,(R Z7596 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5529 u93 93) u100 100),Z1358,Z1358⟩,⟨Z2246,(R Z6809 u68 68),Z2246,Z2246⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z512,(R Z4837 u96 96),Z512,Z512⟩,⟨(R u65 Z1701 65),(R Z5665 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2444 111),Z6905,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5766,Z1879,Z1879⟩,⟨(R u52 Z2669 52),Z7309,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4244 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5312 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6741 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7689 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4676,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5582 u93 93),Z1389,Z1389⟩,⟨Z2262,(R Z6830 u68 68),Z2262,Z2262⟩,Z3319⟩,⟨⟨Z546,Z4881,Z546,Z546⟩,⟨Z1758,(R Z5681 u100 100),Z1758,Z1758⟩,⟨(R u111 Z2487 111),(R Z6994 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3610⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5019 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1925,Z5792,Z1925,Z1925⟩,⟨Z2719,Z7419,Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5450 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z6764 u68 68),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R Z5608 u96 96),Z1557,Z1557⟩,⟨Z2291,(R Z6850 u68 68),Z2291,Z2291⟩,Z3376⟩,⟨⟨Z582,(R (R (R Z4954 u14 14) u78 78) u100 100),Z582,Z582⟩,⟨Z1802,(R Z5698 u100 100),Z1802,Z1802⟩,⟨(R u121 Z2551 121),Z7091,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨Z859,(R (R Z5049 u14 14) u78 78),Z859,Z859⟩,⟨(R (R Z1975 u110 110) u118 118),Z5838,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z7494,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4014,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z973 20),(R (R Z5253 u86 86) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2032,(R Z6409 u28 28),Z2032,Z2032⟩,⟨Z2851,(R Z7568 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4488 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5508,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2223,(R Z6794 u68 68),Z2223,Z2223⟩,(R u121 Z3057 121)⟩,⟨⟨(R u90 Z469 90),Z4812,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5653 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u111 Z2430 111),Z6889,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3443⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4986 u14 14) u78 78) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1831,Z5740,Z1831,Z1831⟩,⟨Z2656,Z7215,Z2656,Z2656⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4084 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R Z5279 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,(R Z6722 u68 68),Z2076,Z2076⟩,⟨Z2874,Z7613,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z325 71),Z4596,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5549 u93 93),Z1372,Z1372⟩,⟨Z2250,(R Z6813 u68 68),Z2250,Z2250⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z518,(R Z4842 u100 100),Z518,Z518⟩,⟨Z1723,(R Z5669 u100 100),Z1723,Z1723⟩,⟨(R u111 Z2450 111),Z6954,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3522⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5004 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1898,Z5770,Z1898,Z1898⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7353 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4322 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5429 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6747 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2937 57),Z7700,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4696,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R (R Z5587 u96 96) u100 100),Z1393,Z1393⟩,⟨Z2269,(R Z6834 u68 68),Z2269,Z2269⟩,Z3333⟩,⟨⟨Z551,Z4896,Z551,Z551⟩,⟨(R Z1762 u100 100),(R Z5686 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2507,Z7039,Z2507,Z2507⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R (R Z5027 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z5799,Z1931,Z1931⟩,⟨Z2740,(R Z7445 u28 28),Z2740,Z2740⟩,Z3854⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4422 u96 96) u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1182,Z5459,Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6771 u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z7771,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4745 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,(R Z5614 u96 96),Z1566,Z1566⟩,⟨Z2295,(R Z6856 u68 68),Z2295,Z2295⟩,Z3384⟩,⟨⟨Z591,(R (R Z4961 u14 14) u78 78),Z591,Z591⟩,⟨(R Z1814 u100 100),(R Z5702 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2585,Z7101,Z2585,Z2585⟩,Z3665⟩,⟨⟨(R u90 Z899 90),(R (R Z5210 u86 86) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),Z5854,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),Z7503,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4030,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5258 u86 86),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2044,(R Z6493 u28 28),Z2044,Z2044⟩,⟨Z2855,Z7582,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z304 7),(R Z4508 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1322 90),(R (R Z5519 u93 93) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2230,(R Z6799 u68 68),Z2230,Z2230⟩,Z3069⟩,⟨⟨Z481,(R Z4821 u93 93),Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z5657 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2434 111),Z6893,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3469⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1835 52),Z5748,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2660 u116 116),Z7220,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4102 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z5299 u86 86),Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R Z6726 u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,Z7634,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),Z4646,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R Z5565 u93 93),Z1376,Z1376⟩,⟨Z2254,(R (R Z6819 u28 28) u68 68),Z2254,Z2254⟩,(R Z3233 u64 64)⟩,⟨⟨Z529,(R Z4847 u100 100),Z529,Z529⟩,⟨Z1734,(R Z5673 u100 100),Z1734,Z1734⟩,⟨Z2454,Z6966,Z2454,Z2454⟩,Z3572⟩,⟨⟨(R Z779 u14 14),(R (R Z5008 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1909,Z5774,Z1909,Z1909⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7398,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5441 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6753 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7733 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4708,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1436 90),(R (R Z5591 u96 96) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2275,(R (R Z6840 u28 28) u68 68),Z2275,Z2275⟩,Z3351⟩,⟨⟨Z559,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),Z559,Z559⟩,⟨Z1767,(R Z5690 u100 100),Z1767,Z1767⟩,⟨(R u121 Z2535 121),Z7048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u65 Z843 65),(R (R Z5036 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1945,Z5814,Z1945,Z1945⟩,⟨Z2758,Z7455,Z2758,Z2758⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1200 20),Z5471,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6779 u68 68),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z7799,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1597,(R Z5630 u96 96),Z1597,Z1597⟩,⟨(R u111 Z2332 111),(R Z6863 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3390⟩,⟨⟨(R Z597 u68 68),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨Z1819,(R Z5707 u100 100),Z1819,Z1819⟩,⟨(R (R Z2611 u118 118) u122 122),Z7137,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3677⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z7513,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4056 u14 14) u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5265 u86 86),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2053,(R Z6713 u68 68),Z2053,Z2053⟩,⟨Z2859,(R Z7590 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z316 7),Z4556,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5524 u93 93) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2242,(R Z6805 u68 68),Z2242,Z2242⟩,Z3107⟩,⟨⟨Z493,(R Z4828 u96 96),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5661 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2439 111),Z6897,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3495⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1840,Z5757,Z1840,Z1840⟩,⟨(R Z2664 u116 116),Z7227,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4114 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5305 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6735 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z2897 52),(R Z7648 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4662,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,(R Z5572 u93 93),Z1384,Z1384⟩,⟨Z2258,(R Z6823 u68 68),Z2258,Z2258⟩,(R u111 Z3256 111)⟩,⟨⟨Z541,Z4861,Z541,Z541⟩,⟨Z1746,(R Z5677 u100 100),Z1746,Z1746⟩,⟨(R (R Z2477 u47 47) u64 64),Z6983,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z802,(R (R Z5014 u14 14) u78 78),Z802,Z802⟩,⟨Z1920,Z5786,Z1920,Z1920⟩,⟨(R u52 Z2683 52),Z7412,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z6757 u68 68),Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R Z7737 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4732,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),(R (R Z5595 u96 96) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2284,(R (R Z6844 u28 28) u68 68),Z2284,Z2284⟩,Z3359⟩,⟨⟨Z575,(R (R (R Z4930 u14 14) u78 78) u86 86),Z575,Z575⟩,⟨Z1787,(R Z5694 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z7071,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R (R Z5040 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z5822,Z1963,Z1963⟩,⟨(R (R Z2767 u118 118) u125 125),Z7469,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5489,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2210 u47 47),(R Z6784 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3033 57),Z7845,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4772 u86 86) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5642 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u62 Z2351 62),(R Z6869 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3417⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4972 u14 14) u78 78) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1823,Z5713,Z1823,Z1823⟩,⟨(R u52 Z2619 52),Z7189,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3692⟩,⟨⟨Z958,(R (R Z5236 u86 86) u96 96),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5969 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z7518,Z2827,Z2827⟩,(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4004 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5249 u86 86) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6007 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7547,Z2848,Z2848⟩⟩,⟨⟨(R Z269 u14 14),(R Z4482 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5501,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2220 111),(R Z6789 u68 68),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4808,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5648 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),Z6886,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3428⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4983 u14 14) u78 78) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u52 Z1828 52),Z5723,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2651,Z7203,Z2651,Z2651⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4074 u14 14) u78 78) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5273 u86 86),Z1046,Z1046⟩,⟨Z2070,(R Z6719 u68 68),Z2070,Z2070⟩,⟨Z2866,Z7598,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R Z5530 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R Z6810 u68 68),Z2247,Z2247⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z514,(R Z4839 u100 100),Z514,Z514⟩,⟨(R u65 Z1703 65),(R Z5666 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2446 111),Z6906,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3517⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z5767,Z1893,Z1893⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7316,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4248 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z6742 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7690 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4684,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z5583 u93 93),Z1390,Z1390⟩,⟨Z2264,(R Z6831 u68 68),Z2264,Z2264⟩,Z3321⟩,⟨⟨Z547,Z4883,Z547,Z547⟩,⟨(R Z1759 u100 100),(R Z5682 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u111 Z2489 111),Z7018,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3611⟩,⟨⟨(R Z809 u96 96),(R (R Z5020 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1927,Z5794,Z1927,Z1927⟩,⟨Z2722,Z7428,Z2722,Z2722⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5451 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,(R Z6766 u68 68),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4741 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,(R Z5610 u96 96),Z1558,Z1558⟩,⟨(R Z2292 u100 100),(R Z6851 u68 68),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3378⟩,⟨⟨Z584,(R (R Z4955 u14 14) u78 78),Z584,Z584⟩,⟨Z1805,(R Z5699 u100 100),Z1805,Z1805⟩,⟨Z2556,(R Z7097 u28 28),Z2556,Z2556⟩,Z3654⟩,⟨⟨Z864,(R (R Z5052 u14 14) u78 78),Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),Z5848,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2777 62),Z7495,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4016,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5254 u86 86) u100 100),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2035,(R Z6411 u28 28),Z2035,Z2035⟩,⟨Z2852,Z7572,Z2852,Z2852⟩⟩,⟨⟨(R Z295 u78 78),(R Z4494 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1316 90),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2224,(R Z6795 u68 68),Z2224,Z2224⟩,(R u121 Z3058 121)⟩,⟨⟨Z470,(R (R Z4814 u93 93) u100 100),Z470,Z470⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5654 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2431 111),Z6890,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3445⟩,⟨⟨Z705,(R (R (R Z4987 u14 14) u78 78) u96 96),Z705,Z705⟩,⟨(R u52 Z1832 52),Z5741,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2657,Z7216,Z2657,Z2657⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4092 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5283 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R Z6723 u68 68),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2875,Z7618,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z326 71),Z4600,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z5551 u93 93),Z1373,Z1373⟩,⟨Z2251,(R Z6814 u68 68),Z2251,Z2251⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z519,(R Z4843 u100 100),Z519,Z519⟩,⟨Z1724,(R Z5670 u100 100),Z1724,Z1724⟩,⟨(R u111 Z2451 111),Z6955,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3524⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5005 u14 14) u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1902,Z5771,Z1902,Z1902⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7354 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6749 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z7714,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4700,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1423 90),(R (R Z5588 u96 96) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2271,(R Z6835 u68 68),Z2271,Z2271⟩,Z3337⟩,⟨⟨Z553,Z4899,Z553,Z553⟩,⟨Z1763,(R Z5687 u100 100),Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z7042,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R u1 Z817 1),(R (R Z5029 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1934,Z5800,Z1934,Z1934⟩,⟨Z2741,(R Z7446 u28 28),Z2741,Z2741⟩,Z3858⟩⟩,⟨⟨⟨Z163,(R Z4432 u96 96),Z163,Z163⟩,⟨(R u20 Z1193 20),Z5462,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6772 u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4746 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1574,(R Z5615 u96 96),Z1574,Z1574⟩,⟨Z2304,(R Z6857 u68 68),Z2304,Z2304⟩,Z3385⟩,⟨⟨(R Z593 u68 68),(R (R Z4964 u14 14) u78 78),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R Z1815 u100 100),(R Z5703 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2596,Z7112,Z2596,Z2596⟩,Z3668⟩,⟨⟨(R u90 Z910 90),(R Z5211 u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2786 62),Z7506,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z5262 u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2047,(R Z6495 u28 28),Z2047,Z2047⟩,⟨Z2856,Z7584,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z305 7),(R Z4510 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5521 u93 93) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u111 Z2232 111),(R Z6800 u68 68),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3071⟩,⟨⟨(R u90 Z482 90),(R Z4823 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u1 Z1672 1),(R Z5658 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2435 111),Z6894,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5750,Z1836,Z1836⟩,⟨(R Z2661 u116 116),Z7221,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4103 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5300 u86 86),Z1079,Z1079⟩,⟨(R Z2082 u100 100),(R Z6727 u68 68),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u52 Z2884 52),Z7639,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4648,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,(R Z5566 u93 93),Z1378,Z1378⟩,⟨Z2255,(R Z6820 u68 68),Z2255,Z2255⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z535,(R Z4848 u100 100),Z535,Z535⟩,⟨Z1735,(R Z5674 u100 100),Z1735,Z1735⟩,⟨Z2469,Z6973,Z2469,Z2469⟩,Z3574⟩,⟨⟨(R Z780 u14 14),(R (R Z5010 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1911,Z5777,Z1911,Z1911⟩,⟨(R u52 Z2680 52),Z7403,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3809⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4356,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1158 71),(R Z5443 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R (R Z6754 u28 28) u68 68),Z2131,Z2131⟩,⟨(R u121 Z2955 121),(R Z7734 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4712,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5592 u96 96) u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2278,(R (R Z6841 u28 28) u68 68),Z2278,Z2278⟩,Z3352⟩,⟨⟨Z561,(R (R (R Z4926 u14 14) u78 78) u86 86),Z561,Z561⟩,⟨Z1770,(R Z5691 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2538 121),Z7049,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R (R Z5037 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z5818,Z1951,Z1951⟩,⟨Z2761,Z7456,Z2761,Z2761⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5476,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2189,(R Z6780 u68 68),Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7808,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,(R Z5636 u96 96),Z1598,Z1598⟩,⟨(R u111 Z2334 111),(R Z6864 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3412⟩,⟨⟨(R Z598 u68 68),(R (R (R Z4968 u14 14) u78 78) u93 93),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨Z1820,Z5710,Z1820,Z1820⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7153,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3689⟩,⟨⟨Z928,(R (R Z5232 u86 86) u93 93),Z928,Z928⟩,⟨(R u71 Z2007 71),Z5864,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z7514,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4064 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5266 u86 86),Z1023,Z1023⟩,⟨Z2055,(R Z6715 u68 68),Z2055,Z2055⟩,⟨Z2860,(R Z7591 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5525 u93 93) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2243,(R Z6806 u68 68),Z2243,Z2243⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z500,(R Z4829 u96 96),Z500,Z500⟩,⟨(R u65 Z1695 65),(R Z5662 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2440 111),Z6900,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨Z2665,Z7232,Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4116 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5307 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6737 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z7656,Z2914,Z2914⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1386,(R Z5575 u93 93),Z1386,Z1386⟩,⟨Z2259,(R Z6824 u68 68),Z2259,Z2259⟩,(R u111 Z3257 111)⟩,⟨⟨Z543,Z4866,Z543,Z543⟩,⟨Z1755,(R Z5678 u100 100),Z1755,Z1755⟩,⟨(R (R Z2479 u47 47) u64 64),Z6988,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3591⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5015 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1921,Z5788,Z1921,Z1921⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7413 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4372 u93 93) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5447 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R Z6758 u68 68),Z2159,Z2159⟩,⟨(R u121 Z2962 121),(R Z7741 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R (R Z5596 u96 96) u100 100),Z1553,Z1553⟩,⟨Z2287,(R (R Z6847 u28 28) u68 68),Z2287,Z2287⟩,Z3372⟩,⟨⟨Z576,(R (R (R Z4935 u14 14) u78 78) u86 86),Z576,Z576⟩,⟨Z1788,(R Z5695 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R Z7072 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R (R Z5041 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5827,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7470,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5492,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2212 u47 47),(R Z6785 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),(R Z4773 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5643 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),(R Z6873 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3422⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4977 u14 14) u78 78) u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u52 Z1824 52),Z5715,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2620 52),Z7191,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3696⟩,⟨⟨Z961,(R (R Z5244 u86 86) u96 96),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5971 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,Z7521,Z2832,Z2832⟩,(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4006,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5251 u86 86) u100 100),Z969,Z969⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6217,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z2849,Z7548,Z2849,Z2849⟩⟩,⟨⟨Z270,(R Z4484 u100 100),Z270,Z270⟩,⟨(R u121 Z1276 121),Z5502,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2221 111),(R Z6792 u68 68),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z462 u14 14),Z4809,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5650 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2428 111),Z6887,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3430⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1829,Z5738,Z1829,Z1829⟩,⟨Z2652,Z7204,Z2652,Z2652⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5275 u86 86),Z1049,Z1049⟩,⟨Z2071,(R Z6720 u68 68),Z2071,Z2071⟩,⟨Z2868,Z7599,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),Z4592,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5531 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R Z6811 u68 68),Z2248,Z2248⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z515,(R Z4840 u100 100),Z515,Z515⟩,⟨(R u65 Z1704 65),(R Z5667 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2448 111),Z6948,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3519⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z7322 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4316 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6743 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7691 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z5584 u93 93),Z1391,Z1391⟩,⟨Z2266,(R Z6832 u68 68),Z2266,Z2266⟩,Z3326⟩,⟨⟨Z548,Z4885,Z548,Z548⟩,⟨(R Z1760 u100 100),(R Z5684 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2498,Z7027,Z2498,Z2498⟩,Z3613⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5021 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1928,Z5795,Z1928,Z1928⟩,⟨Z2726,Z7430,Z2726,Z2726⟩,Z3840⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4416 u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1175 71),(R Z5452 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z6769 u28 28) u68 68),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4742 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1560,(R Z5611 u96 96),Z1560,Z1560⟩,⟨(R Z2293 u100 100),(R Z6852 u68 68),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3380⟩,⟨⟨Z585,(R (R Z4956 u14 14) u78 78),Z585,Z585⟩,⟨Z1808,(R Z5700 u100 100),Z1808,Z1808⟩,⟨Z2560,Z7098,Z2560,Z2560⟩,Z3661⟩,⟨⟨(R u20 Z877 20),(R (R Z5054 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨(R u62 Z2780 62),Z7497,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R (R Z5255 u86 86) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2041,Z6425,Z2041,Z2041⟩,⟨Z2853,(R Z7578 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4496 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1317 90),(R (R Z5515 u93 93) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2226 111),(R (R Z6796 u28 28) u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z476 90),(R Z4817 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z5655 u100 100),Z1659,Z1659⟩,⟨(R u111 Z2432 111),(R Z6891 u28 28),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3446⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4988 u14 14) u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,Z5745,Z1833,Z1833⟩,⟨Z2658,(R Z7217 u28 28),Z2658,Z2658⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5290 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),(R Z6724 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2876,Z7619,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z327 71),Z4614,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z5562 u93 93),Z1374,Z1374⟩,⟨Z2252,(R Z6817 u68 68),Z2252,Z2252⟩,Z3211⟩,⟨⟨Z522,(R Z4844 u100 100),Z522,Z522⟩,⟨Z1726,(R Z5671 u100 100),Z1726,Z1726⟩,⟨(R u111 Z2452 111),(R Z6961 u28 28),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3531⟩,⟨⟨Z758,(R (R Z5006 u14 14) u78 78),Z758,Z758⟩,⟨Z1903,Z5772,Z1903,Z1903⟩,⟨(R u52 Z2677 52),(R Z7355 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4348,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5437 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z6750 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z7723,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),(R (R Z5589 u96 96) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2272,(R Z6838 u68 68),Z2272,Z2272⟩,Z3339⟩,⟨⟨Z555,Z4901,Z555,Z555⟩,⟨(R Z1764 u100 100),(R Z5688 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2512 57),(R Z7043 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3618⟩,⟨⟨(R u1 Z823 1),(R (R Z5031 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨Z2744,(R Z7449 u28 28),Z2744,Z2744⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4434 u96 96),Z194,Z194⟩,⟨(R u20 Z1195 20),Z5466,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2186 u122 122),(R Z6773 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3021 57),Z7777,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4747 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1578,(R Z5617 u96 96),Z1578,Z1578⟩,⟨(R Z2316 u47 47),(R Z6858 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3386⟩,⟨⟨(R Z594 u68 68),(R (R Z4965 u14 14) u78 78),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R Z1816 u100 100),(R Z5705 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7129 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3670⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5219 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1990 7),Z5857,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),Z7508,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5263 u86 86),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2048,Z6513,Z2048,Z2048⟩,⟨Z2857,(R Z7588 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),Z4526,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5522 u93 93) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u111 Z2233 111),(R Z6801 u68 68),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u52 Z3079 52)⟩,⟨⟨(R u90 Z486 90),(R Z4824 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1689 65),(R Z5659 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2437 111),Z6895,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1837 52),Z5754,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2662 u116 116),Z7223,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4104 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5301 u86 86),Z1082,Z1082⟩,⟨Z2083,(R Z6731 u68 68),Z2083,Z2083⟩,⟨(R u52 Z2885 52),(R Z7643 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4650,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R Z5567 u93 93),Z1379,Z1379⟩,⟨Z2256,(R Z6821 u68 68),Z2256,Z2256⟩,(R u111 Z3254 111)⟩,⟨⟨Z538,Z4857,Z538,Z538⟩,⟨Z1743,(R Z5675 u100 100),Z1743,Z1743⟩,⟨Z2472,Z6976,Z2472,Z2472⟩,Z3575⟩,⟨⟨Z783,(R (R Z5012 u14 14) u78 78),Z783,Z783⟩,⟨Z1914,Z5781,Z1914,Z1914⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7404,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3821⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5444 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6755 u68 68),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z7735 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4716,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R Z5593 u96 96) u100 100),Z1461,Z1461⟩,⟨Z2280,(R (R Z6842 u28 28) u68 68),Z2280,Z2280⟩,Z3353⟩,⟨⟨Z564,(R (R (R Z4927 u14 14) u78 78) u86 86),Z564,Z564⟩,⟨Z1773,(R Z5692 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z7068,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u65 Z847 65),(R (R Z5038 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z5820,Z1954,Z1954⟩,⟨Z2764,Z7457,Z2764,Z2764⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4452 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5479,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2198,(R Z6782 u68 68),Z2198,Z2198⟩,⟨(R u57 Z3031 57),Z7822,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4769 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5640 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u111 Z2336 111),(R Z6865 u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3413⟩,⟨⟨Z599,(R (R (R Z4969 u14 14) u78 78) u93 93),Z599,Z599⟩,⟨(R u52 Z1821 52),Z5711,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2613,Z7154,Z2613,Z2613⟩,Z3690⟩,⟨⟨Z932,(R (R Z5233 u86 86) u93 93),Z932,Z932⟩,⟨(R u71 Z2010 71),Z5866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4068 u14 14) u78 78) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5267 u86 86),Z1025,Z1025⟩,⟨Z2058,(R Z6716 u68 68),Z2058,Z2058⟩,⟨Z2862,(R Z7592 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z318 71),Z4570,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5526 u93 93) u100 100),Z1341,Z1341⟩,⟨Z2244,(R Z6807 u68 68),Z2244,Z2244⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z503,(R Z4832 u96 96),Z503,Z503⟩,⟨(R u65 Z1698 65),(R Z5663 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2441 111),Z6903,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨(R u52 Z2667 52),(R Z7253 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4196 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5308 u86 86),Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7668,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z5576 u93 93),Z1387,Z1387⟩,⟨Z2260,(R Z6825 u68 68),Z2260,Z2260⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z544,Z4869,Z544,Z544⟩,⟨Z1756,(R Z5679 u100 100),Z1756,Z1756⟩,⟨(R Z2480 u64 64),(R Z6992 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3594⟩,⟨⟨(R Z806 u78 78),(R (R Z5016 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1923,Z5790,Z1923,Z1923⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7417,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4376 u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5448 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,(R Z6759 u68 68),Z2160,Z2160⟩,⟨(R u121 Z2963 121),(R Z7743 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4736 u14 14) u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1554,(R (R Z5597 u96 96) u100 100),Z1554,Z1554⟩,⟨(R Z2289 u100 100),(R Z6848 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3373⟩,⟨⟨Z578,(R (R (R Z4952 u14 14) u78 78) u93 93),Z578,Z578⟩,⟨Z1790,(R Z5696 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z7078,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R (R Z5045 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),Z5831,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7490,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4476 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2216 111),(R Z6786 u68 68),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z431 65),(R Z4775 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u96 96),(R Z5644 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 Z2356 62),(R Z6874 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3424⟩,⟨⟨Z625,(R (R (R Z4978 u14 14) u78 78) u93 93),Z625,Z625⟩,⟨Z1825,Z5718,Z1825,Z1825⟩,⟨(R u52 Z2623 52),(R Z7192 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3707⟩,⟨⟨(R Z964 u84 84),(R (R Z5245 u86 86) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6001 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2836,(R Z7523 u28 28),Z2836,Z2836⟩,(R Z3996 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28073 ok28073)
