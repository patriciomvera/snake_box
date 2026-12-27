import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s19711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529178191163850776) (lf 57349) (lf 57349)) (node (lf 3288719403) (lf 1117002666804412488) (lf 3288719403) (lf 3288719403)) (lf 1761367) (lf 3449251)) (node (node (lf 1433759) (lf 119852807913500) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629402) (lf 84672327663636) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1843407) (lf 3506485)) (node (node (lf 1253401) (lf 8412724198492798189612) (lf 1253401) (lf 1253401)) (lf 46734143692867) (lf 2040049) (lf 3539307)) (node (node (lf 123705863954585) (lf 8412679167994082541622) (lf 123705863954585) (lf 123705863954585)) (lf 14027366541) (lf 2023669) (lf 963853888912588824))) (node (node (node (lf 1597603) (lf 864790088797028380) (lf 1597603) (lf 1597603)) (node (lf 62126769446929) (lf 1117010363385823316) (lf 62126769446929) (lf 62126769446929)) (lf 66526426882133) (lf 3326223)) (node (node (lf 14027071633) (lf 1053962166686400540) (lf 14027071633) (lf 14027071633)) (node (lf 864795044787683500) (lf 11408850980) (lf 864795044787683500) (lf 864795044787683500)) (lf 123709622460577) (lf 3522881)) (node (node (lf 14563942553) (lf 8265006135112823734324) (lf 14563942553) (lf 14563942553)) (lf 56630687948871) (lf 16175177963) (lf 3424633)) (node (node (lf 29140078338083) (lf 8043645209526441345082) (lf 29140078338083) (lf 29140078338083)) (lf 16040730831) (lf 8121147479) (lf 7896017195049270280216))) (node (node (node (lf 581639) (lf 981884780365135900) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 1080990361923141716) (lf 12550856883) (lf 12550856883)) (lf 66526963769369) (lf 3178785)) (node (node (lf 29138736029715) (lf 8486313016404165951532) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953575583) (lf 8781541985277836836906) (lf 12953575583) (lf 12953575583)) (lf 15772475619) (lf 3195211)) (node (node (lf 15944730714125) (lf 8265105214304626065460) (lf 15944730714125) (lf 15944730714125)) (lf 13490512069) (lf 61030076833871) (lf 123154631229468)) (node (node (lf 90067113590792198824411146) (lf 8486511182484352008250) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16174948559) (lf 25233924214) (lf 7896044216647034552344))) (node (node (node (lf 80999653353768227677749252) (lf 105558753935388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307680279) (lf 8486529214475047567450) (lf 34638307680279) (lf 34638307680279)) (lf 50033349713947) (lf 3260715)) (node (node (lf 98966046916740) (lf 981879282807242796) (lf 98966046916740) (lf 98966046916740)) (lf 140750441922720) (lf 13208400242012121219110) (lf 3318163)) (node (node (lf 10671579287) (lf 8412580088802280210486) (lf 10671579287) (lf 10671579287)) (lf 12175256455500754599946) (lf 1974385) (lf 123151745449991)) (node (node (lf 8633913991695749628042) (lf 8855401031261475225664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6107586627) (lf 2105569) (lf 1008889885857841176)))) (node (node (node (node (lf 155659) (lf 837764092583575580) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 8855401035659521736776) (lf 3154468903) (lf 3154468903)) (lf 12618104419557713788950) (lf 3383707)) (node (node (lf 1187857) (lf 128649974677532) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 118757188632596) (lf 105015911211163) (lf 105015911211163)) (lf 1794207) (lf 3522871)) (node (node (lf 48930482233365) (lf 8043600170231632674868) (lf 48930482233365) (lf 48930482233365)) (lf 55530236715013) (lf 1925227) (lf 3408241)) (node (node (lf 123708011454609) (lf 8265123229802647207990) (lf 123708011454609) (lf 123708011454609)) (lf 129756332376204) (lf 2023651) (lf 1035911484024258584))) (node (node (node (lf 4630618117) (lf 981883680853491740) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1053962166686400596) (lf 1466419) (lf 1466419)) (lf 53332287348761) (lf 3293461)) (node (node (lf 1812127763) (lf 1035951066443415580) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 11408850982) (lf 35738356244511) (lf 35738356244511)) (lf 6913040483) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 900818887158333492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 113812943986883) (lf 16175177957) (lf 3539321)) (node (node (lf 55528894341157) (lf 1008908577555513402) (lf 55528894341157) (lf 55528894341157)) (lf 1695943) (lf 7986667575) (lf 8486313005409049673752))) (node (node (node (lf 13490135185) (lf 1053942375476805660) (lf 13490135185) (lf 13490135185)) (node (lf 12550824083) (lf 1117024657037197396) (lf 12550824083) (lf 12550824083)) (lf 123709622395033) (lf 3178789)) (node (node (lf 46731190542357) (lf 8043600165833586163756) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 118760007204926) (lf 12819292335) (lf 12819292335)) (lf 15772442787) (lf 3211601)) (node (node (lf 1946329101) (lf 8486484157588052852788) (lf 1946329101) (lf 1946329101)) (lf 14564270279) (lf 16175194347) (lf 100061195714567)) (node (node (lf 102816082665643) (lf 963875879145603136) (lf 102816082665643) (lf 102816082665643)) (lf 16175079633) (lf 2105581) (lf 7896071238244798824472))) (node (node (node (lf 11610988677) (lf 1026926274868150300) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 9150666047623862812768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 794715) (lf 3440941)) (node (node (lf 47832447000599) (lf 1053936877918912556) (lf 47832447000599) (lf 47832447000599)) (lf 5033730115) (lf 16040911047) (lf 3424613)) (node (node (lf 1302679) (lf 8486403093894271664182) (lf 1302679) (lf 1302679)) (lf 15772278987) (lf 1657386792661942320) (lf 131948912214027)) (node (node (lf 26941055082509) (lf 8634058116775067467840) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 17249018049) (lf 1080947480969510936)))) (node (node (node (node (lf 1138821) (lf 981879282806915100) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 8855446071655795523656) (lf 7449468967) (lf 7449468967)) (lf 14564384919) (lf 3260685)) (node (node (lf 3288604689) (lf 1008923970718318620) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844155546) (lf 87971265249306) (lf 855787295844155546) (lf 855787295844155546)) (lf 1843297) (lf 3473723)) (node (node (lf 1261056276323049492) (lf 837768492375031860) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 11953940565910645915652) (lf 1630361895557480490) (lf 3539313)) (node (node (lf 1335331) (lf 8855419040162426601526) (lf 1335331) (lf 1335331)) (lf 5436465223) (lf 1859763) (lf 6641602569237720039448))) (node (node (node (lf 1155205) (lf 1053941275965161500) (lf 1155205) (lf 1155205)) (node (lf 3557187603) (lf 1035951066443415636) (lf 3557187603) (lf 3557187603)) (lf 53332287332425) (lf 3277079)) (node (node (lf 14161191059) (lf 1053967664244621340) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 13288128550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6913024067) (lf 3162439)) (node (node (lf 120409073868947) (lf 981883680853753908) (lf 120409073868947) (lf 120409073868947)) (lf 1035945575865450695) (lf 15906676909) (lf 3383707)) (node (node (lf 10773348927599370608674) (lf 1080966172667183162) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 62127843434569) (lf 2023655) (lf 819738700702728216))) (node (node (node (lf 221195) (lf 102260219002908) (lf 221195) (lf 221195)) (node (lf 169328347856916) (lf 8855446079352376918102) (lf 169328347856916) (lf 169328347856916)) (lf 1117015867454570648) (lf 3309861)) (node (node (lf 83418980732527781374738436) (lf 837764094328520748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356162593) (lf 118761215164496) (lf 35738356162593) (lf 35738356162593)) (lf 195719848542244) (lf 3277139)) (node (node (lf 4228128799) (lf 9150620987438333214772) (lf 4228128799) (lf 4228128799)) (lf 14564270277) (lf 16040943847) (lf 900825483422728199)) (node (node (lf 129205167038635) (lf 1035933474257272896) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353681) (lf 140753864851644) (lf 8855301930079440338968))) (node (node (node (lf 647199) (lf 109956800512028) (lf 647199) (lf 647199)) (node (lf 135252682399922) (lf 16443441240) (lf 135252682399922) (lf 135252682399922)) (lf 794653) (lf 3211569)) (node (node (lf 100615582834835) (lf 8265105209906579554348) (lf 100615582834835) (lf 100615582834835)) (lf 13624713411) (lf 1892581) (lf 3359079)) (node (node (lf 53330676293663) (lf 1008906378532257846) (lf 53330676293663) (lf 53330676293663)) (lf 129207314800843) (lf 17248952529) (lf 1008926172627337306)) (node (node (lf 103915460059277) (lf 9150593972437638709312) (lf 103915460059277) (lf 103915460059277)) (lf 5704933445) (lf 3162371) (lf 8486466127796380549144)))) (node (node (node (node (lf 1204363) (lf 1053936877918584860) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 1026938369496236116) (lf 16040583343) (lf 16040583343)) (lf 9076770979996205891734) (lf 3211535)) (node (node (lf 10805715085) (lf 1080981565829988380) (lf 10805715085) (lf 10805715085)) (node (lf 12685107373) (lf 10737729568) (lf 12685107373) (lf 12685107373)) (lf 53332287299617) (lf 3375425)) (node (node (lf 119307817394327) (lf 7379562419573154644020) (lf 119307817394327) (lf 119307817394327)) (lf 13490495621) (lf 1071986469458690218) (lf 3506547)) (node (node (lf 3422904355) (lf 8634103147273783115830) (lf 3422904355) (lf 3422904355)) (lf 7449731143) (lf 2007269) (lf 9150359763266782461976))) (node (node (node (lf 13221601413) (lf 864791188308672540) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 1035953265466703956) (lf 12282405043) (lf 12282405043)) (lf 48933972287513) (lf 3195163)) (node (node (lf 12013756563) (lf 1080992560946429980) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405495) (lf 15972810790) (lf 106115691405495) (lf 106115691405495)) (lf 15504023779) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 1053941275965423668) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48933703852103) (lf 62129856929871) (lf 5637373963)) (node (node (lf 10846928735012479320070) (lf 8412697184591615311930) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12396716473473078771728) (lf 16577781943) (lf 8486322012608304431128))) (node (node (node (lf 1269899) (lf 1026922976333217820) (lf 1269899) (lf 1269899)) (node (lf 1098981675319574676) (lf 8486511200076538052698) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1794139) (lf 3309863)) (node (node (lf 99516071190661) (lf 900814489111822380) (lf 99516071190661) (lf 99516071190661)) (lf 106115691421857) (lf 1099008066820260036) (lf 3539285)) (node (node (lf 10805829787) (lf 7379562420672666271798) (lf 10805829787) (lf 10805829787)) (lf 14564335817) (lf 16040943791) (lf 109956800512007)) (node (node (lf 6862972516324592599178) (lf 8043744292016778559552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6107603027) (lf 1958079) (lf 8265042148516679974936))) (node (node (node (lf 1433745) (lf 1035937872303685660) (lf 1433745) (lf 1433745)) (node (lf 1107989974220161174) (lf 9395552268) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101288655) (lf 3375413)) (node (node (lf 963857191877664914) (lf 8486484153190006341676) (lf 963857191877664914) (lf 963857191877664914)) (lf 14161600707) (lf 16712081637) (lf 3359083)) (node (node (lf 87045020344130017658339344) (lf 1080963973643927606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 15906513099) (lf 811091) (lf 810731499300290584)) (node (node (lf 1062952877763674252) (lf 981894675970031688) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973385237) (lf 3293443) (lf 8412697165899917639704))))) (node (node (node (node (node (lf 286725) (lf 9150620972045170425880) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 8043744296414825070664) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 3482023)) (node (node (lf 1695903) (lf 123151745450012) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 87970862596116) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843359) (lf 3522869)) (node (node (lf 18143619768341) (lf 8486511174787770613804) (lf 18143619768341) (lf 18143619768341)) (lf 55530236715075) (lf 1974473) (lf 3285391)) (node (node (lf 106113677861009) (lf 8486466144289054965814) (lf 106113677861009) (lf 106113677861009)) (lf 15906513037) (lf 2007267) (lf 981868287690506264))) (node (node (node (lf 873787397950750852) (lf 900818886352863260) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11215908654132681342992) (lf 1008926169741606996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 48934106603545) (lf 3178773)) (node (node (lf 1543675923) (lf 1080983764853276700) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 13288128548) (lf 1564735) (lf 1564735)) (lf 141302345375905) (lf 3547567)) (node (node (lf 972865490711134356) (lf 8412580087702768582708) (lf 972865490711134356) (lf 972865490711134356)) (lf 98530627489893313900199942) (lf 15906726117) (lf 3449251)) (node (node (lf 55528357404707) (lf 900822185693216826) (lf 55528357404707) (lf 55528357404707)) (lf 13893198023) (lf 8121147447) (lf 8043591147639215128600))) (node (node (node (lf 1187973) (lf 1008906378532012060) (lf 1187973) (lf 1187973)) (node (lf 12282388643) (lf 1117019159478976596) (lf 12282388643) (lf 12282388643)) (lf 66526426767385) (lf 3211553)) (node (node (lf 29139004465171) (lf 7379517379178834346028) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325111) (lf 13288128560) (lf 12819325111) (lf 12819325111)) (lf 15504007363) (lf 3244363)) (node (node (lf 1946378261) (lf 8412679166894570913844) (lf 1946378261) (lf 1946378261)) (lf 13490512069) (lf 61030076833839) (lf 126450682527755)) (node (node (lf 90068884478223274941366282) (lf 900825484228100160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709085573321) (lf 206716307161176) (lf 8043618169236979400728))) (node (node (node (lf 9887580933094851559428) (lf 963875879145439260) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 9150612001129799385178) (lf 30239992635415) (lf 30239992635415)) (lf 14698569883) (lf 3309867)) (node (node (lf 98966248267908) (lf 1008900880974118956) (lf 98966248267908) (lf 98966248267908)) (lf 140750441906336) (lf 13208364209366475784230) (lf 3514795)) (node (node (lf 12819095707) (lf 8486367065097252634678) (lf 12819095707) (lf 12819095707)) (lf 12175328513094792527882) (lf 62129856716849) (lf 123151745449995)) (node (node (lf 1417261) (lf 9150548936441364922432) (lf 1417261) (lf 1417261)) (lf 6107586579) (lf 2105537) (lf 1026904284635758616)))) (node (node (node (node (lf 548875) (lf 900814488306286620) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 9150548940839411433544) (lf 4228243499) (lf 4228243499)) (lf 103367511405016791359471638) (lf 3178765)) (node (node (lf 2214731789) (lf 131948912214044) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 10066640918) (lf 102816351084699) (lf 102816351084699)) (lf 1761487) (lf 3359035)) (node (node (lf 10330573015638421454868) (lf 8264961099116549947444) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 55531042021381) (lf 61030076604459) (lf 3441009)) (node (node (lf 864779649745617040) (lf 8412697182392592056374) (lf 864779649745617040) (lf 864779649745617040)) (lf 129755929673868) (lf 2023635) (lf 1053925882802176024))) (node (node (node (lf 2483200005) (lf 1008905279020367900) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 1080983764853276756) (lf 3691421747) (lf 3691421747)) (lf 66526426882121) (lf 3162391)) (node (node (lf 10134659219) (lf 1053965465221333020) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 393254) (lf 35738356211759) (lf 35738356211759)) (lf 7181475939) (lf 3260741)) (node (node (lf 102815008776339) (lf 7896107282434980642868) (lf 102815008776339) (lf 102815008776339)) (lf 963883583378350274) (lf 1974509) (lf 3187075)) (node (node (lf 55528357404677) (lf 1026922976333430842) (lf 55528357404677) (lf 55528357404677)) (lf 16040714439) (lf 2040055) (lf 8633886957998994522136))) (node (node (node (lf 1646745) (lf 1080963973643681820) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 8265123247394833252438) (lf 1482805) (lf 1482805)) (lf 136904298930329) (lf 3195173)) (node (node (lf 46732801155093) (lf 8486322023603420708908) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 118760409858116) (lf 12819292319) (lf 12819292319)) (lf 8634112179769926238370) (lf 3244369)) (node (node (lf 1302559) (lf 8486511179185817124916) (lf 1302559) (lf 1302559)) (lf 14564270279) (lf 16175194343) (lf 100061195714571)) (node (node (lf 129204361732267) (lf 981890277923520576) (lf 129204361732267) (lf 129204361732267)) (lf 15101206673) (lf 2105533) (lf 8043645190834743672856))) (node (node (node (lf 774698310208405636) (lf 1035933474257109020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512780695877238806) (lf 16442884116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 745557) (lf 3457325)) (node (node (lf 47832447049751) (lf 1080958476085788716) (lf 47832447049751) (lf 47832447049751)) (lf 5570601027) (lf 16577781959) (lf 3457381)) (node (node (lf 1564831) (lf 8855337975369133785142) (lf 1564831) (lf 1564831)) (lf 14698504387) (lf 202317723467824) (lf 131950724382804)) (node (node (lf 1351106279510458404) (lf 8855419045659984740416) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14698569923) (lf 17248952545) (lf 1116976278525345816)))) (node (node (node (node (lf 1204357) (lf 1008900880973791260) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 9150593976835685220424) (lf 7449600047) (lf 7449600047)) (lf 119311441649815) (lf 3293453)) (node (node (lf 5436088337) (lf 1026938369496236060) (lf 5436088337) (lf 5436088337)) (node (lf 846779546229620890) (lf 10335076378) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510288977) (lf 3277119)) (node (node (lf 10268893333) (lf 8043618184630142189620) (lf 10268893333) (lf 10268893333)) (lf 13490495683) (lf 131407411962027) (lf 3359091)) (node (node (lf 2617548835) (lf 9150566945342316298294) (lf 2617548835) (lf 2617548835)) (lf 7449747535) (lf 1728691) (lf 774702704428941336))) (node (node (node (lf 1220741) (lf 1080962874132037660) (lf 1220741) (lf 1220741)) (node (lf 3959873587) (lf 1053965465221333076) (lf 3959873587) (lf 3959873587)) (lf 66526963769429) (lf 3293463)) (node (node (lf 10403111059) (lf 1080989262411497500) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 13556596774) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 6913024035) (lf 3211591)) (node (node (lf 837756402512576650) (lf 1008905279020630068) (lf 837756402512576650) (lf 837756402512576650)) (lf 1646665) (lf 1941677) (lf 864774695634010119)) (node (node (lf 10773348923200854310916) (lf 8043744288718243676218) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 62128917192777) (lf 2023639) (lf 7896026202248525037592))) (node (node (node (lf 352267) (lf 963872580610506780) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 9150593984532266614870) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1117012018962432152) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 8043618180232095678508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926223028272) (lf 130856380121176) (lf 175926223028272) (lf 175926223028272)) (lf 1603336999258325028) (lf 3391829)) (node (node (lf 2080595991) (lf 837769591886659638) (lf 2080595991) (lf 2080595991)) (lf 14564270277) (lf 131407411994831) (lf 963875879145439239)) (node (node (lf 129204361715875) (lf 1053947873035190336) (lf 129204361715875) (lf 129204361715875)) (lf 8855446076609906933904) (lf 2105535) (lf 9150449835259330035736))) (node (node (node (lf 81605370723245044590002182) (lf 963880277192015900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974220161174) (lf 81373255860236) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 696349) (lf 3244337)) (node (node (lf 100615985504407) (lf 8486466138791496826924) (lf 100615985504407) (lf 100615985504407)) (lf 14161584323) (lf 1974503) (lf 3408231)) (node (node (lf 35736342732825) (lf 1026920777310175286) (lf 35736342732825) (lf 35736342732825)) (lf 129207314768067) (lf 1153054011731837136) (lf 1026940568519524359)) (node (node (lf 103365704237196) (lf 9150639008433912496192) (lf 103365704237196) (lf 103365704237196)) (lf 5704933397) (lf 3195139) (lf 8855401009271242670104)))) (node (node (node (node (lf 1597579) (lf 1080958476085461020) (lf 1597579) (lf 1597579)) (node (lf 62126769446959) (lf 1035945568885194836) (lf 62126769446959) (lf 62126769446959)) (lf 1777753) (lf 3244303)) (node (node (lf 14026940557) (lf 1008926169741606940) (lf 14026940557) (lf 14026940557)) (node (lf 12953559221) (lf 108862389141536) (lf 12953559221) (lf 12953559221)) (lf 15101272273) (lf 3408193)) (node (node (lf 14563877015) (lf 864790090139303988) (lf 14563877015) (lf 14563877015)) (lf 15369543813) (lf 1071986469458493610) (lf 3252619)) (node (node (lf 12013887651) (lf 8855464076158700388406) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 2007221) (lf 7084360455804573614104))) (node (node (node (lf 13221666949) (lf 900819985864507420) (lf 13221666949) (lf 13221666949)) (node (lf 12550840499) (lf 1053967664244621396) (lf 12550840499) (lf 12550840499)) (lf 66526426865689) (lf 3244315)) (node (node (lf 14161240211) (lf 1117021358502264860) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 11408900138) (lf 12953575611) (lf 12953575611)) (lf 15772459235) (lf 3342663)) (node (node (lf 18143888236565) (lf 1080962874132299828) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852101) (lf 62129856929839) (lf 9328820252)) (node (node (lf 10847144907794593103878) (lf 8855419042361449857082) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 101553901350691461298454544) (lf 16577650871) (lf 8855256894083166552088))) (node (node (node (lf 1400971) (lf 1035930175722176540) (lf 1400971) (lf 1400971)) (node (lf 134152566751380) (lf 8634085152666482901082) (lf 134152566751380) (lf 134152566751380)) (lf 6107586635) (lf 3326247)) (node (node (lf 83572884127876) (lf 7896107278036934131756) (lf 83572884127876) (lf 83572884127876)) (lf 141300197744801) (lf 1892455) (lf 3359063)) (node (node (lf 10805829783) (lf 864791189650931766) (lf 10805829783) (lf 10805829783)) (lf 1712329) (lf 16040911055) (lf 117657073008724)) (node (node (lf 8633859947400709554314) (lf 8265105220901695832128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6107619411) (lf 140753999085758) (lf 9150485864056349065240))) (node (node (node (lf 1695889) (lf 1080973869248479260) (lf 1695889) (lf 1695889)) (node (lf 1531963) (lf 93467883945996) (lf 1531963) (lf 1531963)) (lf 1843419) (lf 3391797)) (node (node (lf 963870386017198226) (lf 8634058105779951190060) (lf 963870386017198226) (lf 963870386017198226)) (lf 15235342531) (lf 1974501) (lf 3391851)) (node (node (lf 87046200935750735069642768) (lf 1116992771199762486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14027415693) (lf 811059) (lf 819738698689249304)) (node (node (lf 1062952877763674252) (lf 1008916274136907848) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 48933972254741) (lf 3318163) (lf 8486484142194890063896))))) (node (node (node (node (node (lf 548869) (lf 810742494416699420) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 8265105225299742343240) (lf 4228259887) (lf 4228259887)) (lf 47834326425623) (lf 3514795)) (node (node (lf 1695919) (lf 125351037141020) (lf 1695919) (lf 1695919)) (node (lf 105016045559979) (lf 9932423188) (lf 105016045559979) (lf 105016045559979)) (lf 1794263) (lf 3359031)) (node (node (lf 48929945346069) (lf 9150593961442522431532) (lf 48929945346069) (lf 48929945346069)) (lf 55531042021443) (lf 2040009) (lf 3309935)) (node (node (lf 123705863905425) (lf 8855401025763917086774) (lf 123705863905425) (lf 123705863905425)) (lf 129756332376260) (lf 2007251) (lf 1008889885857382424))) (node (node (node (lf 1409392645) (lf 98961684070428) (lf 1409392645) (lf 1409392645)) (node (lf 11216124826914795126800) (lf 1026940568519524436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332287348809) (lf 3227925)) (node (node (lf 1812111379) (lf 1117012562409111580) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 14496235556) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214162190496) (lf 3178821)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (lf 98531217785703672605851654) (lf 1941739) (lf 3473785)) (node (node (lf 55528894275619) (lf 963872580610719802) (lf 55528894275619) (lf 55528894275619)) (lf 1695947) (lf 7986798679) (lf 8264952076524132401176))) (node (node (node (lf 1253509) (lf 1026920777309929500) (lf 1253509) (lf 1253509)) (node (lf 12282388627) (lf 1080992560946430036) (lf 12282388627) (lf 12282388627)) (lf 136904298930391) (lf 3244321)) (node (node (lf 46732801122323) (lf 819749695819005996) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325103) (lf 14496235568) (lf 12819325103) (lf 12819325103)) (lf 15504007331) (lf 3342667)) (node (node (lf 18143888187405) (lf 9150548929844295155764) (lf 18143888187405) (lf 18143888187405)) (lf 119311039013063) (lf 110620845065368920025317422) (lf 94563637493767)) (node (node (lf 90068884532267569981440010) (lf 7896107289032050409536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206729) (lf 25233924184) (lf 7379562404179991855128))) (node (node (node (lf 9887652990688889487364) (lf 981890277923356700) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 8855491117547673960538) (lf 34638307581975) (lf 34638307581975)) (lf 14698504347) (lf 3326251)) (node (node (lf 47830433718291) (lf 1026915279752036396) (lf 47830433718291) (lf 47830433718291)) (lf 1597507) (lf 13208400238163494748198) (lf 3375461)) (node (node (lf 1302683) (lf 8855301946572114755638) (lf 1302683) (lf 1302683)) (lf 13893198019) (lf 202317723713616) (lf 123154631229524)) (node (node (lf 26941055131685) (lf 8265123235300205346880) (lf 26941055131685) (lf 26941055131685)) (lf 102157552558725185994768402) (lf 17249018097) (lf 1035911484024717336)))) (node (node (node (node (lf 548883) (lf 94563637493788) (lf 548883) (lf 548883)) (node (lf 7449468971) (lf 8265123239698251857992) (lf 7449468971) (lf 7449468971)) (lf 14564384979) (lf 3195149)) (node (node (lf 3288473613) (lf 136347495596060) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221098) (lf 108861718052886) (lf 855787295844221098) (lf 855787295844221098)) (lf 1761439) (lf 3391803)) (node (node (lf 1261056275853262868) (lf 8486322028001467220020) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 11953868501719538221060) (lf 1630363545429098570) (lf 3457393)) (node (node (lf 1008894837821472912) (lf 8486484158687564480566) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 129756332327052) (lf 2023603) (lf 1080947480969052184))) (node (node (node (lf 4630683653) (lf 1026919677798285340) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 1117012562409111636) (lf 3959857203) (lf 3959857203)) (lf 48934106505241) (lf 3211543)) (node (node (lf 10403094675) (lf 1080987063388209180) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211743) (lf 12751192102) (lf 35738356211743) (lf 35738356211743)) (lf 6778806339) (lf 3293509)) (node (node (lf 120407194820755) (lf 9150485879449511854132) (lf 120407194820755) (lf 120407194820755)) (lf 1035941177416278210) (lf 16175177901) (lf 3219847)) (node (node (lf 55528894275589) (lf 1035930175722389562) (lf 55528894275589) (lf 55528894275589)) (lf 1958095) (lf 16712130775) (lf 8855247886883911794712))) (node (node (node (lf 109961364504708) (lf 864793387331960860) (lf 109961364504708) (lf 109961364504708)) (node (lf 29140480991253) (lf 8634058128869695373398) (lf 29140480991253) (lf 29140480991253)) (lf 1117015867454570696) (lf 3227941)) (node (node (lf 46732801187861) (lf 8633895976193365557292) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084410014100092207262) (lf 118760544075846) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1876069) (lf 3293521)) (node (node (lf 2214846491) (lf 8855446060660679245876) (lf 2214846491) (lf 2214846491)) (lf 1646791) (lf 16175194319) (lf 1035927976698888199)) (node (node (lf 102815948431523) (lf 1008911876090396736) (lf 102815948431523) (lf 102815948431523)) (lf 16174948497) (lf 2007229) (lf 8412580072309605793816))) (node (node (node (lf 385041) (lf 1053947873035026460) (lf 385041) (lf 385041)) (node (lf 105015642841239) (lf 1103492969447112726) (lf 105015642841239) (lf 105015642841239)) (lf 745501) (lf 3522861)) (node (node (lf 84023517438318590189256710) (lf 1116987273641623596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5033746499) (lf 1108016365720846534) (lf 3506533)) (node (node (lf 1318945) (lf 963870381587464246) (lf 1318945) (lf 1318945)) (lf 15772246211) (lf 16175194321) (lf 981902375839809622)) (node (node (lf 1351106279510458380) (lf 9150566950839874437184) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14698569875) (lf 17248952513) (lf 8043744270026546003992)))) (node (node (node (node (lf 1335429) (lf 1026915279751708700) (lf 1335429) (lf 1335429)) (node (lf 12819226795) (lf 981902372551442516) (lf 12819226795) (lf 12819226795)) (lf 14430134471) (lf 3326221)) (node (node (lf 5436219409) (lf 1035945568885194780) (lf 5436219409) (lf 5436219409)) (node (lf 12953559227) (lf 108861986488346) (lf 12953559227) (lf 12953559227)) (lf 6510288929) (lf 3309887)) (node (node (lf 119307280507029) (lf 8264979113515059462196) (lf 119307280507029) (lf 119307280507029)) (lf 15369543875) (lf 131407411765419) (lf 3391859)) (node (node (lf 2885984291) (lf 8486511180285328752694) (lf 2885984291) (lf 2885984291)) (lf 5302214727) (lf 1108019663920054450) (lf 8043555118842196099096))) (node (node (node (lf 1613957) (lf 1116991671687872540) (lf 1613957) (lf 1613957)) (node (lf 3691405347) (lf 1080987063388209236) (lf 3691405347) (lf 3691405347)) (lf 53332287332377) (lf 3490073)) (node (node (lf 12013723795) (lf 1080990361923141660) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893667069982) (lf 13959299110) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181459523) (lf 3227975)) (node (node (lf 981871590588432522) (lf 1026919677798547508) (lf 981871590588432522) (lf 981871590588432522)) (lf 44535120453701) (lf 1957999) (lf 102258473926663)) (node (node (lf 56628540137507) (lf 8265105217603160948794) (lf 56628540137507) (lf 56628540137507)) (lf 12396644407632502259728) (lf 2023607) (lf 8043600154838469885976))) (node (node (node (lf 614411) (lf 981886979388424220) (lf 614411) (lf 614411)) (node (lf 169328347742228) (lf 8486529212276024311894) (lf 169328347742228) (lf 169328347742228)) (lf 9150593986187843141784) (lf 3211559)) (node (node (lf 83418980840616371454885892) (lf 8633913990591875072044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028256) (lf 8781541999571487998020) (lf 175926223028256) (lf 175926223028256)) (lf 195719848296484) (lf 3473749)) (node (node (lf 4228112411) (lf 8264979114614571089974) (lf 4228112411) (lf 4228112411)) (lf 1646789) (lf 131407411994799) (lf 963875879145439243)) (node (node (lf 129205167055019) (lf 1080969471202066496) (lf 129205167055019) (lf 129205167055019)) (lf 1728595) (lf 2023663) (lf 900803493995544600))) (node (node (node (lf 1187979) (lf 981894675969933340) (lf 1187979) (lf 1187979)) (node (lf 135252212596886) (lf 84671790792716) (lf 135252212596886) (lf 135252212596886)) (lf 1567305452923551772) (lf 3309873)) (node (node (lf 118209782161559) (lf 8265123224305089069100) (lf 118209782161559) (lf 118209782161559)) (lf 15235326147) (lf 2040039) (lf 3424615)) (node (node (lf 53330676293661) (lf 1035927976699134006) (lf 53330676293661) (lf 53330676293661)) (lf 8634058124478159274122) (lf 974947) (lf 1117012562409111559)) (node (node (lf 129754989961386) (lf 9150666030031676768320) (lf 129754989961386) (lf 129754989961386)) (lf 46734814781461) (lf 3227907) (lf 9150548914451132366872)))) (node (node (node (node (lf 1335443) (lf 819754091852234780) (lf 1335443) (lf 1335443)) (node (lf 35737416605713) (lf 1053959967663112276) (lf 35737416605713) (lf 35737416605713)) (lf 53332287348821) (lf 3260687)) (node (node (lf 1319057) (lf 1026940568519524380) (lf 1319057) (lf 1319057)) (node (lf 12953559213) (lf 118757993938976) (lf 12953559213) (lf 12953559213)) (lf 15101272225) (lf 3440961)) (node (node (lf 10805780629) (lf 7896071253637961613364) (lf 10805780629) (lf 10805780629)) (lf 1026930679425286276) (lf 1062978719843958954) (lf 3375481)) (node (node (lf 15235113123) (lf 8855473083357955145782) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 2023543) (lf 7379508360984463310872))) (node (node (node (lf 188423) (lf 100061195714588) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1080989262411497556) (lf 12148170915) (lf 12148170915)) (lf 66526963769417) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 810742496564248620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 104465013653546) (lf 12953575607) (lf 12953575607)) (lf 15369789635) (lf 3457353)) (node (node (lf 18143888236557) (lf 1116991671688134708) (lf 18143888236557) (lf 18143888236557)) (lf 1477229061658452038) (lf 62129856897103) (lf 119852807454731)) (node (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (lf 14027448521) (lf 2039929) (lf 9150404799263056248856))) (node (node (node (lf 1663115) (lf 1080966172666970140) (lf 1663115) (lf 1663115)) (node (lf 134153036538004) (lf 8855446081551400173658) (lf 134153036538004) (lf 134153036538004)) (lf 6107586587) (lf 3195179)) (node (node (lf 98966248267922) (lf 8043681230626878980140) (lf 98966248267922) (lf 98966248267922)) (lf 106115624304800) (lf 61029808136231) (lf 3490135)) (node (node (lf 12819112095) (lf 7896071254737473241142) (lf 12819112095) (lf 12819112095)) (lf 1777865) (lf 16040911023) (lf 119852807913483)) (node (node (lf 8633913991695816810634) (lf 8412679173491640680512) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 5839151171) (lf 2105593) (lf 963853888913047576))) (node (node (node (lf 1302667) (lf 1117002666804314140) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 108861046964236) (lf 34638576050203) (lf 34638576050203)) (lf 1843415) (lf 3424565)) (node (node (lf 963870386419859607) (lf 8855419034664868462636) (lf 963870386419859607) (lf 963870386419859607)) (lf 8338874188302428700867) (lf 2040037) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 8043744286519220420662) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13624713357) (lf 679987) (lf 900803493189877784)) (node (node (lf 129754989961356) (lf 1026930672914825288) (lf 129754989961356) (lf 129754989961356)) (lf 5704818709) (lf 3326211) (lf 8634058094784834912280))))) (node (node (node (node (node (lf 155655) (lf 819749693805658140) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 8412679177889687191624) (lf 7449485359) (lf 7449485359)) (lf 12618104419557713788998) (lf 3547567)) (node (node (lf 927837191354318986) (lf 126450682986524) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 103916399583387) (lf 108861583835156) (lf 103916399583387) (lf 103916399583387)) (lf 1794255) (lf 3473719)) (node (node (lf 48930482233367) (lf 819754093865517108) (lf 48930482233367) (lf 48930482233367)) (lf 55531042054213) (lf 1117024664420122824) (lf 3375473)) (node (node (lf 123708011454617) (lf 9150548930943806783542) (lf 123708011454617) (lf 123708011454617)) (lf 114362766885004) (lf 2007219) (lf 1026904284635299864))) (node (node (node (lf 2483134469) (lf 963869282075574300) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333678096) (lf 1035947767908483156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526963769431) (lf 3277077)) (node (node (lf 5570207763) (lf 1026943867054456860) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244527) (lf 1071965570347876388) (lf 35738356244527) (lf 35738356244527)) (lf 1859683) (lf 3195205)) (node (node (lf 50031738724379) (lf 8855301945472603127860) (lf 50031738724379) (lf 50031738724379)) (lf 98531217821735768159698950) (lf 15906726061) (lf 3506553)) (node (node (lf 29140078338053) (lf 981886979388637242) (lf 29140078338053) (lf 29140078338053)) (lf 16040714443) (lf 7986798647) (lf 8412526029114077249560))) (node (node (node (lf 1253521) (lf 1035927976698888220) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 1117021358502264916) (lf 12550824099) (lf 12550824099)) (lf 136904298930377) (lf 3277089)) (node (node (lf 29139004497941) (lf 7896026213243641315372) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 972886377069330480) (lf 12819325087) (lf 12819325087)) (lf 15772442819) (lf 3178833)) (node (node (lf 2214830101) (lf 8265123228703135580212) (lf 2214830101) (lf 2214830101)) (lf 14027399367) (lf 13503521126143398363182) (lf 981879286095626284)) (node (node (lf 96218878664867) (lf 9150485886046581620800) (lf 96218878664867) (lf 96218878664867)) (lf 14027399313) (lf 1153058410315284696) (lf 864774696976515096))) (node (node (node (lf 11611021453) (lf 1008911876090232860) (lf 11611021453) (lf 11611021453)) (node (lf 11437512784544503578662) (lf 9150639022727563657306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 120410617757850) (lf 3391789)) (node (node (lf 47830836387863) (lf 1035922479140995116) (lf 47830836387863) (lf 47830836387863)) (lf 4765294659) (lf 15504007367) (lf 3391845)) (node (node (lf 12819095703) (lf 900819986669961270) (lf 12819095703) (lf 12819095703)) (lf 14698537163) (lf 202317723713584) (lf 126450682986507)) (node (node (lf 26941055131661) (lf 8412697187890150195264) (lf 26941055131661) (lf 26941055131661)) (lf 14430134467) (lf 17249018081) (lf 1053925882802634776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 9150566955237920948296) (lf 4228243495) (lf 4228243495)) (lf 14564384967) (lf 3244301)) (node (node (lf 5435957261) (lf 981902372551442460) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844221082) (lf 118757322850326) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008926177661403294) (lf 3440955)) (node (node (lf 1261056276323049494) (lf 8855256909476329340980) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 11953940559313576148996) (lf 1630363545429098538) (lf 3482023)) (node (node (lf 1008911880453079184) (lf 8634058111277509328950) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436465227) (lf 1859795) (lf 1116976278524887064))) (node (node (node (lf 4630814725) (lf 1035926877187244060) (lf 4630814725) (lf 4630814725)) (node (lf 3557187619) (lf 1026943867054456916) (lf 3557187619) (lf 3557187619)) (lf 66526426882073) (lf 3227927)) (node (node (lf 12013707411) (lf 1117015860944044060) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148511) (lf 13153894438) (lf 34638576148511) (lf 34638576148511)) (lf 7181492323) (lf 3342661)) (node (node (lf 120409073901723) (lf 963869282075836468) (lf 120409073901723) (lf 120409073901723)) (lf 1035945575462789314) (lf 1941733) (lf 3416479)) (node (node (lf 10773132750418740527108) (lf 1053944574500307002) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1712209) (lf 16712130743) (lf 9150395792063801491480))) (node (node (node (lf 106507) (lf 900822184887795740) (lf 106507) (lf 106507)) (node (lf 169328347856932) (lf 8412724221582542372950) (lf 169328347856932) (lf 169328347856932)) (lf 1008925627905540248) (lf 3260709)) (node (node (lf 83417800140907063963435012) (lf 8855256905078282829868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581121) (lf 118760812511306) (lf 1581121) (lf 1581121)) (lf 195719848542276) (lf 3342673)) (node (node (lf 2214846487) (lf 8855473082258443518004) (lf 2214846487) (lf 2214846487)) (lf 14027399365) (lf 16175194287) (lf 1080963973643681803)) (node (node (lf 129204227498147) (lf 1026926274868314176) (lf 129204227498147) (lf 129204227498147)) (lf 123709085524113) (lf 1941693) (lf 8486367048604578218008))) (node (node (node (lf 385055) (lf 1080969471201902620) (lf 385055) (lf 385055)) (node (lf 104465887019158) (lf 2007078) (lf 104465887019158) (lf 104465887019158)) (lf 794709) (lf 3178801)) (node (node (lf 84023517546404981246148614) (lf 8043744281021662281772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 13356277955) (lf 15504023753) (lf 3539301)) (node (node (lf 35736342749209) (lf 981884780365381686) (lf 35736342749209) (lf 35736342749209)) (lf 15772377291) (lf 16175177937) (lf 1008923973604081750)) (node (node (lf 1351106279510409228) (lf 8486511185782886891584) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 981902380672499858) (lf 17248821441) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597573) (lf 1035922479140667420) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 1008923970718318676) (lf 16040452267) (lf 16040452267)) (lf 14430036119) (lf 3162383)) (node (node (lf 1187981) (lf 1053959967663112220) (lf 1187981) (lf 1187981)) (node (lf 12685107381) (lf 118757591285786) (lf 12685107381) (lf 12685107381)) (lf 6510223393) (lf 3350935)) (node (node (lf 10805780631) (lf 8855274923874838855732) (lf 10805780631) (lf 10805780631)) (lf 15369576645) (lf 1071986469458690250) (lf 3473779)) (node (node (lf 2886000675) (lf 8486529194683838267446) (lf 2886000675) (lf 2886000675)) (lf 7449731147) (lf 2040053) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 837769590141796380) (lf 10000375941) (lf 10000375941)) (node (lf 3691405331) (lf 1117015860944044116) (lf 3691405331) (lf 3691405331)) (lf 66526426865737) (lf 3162395)) (node (node (lf 14161207443) (lf 1117019159478976540) (lf 14161207443) (lf 14161207443)) (node (lf 11732412989545260630046) (lf 14496235558) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7181459491) (lf 3260743)) (node (node (lf 981886983952621706) (lf 1035926877187506228) (lf 981886983952621706) (lf 981886983952621706)) (lf 48933166964805) (lf 62129856929895) (lf 5637373959)) (node (node (lf 56628540203047) (lf 8265123232001670463546) (lf 56628540203047) (lf 56628540203047)) (lf 12396716465226540187664) (lf 16577781975) (lf 8264961083723387158552))) (node (node (node (lf 1155211) (lf 1008908577555300380) (lf 1155211) (lf 1155211)) (node (lf 134153036538034) (lf 8412724223781565628506) (lf 134153036538034) (lf 134153036538034)) (lf 1117015867454455960) (lf 3227943)) (node (node (lf 99516071190675) (lf 864785692092792876) (lf 99516071190675) (lf 99516071190675)) (lf 175926222913568) (lf 15369789637) (lf 3490133)) (node (node (lf 4228112407) (lf 8855274924974350483510) (lf 4228112407) (lf 4228112407)) (lf 14564335817) (lf 16040943823) (lf 981890277923356679)) (node (node (lf 129205167022243) (lf 1116998268757901376) (lf 129205167022243) (lf 129205167022243)) (lf 5839167571) (lf 2023615) (lf 7896107267041817853976))) (node (node (node (lf 1302673) (lf 1008916274136809500) (lf 1302673) (lf 1302673)) (node (lf 135252682399894) (lf 87970325725196) (lf 135252682399894) (lf 135252682399894)) (lf 15101288663) (lf 3326257)) (node (node (lf 819742003801809042) (lf 8412697176895033917484) (lf 819742003801809042) (lf 819742003801809042)) (lf 13624729795) (lf 1892553) (lf 3457383)) (node (node (lf 35736342700049) (lf 1053942375477051446) (lf 35736342700049) (lf 35736342700049)) (lf 14027415749) (lf 974899) (lf 774702701744455704)) (node (node (lf 129753983303820) (lf 963880277192114248) (lf 129753983303820) (lf 129753983303820)) (lf 5973385285) (lf 3260675) (lf 8265123213309972791320)))) (node (node (node (node (lf 1597587) (lf 837768490630152220) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 1080981565829988436) (lf 62126769446957) (lf 62126769446957)) (lf 48934106603593) (lf 3293455)) (node (node (lf 1712273) (lf 1035947767908483100) (lf 1712273) (lf 1712273)) (node (lf 12685058221) (lf 311332) (lf 12685058221) (lf 12685058221)) (lf 15101206689) (lf 3473729)) (node (node (lf 14563877013) (lf 8043645206227906461748) (lf 14563877013) (lf 14563877013)) (lf 56630687899719) (lf 1071985919098699946) (lf 3408249)) (node (node (lf 124256760709283) (lf 864793388674187322) (lf 124256760709283) (lf 124256760709283)) (lf 1712335) (lf 8121147495) (lf 810731501447970840))) (node (node (node (lf 319495) (lf 963870381587218460) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 1053968763756265556) (lf 12148170899) (lf 12148170899)) (lf 53332287234073) (lf 3293467)) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 118758665027626) (lf 12953575599) (lf 12953575599)) (lf 15369789603) (lf 3162443)) (node (node (lf 2214830107) (lf 8043744285419708792884) (lf 2214830107) (lf 2214830107)) (lf 114912455614661) (lf 62129856897071) (lf 119856096296988)) (node (node (lf 58827831877675) (lf 8412724206189379584058) (lf 58827831877675) (lf 58827831877675)) (lf 15101206735) (lf 206716307161176) (lf 837753099212242968))) (node (node (node (lf 1155085) (lf 900825483422728220) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (lf 6107521051) (lf 3244331)) (node (node (lf 810731505810817156) (lf 963864884029325356) (lf 810731505810817156) (lf 810731505810817156)) (lf 140750441922748) (lf 13208400242012121219142) (lf 3178845)) (node (node (lf 1319071) (lf 8043645207327418089526) (lf 1319071) (lf 1319071)) (lf 1663051) (lf 8855513644349823500462) (lf 119856096297044)) (node (node (lf 8633913990596238000266) (lf 8486466149786613104704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5839151123) (lf 2105585) (lf 981868287690965016))) (node (node (node (lf 1695883) (lf 117653516222492) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629418) (lf 118756651761676) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15101255839) (lf 3473717)) (node (node (lf 963870386419851410) (lf 9150566939844758159404) (lf 963870386419851410) (lf 963870386419851410)) (lf 1613893) (lf 1876169) (lf 3457387)) (node (node (lf 106113677910169) (lf 8265105215404137693238) (lf 106113677910169) (lf 106113677910169)) (lf 15906463885) (lf 1666396739890462770) (lf 83568521084952)) (node (node (lf 1433647) (lf 1080973869248577608) (lf 1433647) (lf 1433647)) (lf 12544182333624451366932) (lf 3350935) (lf 9150593950447406153752))))))
set_option maxRecDepth 524288 in
private def p19711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc5a9470f87f60342382c0d10e07189c2fa41f785ce0c920f9c1f70b9e07ca37fc20116de070a36ec5250ba115fe36e857e85eb01845c181c285e70bd417985948df3177457d46f784060e0e046802703d21bda13bc38307a509be137858d04ed1bde0278b5e87c700fc5a643e187c20f8a349c2050d251bd61048b60837300fc0dc4065809e01920e1c053038504a60288128864b01041924061809e01821b1c05506c50c8e0208322864f010419340ed807a03b2077c03d01dd0d8602a836080c7013c03141c580a60712374c7230de91b8e39186e88ccf1cbc33345f38e3617ca326c71b0c99189638d86248d7f1cac5c642b18e560ac2351c72b0d7d1a8635186a08d071a8c341466d8d4619b236ec6e30db91b5e37186d68de31c3c37f46eb8e1e1bda35ec70f0d791b8638786ea8bf31cc42fc46df8e621be2367c7310de11a5e34b86ce8d5f1a5c35746d18dc21c12328c6e10ca10f9638183e48c8f1c0c32345f18e5a17c2353c72d0d4d192e396864a8aff1c642bf45fd8e2e15fa2fcc7130afd11d636f847487cb1b441f2400f8bfa003a2fbc5f9001d17d62fb800e8be717d400745f18be6003a158c5f1001d09f613e815504160ac20edc05b03b52c9602d8b2495cf027c5734af981422be212dc59b04b5078602d81e083b3016c0ec41dd80b607720efc05b03bd01ae02b806a89b3166426c42598b36096212ec59b04b9095e2cd825695bb016456e413580b204d2099c05902652c3e2cd8b0e96170bdc5854afd806a2bf25d6c5e10ba12eae29785d09753131c011466b8e1e19aa5d3c16901ed0e0e1c184a2974b0a7c5c3c53303e92d76102809105a2088a32ecb5d0cb90f3e2f7829d079d2bc629983848c3b2bc414e818a856f187415b469582be12740c6463d970e18f2170c6e10d290b7617085cb05b91b1634b86c48c6f1cac31b43a187420e225d1c04f011a07a401380609743056c0434b9f822610625cec2ef06392b9602d8ae495d700d457541bb807e06ea5c7c4490949189e38186268c2f0b440bc407380e62e3c30b47118e221a8c35082d697371c543794b998d661b0639686c0972f12441da467580e619d4076437580ba0dd25cac6c707692e4e2b183b697230b4442f46218c4201ca5c7c72b0d8e0eda5c6c61700e52d365a681ba8c3b187403947158e5e1c542bf469385a2089a30ec61d0e061a4a599c073166605f25aac00f00e62d542f946638dc2198a5c5c169082203e2354c71b0d511aee34b86ba96cf2d9c03946198c3201ca579c073076a2bcc30b4b8997020b5a0e0c05303811a36397868c970f1c0c3304b858d9e1a5c30a4b838cc61b843094b818e421a722ffc5ff0d9d1eae5bf87ab127203244184b7f96fe031c065888896ff1f9c066878a8e431c8c390461f8c3e01ca369c72f0da52df6081825096f708b4128498f931e11ac4bb4b79845a093a5bbc0990e192dd604b8b628caf1c6c32b4b7385e20e325b8c04f03d2019259dcb3b0b812dbe32e8b5d04492c4e0198b12967f2cfc2e0460d8e5a18325a3cb4704492db62688b4f8afe2d3c3724b6180a600fc0cb8b6103861954396865c96d700fc5b04b6980ae026c0354b678c2e1cac3054b65811a07a41124b6380ae00c403545ff80e617fc310461b8c3601ca35ac71b0d692d860cb81ba96bf0184111860d16bb1cb43384b5b80ba2d661cd80868c5f1c6c31746758c5e1c6c30d45fb8bf619d2386c0570e1918ae395862a96af1c0c31e46538e56194a31cc72d0c711ac639586b096ab1cb430c4b538c8205ea599cb330c812d4605580f6969f1cc43894b4b80b62d2a584c05d161119662fd86588df71cbc37d4b4d8cb201cc2fd861e969708540ee413780b204da5a4c223168f01cc3378b338e56185a386c03700d5180e301870c8273016409c46898bbe152c2ed46078c0e1a22480cb3312012d1607a8274965b167c2df468b965a1a2a5a1c22d1683170c59fc25116771c7c33dc72f0cf51b6e2cd8b3a8c031c84300869d05a5182636d86090e3a170a59ec5a5063e101a59dc23904b12ce62d78b308d330b5413486990d0b1cc43424b378456094259ac0e904d12cce23788e4966317a42e3c5970b8d2cbe1e685728c6b16ac2ed46058c0a18d2596c7310e392cae39886da9653132c2ca467d8e4619f2265c01d003e132a0edc19d042e076a593c0e908112c9610a81d8964708840bb82d687c70f641f18b21861a003c352872b0be12c7e292836f07092c7602e83a305ee0dd258dc59b0536095a58cc3a902d2105c2474b178bc62c5614e85d09627027408e804c96231adc318c7030c61139e19684e709d61652587c2970476095a586c5b316052c2e1d1832a96130e941ba4b07813a056c08b818a960b0eb40434b0382be123a580c38f07712bfe04e815b022e063257ec09d02420d4c0264afb8b2e16ac2e34af9893e2bde1cf83d295eb0ed43588af38e561b1a251c4a30ba12bc60af818b031a17bc2e84aef873a0cfc177832c95cf0e745734aed873a0d1c1964aeb813e0d3c0264ae9873a0d1c1954ae7868e0f4a572c21703b92b8e2e084d115c31c7c373c72f0dcd0f3e29985d087870f0c1e7808695bf168421785c295bb02ec09a4a5195ba28d42108a5095bb109c2198a1e95b7168c2e14ad9843e15aa56bc233054a09fa0f5c21f03d5) (ReplayFast.packedGroup 6 0x140c1964ccb80a2014c5ee4cc9875a085c04347218e421702663c24104e1331615d85da99870af46314cc1852e0a3265fc56b183e171265ec23b052e0a3a65dc1e516b932e63658b92996f10841eb840a88c71f7c236877e817702ec2314b05812e2c125e1c0331785038e0b280e2996b13140114c7385d20d821d5c4e907552fa614f8c728d4f1494263836d0a2d00e601c806a88530cec014808f07220b9c2148c6d0d661ad435386cb061a10d41da4429867600a4047842308520c345f483b49967108c214842f146d32c601a835500991b562cf84a90daa1702657cc850b8131a626e8c688c9b183c32681b296df00945b74cad8caa06e2655c6010b8932a60a780910ce930be0e08663185d329e1f7859484f3162c2c98278994b19440d94b8197021712651c21f05ad18262328134880f16843048406994308441048ac0993f05140458062993b00940a080d09937189431d4b6f828a2dba398c02501161cc264cc5c90719325e39285c48bff17fc1dc4c95832606e2649c1bf15ad2dae2d085c28ce308245b5464b8c9619c2648c5a3191f2cec59b4c8d8e3e322e33d8b36991313c418e4c878b7e32162fc871c80131adc35a86310c3600240764c838b1e162420c42558cf60952398c1450e6132061b7851698ff0bb41b04c2d82a630b263ec4a9099d312e62585c489ab06a426a473180c61cc40684c7b87ae2cf263ccbd100c51c8e115872298ef2fec5ff4c758d4e0c3260ccc19025130fe61f8b7a98e714c45fccbf904ad15fe2d2857f16791a660a981550d3131c62c78593033d31be0b084138826046c07c4c6d85ce0cdc1914c6b832631a610881ba98cf00c404b804c87570eac1964c65814a05040944c638b6a176a231c463027131865f185c4980311f46004c5f98ba11ac236888a98bb28ac23988a29803168450f847311311b7e5b983888cf31b7c33c4b15852a3002416c0670a660e223d3c7a7105a1e1c0658884905b031c06687e28f4f1e9c41680c912691b662f583c909491b5638f86e7099d15e614a85d089a717bc58a4253860e094c1ff85790afa134c622825084a71b5436c86e10d06094a62dc30718b312ac2674c5782ba305a62ac36f0715314e29b84af0a1931465548ab30a162ae2627c4ab09a22fee5fd86ee989b015c02d853103f5311e59584089503017402b801b00221cac1c346898b621a2253dc2a30bb515be0f48a7a89f30bb45aa435780ba015c27c835706a20e1a27cc07f00ea017402b801b002213e418e8387071615bc1e944f980fe01d402e80570a5e13e461b45ad888a16b23afc18705c51cfe540873f08e61d94236847b0ebd2eee02e805b15f6015c00d801117751cfe3a0873f0e752eee2928c468e7f11ac23d873e950714845dd4a8188e211bc39d4a7395062a0409e8a7298971c7c33d8b7a989310ec0658b40966b14ac59a4c4787160e241e2831c988b1b8433f4c438456031c1284c41872e151c368861e966b017402b83c9071116a62d48b34987f1a0c36c4c3d853e07ea0fcc05700b607e2141c1bf0506143c37886908c0f09a430385c09777017402d8bba987712ac2684c398b4609a42e186078c0e1ca25f8c59b17e130de1e983888b5b16b42e34c358a9215ca619c5750af2101a618c19b033a1652617c0530402187a616c0a90ce930ae0b18289026530a60ae8086984f057c043433187560cc2612cae10b81308e60b808700b20a4a5eccbd90a1d30862b38c1f8c061c9260ecbe315b51bfe28586fe9837142c1b14c1996ae1844031470f805a1c3a60bc05b042a021a60acb1d1827149428c4675807a19d2608c09d02420132607c4c30b721652606c29d0a66019c0fc465d8402088c32e81c0981714bc26c4c09840206540f281c2844f158c1134c07881e30161d4833097fb0e8c5fe4c0382c60a2410a82cc98030ae4120828c97ff12a42684b6d89522db25dbc5e90ba1038e056813281bb038c00980dc8bcb165c2f28bb697fb0bdc196425384a615ec2694bfb8d06093a5fcc59109b11d9e11d82928e871d9c3a14bf7809e014c5f04bf5853609725f9c5eb0ba12fc614d85d097df08e412d4bed86de119a5f5c4bb0a2d2fa635386c8975716645d54be7853217423b3c4730ecd2f962a7808697c72e0416a4be1843e07b25efc1d105192f76116828297b70154029851097b31c8437e4bd7873e0f440434511895614425eac055072e1afa04cc0570132021a5e9c5cf07092e6e5cd84e096e72dcc1ba471981421c625e8c60d0d652f3e2608516979b0164240808696c30584059813295bb118c56e406180c22d840bd4bcb817208ec0994bc985de105c3964bc7811e00a40324afb8a462bea37fc1e5032a1bfa5d4c4c917510bee040818a85f30bec17c8594978b0e741964bc38156044c06d4bc18472095a5dfc5250a392d4e3158b52977b14845ddc5490a352ee62ef85d0976f14ac2e84bb582d62c125d9c0db01c602bc12b4bb189320ed25d7c2e706452e3626d832c970703e400f832a96df05ec0318b618c1a190a5afc2f306392c1610c8b04969b0ea420b833095f712ec28e47318c4a183a397c5210a391cb61d4832a85eb02440a2802503ce0bd2395c31d0a5e0e22391c24f0cf61a6c169471b893205ea13bc571013209da2b8c5710ade174238cc49f031d1c5e31586228e27)) (q (ReplayFast.packedGroup 6 0x6f40fa4bdf85322f7a66fc52b19bd089e10382269a47040c6da4d1b9a36348a28ac53319b10e9e28a83a6960b05ac5824b71811a2dc262ac52518a9096614b8258988301546204699829a1a62004c03d001136d60a78da0985b01446164db3806601326d8c29f04ad36be2d8855d0bb5171e2f085c697cb0a7c2e845c78b56112c2e344d5843e35ac26a4be3831236b24bbcbe30b8121264bb8848968308b40638b4092ef11cc4bb454d8a9a2f926d6c2c1057e021a37bcac5154a29fc37b8ab69b57015c02e838a9b5303c413a4da7854a0b4a6d2c4bf033d04e60ac81389b1300ec06f4ce18472303a55dcd89084210dc4e246798cf2143a550c1e505a516de2db8ce08adf2aec2b78aa09b4701746d1428f82d60a3a0b0c16101f1333e0148cce84b308ec12c40f782c202cc07b4da385e2008a6d0c0a301d934ee69d89889b3f0f042b94d9d842a07826cdc27504e2059c07c432d87520cb26ccc36b070935062dc87ff0b291fbe6a087ee9b0b09d451bc0b70b29284e11e823f00451ffe121824500451f663ec87d5088227ea3ecc43b08661f6221fca130ffe10fc51b47d39b0a1f4a1f4c5bb07d209142ca4b458b762d1207ac0f504dd365e2c9827095932b2456282d11539365605780b10b29364e12282709b2308b411589549b1f0f4c1c647d38fa6275a6c2cd850842361421d87c89417282c210843b0fd9363621787e89b0b272421787c694171f7c2178a148fb736143ed84390846282a3e9c9e308461f4a6bccd790711362e21b84430fb9236e6c584370842236a6c5c8df085623626c4c9c3085627226c3cd87086e10845014d87942a10ac4fc4d8594421fac2168a008fb71f6c20f87f4974f2e9c20c4d8396120e1a6c0c2ef065d35fe255850c9afb03a45474d7b8be2087430c4cdd8a6e3372129c0cb04a535e61d28b72971f0f145c74d2b87b234aa69cc2c51a720a321dfc3cb077e021a6bbc42714312fee5fd84d0996b16dc2ca84c3898632d26bac4c50045325e64b84d09ae7109c21988de988f311c38e4cc7858616d46634d718a560e3264bc6e1192d30be1008c2e9adf02542b18207168d321e2d18c869adb0e5c1b04ae18b7e2b8461d4d6b8dde1b9c350870905a635542b34d6991ea11ac47143c7878e123a6b3c22b019609426b2c4a90e29358e28289f89ac311a423788e087df008400e83ee9abf12ac2874ce388de338a622ccf9188a30ea6aec22b1ab706a462747118e2215aa6accd5905a50f1e1d68634877b0ef41e34a058b42281268fcd1f146510fe21f8a009ab3180c34f4d578b62176a6aac535054618d26a9c21f0acd1c1e36787069aa32d5c2fa4d4f81961f6a6a6c21f0c01352e18a84d89427284c3ff4c85886610dc21d87d897b32f642e04b2d8b3e12bc6428b2c9a93168c2cf897499c711a44fc4a13886a10e45094cd38456168c13347ff8ffe1f6c21887ea986f0d9c1c2407f80ae017403a807f186d281625785371a2910965028cd319c61092659c2470519294e5028cd31a821fac6598a20940b35245028a529a93285c51b842b13f5281621084371409294e509841f14a5109651084251401351e25785370a1d3516147829100b6091a6a1c05900b60a426a0c441084e10f43eb47ef8fde10bc2218a048fdf1f6421587ee849301ec2474247848e09240114d3f8b4616844ae4d3d87662b62677ccef071534ee1ed897e9a73085c2ed4bb9810a123a0edc28d03b61652294c5990a522ee269bc24105860a3a69ac24105860a32455c8ab08de11c444448ab946611cc4554723843e06a43914bfb8aee2fea68fc4711a3d13162dc84c50b2934ce2c7858b09d9219e432846910cd34c62c8828c9a5f2b842df4d2d88da24c2695c3db11bd180630085c09a53272c23688609a4f28b4236888c9a4b289423688849a47348c23684691105348e5118471110130966128c589a4311cc4344d1b88e6346a12ac0cb04a9347e23488a09a3b11ac2378a5a990f08ac6434d1b88de11ac44d4d198b5e09c268ac31f08563452421c46f1085345668a85c29a2f1b3c38e4d158e4a1bac26f4d138952167c5714d118456169c2fc4d0f88e228da686c4711465342e38f867b049e15ec5714d0988e224ca683c0cb0ef922be23788ae9a0b11bc4554d0388de204a680c46f10cd33fe237882a99fb167c2e04cfb835233e6115824e949f10842198a4e99ef0a5412082b9051d33d62dc8cc699e710844484cf1853a07f212ac2550b8533be1ba839b071933b614e8bb699d705d4674c2a518390f1e1e3808697132e242df4caf895e167c65743a7874e085c0f0802106e9284621984371421339e0b080b30269339605083d299c7109c21e89f697032e0416b425584aa1c7a670c3e90b2901ce04a807299bf0f245b94bb78b2e2eda66ec31f09bd336e18b84d8991b323456d4cd98636136266bc159010d335605680e099a710c4219841d141533462be825080c3022c0304b6f81162dba113c095044d2f360b28bcc85eb080417a4cb78b4232da582c057160932760528c9c96e3009c5b84ccf811e018a349c0910d2531ce1c78c72998705943044c9f804a327a637c0b318dd1c660af87189983178c6614c4d847633025f5c52317d502ee0b280ba95bb0a7c62645ad8bce16b2289c16515b9076e28981da8c6b177431a4ccd89e6) (ReplayFast.packedGroup 6 0x373c10f89e4981b0a7c5e04b159cc21574731854b14ba1db43b8855b0b42292c246808714b614d44a38b1513ca30342b28567075e087c47a80671cd314cc0f981fd05320e9c1c44c0d8aee180c7334b15928e1684525848d0b4626242bb8e670ee2021c2ba86f10a1e06f458a89b7037e303447a4e678e4a19fc12885c507f2288a728c2f106e9280e3018567043e23d45ac8e50936713dc730476d88fa1db42d084f714051db62d0876d08fa29323b6c47d0ed925f64e5882d88e621923b6c82d0ab615742d085a312fa1db44ec82bd0906021c0c482dc8dbf173c36f482d8bc2156c2ae85350b42168c2ba882d0bb211f4241897d0eda26cc12080871cce171420d84430fda06141df84a49ccf1c7c39286fb0c06143c2b381bd043e0a3414c88ee905b15742d0882d08fa120c3b683be905b17842ad855d0a6a168423e84830eda021c416841b088612940c287ec905b16842ba85c50e3e1bec286850f06be06fc41688ee9cc3167c7304e6593f221d623988749cc7167c2a88e61944e11cc44f4a5d9802297272fce5f0192032c4194e5f9116031c49d4e5d9cb6220406389309cb703240658828984f01741d28c2685bf17242e782de9cb30f141c64ded82b237b25a3c04f0402079c5a34be58b362f9272bc5370ac9395629884d89ca714d46854e5189e2295a727c63d025139362558c869c97149c0e8851c9a1f0dbc5df48af915e11cc6874c29843230a2724c0ad0269390e0488e42870705141c146db85361b6a60dc2e91835391e299838c9607127458144e9884e10cc4e4433189d20cc2722c11901f1390e103861a83ef0e4419a81f69c8312ec26c4c8585de3212581c3a5160538fe1cf849b091d34ce2ea8594898b090c69984c497630e445d84e3d89d2301a004c009064538ee2f584a4975f0cd45d74e399862078207fc16701fd01ce2b18072946f02d451b4e378ac6089271ac151040a1afa719c2f715d138c60b480f89b3f119458e4d178da21b321dcc0950726158c1dc4c8586820eaa53ac5df010e15346cf443f887e1f663ec8c85088610f43f047858efe1e14219878e8f2f33f468b879694e729d45394e2f88d61e0a3cbc4a909c910d63cb84348f231e44717880d01962012717c0c7019222f23c8c7930eee03343c8464f8c4e193a716c03701c10ede1db850b0d921b041b14e2b80760382714c675001200341914e278f12221c065882e826702e40994db3813e36ca671c3fb066e1f52669c8d908e6202a3b7cce314191d961518cd28e5f017402d872e8eb71d6c21084330edd1d6e3ad84270ec930f656d868b15ad1d0602b805b18791cee39d847308e22cd43b2473b8e7611bc59a87409c4b14cc5f34e2387b6344227cc39509f12fc6297807f062e36aa2f6c5ed17e1388609e817a9c3f1aec3104e1d853a0b7a3b3c05b00b20a5c3b34e1b80ba015c1e2838890af386c42b846f10a1386e23884731351386600f83eb1baf375c2334e17939a11c44304d2f9a5e3162457c8af11193856238846f1109384e708846d08d62142708c85508e6269a433c86708e211b44f24131853204c40e68cb28263008c0988d449c1f016c02e8afa9c1b0a7c0fa42318462030c1284b0388ca2c0a077c0a301dd2cee2d18b3b19f1093e2bd824e9c1711c43f04b4f969e133a704c1a918ed381e3068c9e98f30e4457a8dc892ef023c63c8dc892a3055c6d049458b4625da41ac88d019620d23fac94501961fd2401c80301962542702c18509491e863d08781019a1f726e2c02d1b89380e29384c10a312f66257853717b1380615d82950a27178c16f41db8516144c0ed4db59b6a2b5a6ffc21f1ad537f62078b0a9bf736540114df98bc60a7415e82de99eb0b0c67a4df781c6119a6fac78508e61f826f8c21f1be137ce10f85c10e4a1ca430186a11be3159c1698a7b8a6a29ea476c1a911d937be2a88cc09bdb02740c643ad875a0e945e7428f82ca0a3a6f5c22f04a10e0e16882050705379662d84371a5d2a4629381d105220a342c880b91986147253acde5152229d25c9c393172537a632a860d16e1379e1e483849bcb051453a4d978b16365a6f1c4031a4518860a880930c4137861d6855e983f085c0f04a77857a0b7253aca77027629d2548c141152115ae60f856a8c9b009c0f4864d16e118e631c81289bbf02a40764ddd986207626edcc311649376611982809baf05940994dd582d203f232ec19503ca19725a4c053040207945a44dd3806a2bac02683530949374635786148e371414633416181261c6a059c0b302c1037e01980de9b8703f407d8077002601325d8c3391761342e2918dc297f700f401f826a920b02ac07d48ed91da15d45fd48ed9a1617023ccc3df0be10ede1c783b68f2f37443cb84330f2510d64768905086a1e626e8c4410876238a670c59b19c12ede2928bb687170f4c1b4838a9b9f0a6c5e04db7834e2de25acc6f11b6d02860ac805901422d625c9c095172519de04a8225076e1a5c33b4dcd8722100c6364dcb813a12926e4c39505da0c8a19fc33f17910776052814d025106760ee81d9033a145a6e3c0b319850b6616d82d90ba13716173833707f60c326e1c4bb0a3137062a48518836f06dc2704dbf819a2cda6dec68d17b9307e60f85c09b7708b42fc4db98bbe318a133c233054a099a6dbcd5f1b6b))) (q (q (ReplayFast.packedGroup 6 0x3a362ba8b251595307e0f08c1f042a176a5f2c5df17c933b626084ec93f314cc676487590ea27e423688709d1708b461283fd167d21d6235887497af177c5eb857285bf173c16f451f8982154428f4d3183a234c47254e899d120a245f64e898a4a0dbc2ec851a9d0f1c246a94e85858a15642ed45798a4a15e2729c1bd1ca50ade0a88c210ad6084c1c98093056d3a0e05580f8946f28dc07c4cdd895e3372740c0cb168539fe0638b3e9cfb14dc6a94e7b843639e2550c2a515422b5a2aec42f02e6157273cc59f0a6e30826abc5e11aad38a625483d70b4a0c1c5a74be58a5a2f926b9c5950516377228ecdad0a25085e28b851d042e37720bbc177022135566aa82d29a2f14e41d8856491e335cc478842111c5335e5788b7494d3016466b45858b0a161c05e49d794d2284451a400b9576278c20f89d6801338a400580088a8f0eec68b8393040e158c2a347db87261f6a032c38f076a2e1403249cb87b6272a73ace75091d0fb62f08dae87d70fb41f580229cef14cc72c4e758bc2176a1ddc3930ac60eea739c15f094939c671584d899fb170438f86fb18420794287465d8b3e14dc67e8bd91a263084392865d0c0602542b24bd98b3e2f62737c4bb1ca9070e2178c4a832f065c10481c29cdb0a7c12e4dfb969609c26c6c4211b192f465d78bd1178d332602d8cc89b3301dc04183d2930f00cc6fd497b885610dc46f47bd8096141a3d6ce5f0f1a03343d647b388e61e02211c97b08461ef421087b28847108c21d898692f71ec44b6842f12f501ce1c9807296230c4c6cc4ad396220c920b8cad3154a2b445668171156d2e666348b991b910b7e2f782df17c72f8c1714e67857a144a01cc38900720e12731c3ad091d223644688af08d611ec4524e61859236ba72ec2f909d93946238894a9c8b07c4605837d177d2f3e2a88bce9c73059409b4e21856219240d94e1988fa385e2428d1a9bcf015c0f94ddf8f3e11cc3bc4dd988d6229249ec5cd0b9e027430e483580660382416c46b10591fae14e87188f4739743ef80cd0f451ebe414846b10491e3e3c788350192031c49e478f8fd61e3c06687ae8f2f167c3cb4dc1854a376267fc47319fd342668488249b0b11cc7054d019c2e11cc68049179362217406689169adf0d0426c4cb981461cc2105c20f04162aa264dc58d0b0e164c71c40ff816a03fa63fc55118250ee60a683b886d70dac70c4a9185322a42634c39518fd2ebe1c88bae8aeb177c2ba4c6582b63912567c52b1bcd077609d81dc959714846e047db812232e235dc2451b0919ce1c98d6e8caf168468a44dd8fae1f6a1f1cc65193632721dcc08b1c410c960a98dde844f00f40ab861e82e3064c634865b0d7613741cc81f715960ee453f817106660c9417682268773064c6348de9158905c60c98c690cb61aec26e81f7159605c4113c37d159d05c60c98c690cb6137473086570ce61a5c32a8211073201041768ac518ce025411383b91ca20f8c0b88a9c9cc3064c634865b0d761374027805514fe2b3c1bd8ad103ee0df45654e519626045c5448a8f0056028c2f84e4188ca2c2229fc21b0a7e159a713c2a51c051576074855c9c0708cc2d44d7d988e16fa610cc210b812d5619a8e0281cf039c0728b54983b0a946ec813b183924e62178d7c906320c423989389c0712a426f4df780ce35e26e8c487010d373e2da8d9a9b170dbc6fb83ed01b600ec01b8c548faf1f5c2158d8a8faf1f5c217843b13ed1f5e3ea84210fad35d601d831c9ab311c44064ce18576144a640c18305c5306e2918e40983308cc38a4bf380520c346e88062849f06a4373867b049e13425decd0f0b1e2fb25a2c03d021d2c5620880b294bb053c0bd4a5b8822375252cc3a51ca1292e1cb8c1a8adf017c0f3856e85f30be41954a23802a007406d42fb80f20bea506c03b16bd280e7138a03019203343d44a038fca031c49b44f980aa13e24f2c1bf1a8d26ce11c8ce11ae926262d985df0bb50f3e2928c8083bf16041e74021804207640ef82170d4d1dc61b78bbc8d1f00a4045813d183102ee14480ba8d1305ac34441fb8a4e074414c81fa8aef14ac5f945758a92176a2adc2a502e625122a5c2390503036412d40f58502167c2e48a590b4626242d08a4b09ee28342a5844301ea37d22a5c5c90b3e29642788a5709ee28342ba85c50e3e1b9c267830714450a062e4828111ea167c52c854b0b4626242788a570b42292c27b8a0d1982279415188ed128e156c3fb844318c205cc44d42818b92167c52c854b0b4626242788a5709ee283416189b7054615dc347827f037a380c52d82810d361b9c62d8a22850317242a585a3131233044f282c3136e15dc151868f05020b5409f889a8d1f17242a585a3131233044f28c0d128e0b0c4db82a30d1e1a3433e869b16f60b540a3889a8edb05cc63045c98b4211f44478473142915762e2810b0c0a1c9a2adc2391689152e29a8e631cc215742ad854b14ba1db452d89b3141a1dc458a85c90b96178c4f28a030e4a171421b8a228ee31dc42d189890aee15d416582bd010e27946ac821f11ea019c606894703e606f428786f11ccd35662d18989057a27941518d590acd2c567318e610a9629743b68a5b0b46262429a8575162a373c2b387090df6143c0de8c4d136e06fc47a8e6b8a662f926e7cc0d11ea) (ReplayFast.packedGroup 6 0x9d40b382e30dea144c07c45f9895630941f885f89173222c6f288b891fb11cc42e47f3805e06ea147c2e3051e0a6c39f88b111590a3e17187cb115a23f414b8767090208ec2d885e11a720a3c04383cb0fe6255c2df87290d4216f462682a310de0b5427b816d08a6129247ec7f312de11ac23d88fc92df27544bc8a4511d63aa44d848fd94ca27ac4c889bb1d5223f23e5c2e30deb11f4456463985c622b22a5c6391a360a6c39f897f06d63632171c4f70b3616c417182391c321f2c24086f50a962d7c4b7801b00ae11ec67785cf178125be11c82710b3626cc2ec8d0691cb10ac21b847b11ab21fc2368a148deb16c41718e1904721bd23e5ce1905c608e42d8827105862d2c27b859b0f96152c6d48b5f1a360dac24388c900ae017403a83d3070d23262a589b318e2008a3e5c2390b621bd613a8dcf0a2702ac5f742e38dea0a6c39f88b10bc60b8c21ecc810a3a121c68d42e39c321bd439f829b0b7a22c427b84550c6e10f4289829b0bc6121c28e809d05c5144e14d8ce10a262d2c4588d1d157d1bd658786f48eaf114c6e546f59c3216c427b86370dea27a43ab87cb0ffb11ec3ebc7d708e611ac42047d792de11b441e47cb88f6178424881010b4616fc38f868d102a384c119805310da08262df871f095634bc472871480a708cc2d185bf0e521a8438e86850e4a180c38f868d187a33a41528dc1149a2fec133805305a604fc0a688190412088468b87128eaf178431b842b086e25b42d18abb1be625ea37ace190b6213dc31b89e90fae11ec37a898f13561d5c69f8de512b51d5e2f087cb08d625b43d888c911891bd62d885e109b6168c2df871d0d0a1d5c70986f50ffa11ac4e948c9949a2b7a3e5c5e10b92232452685be8eaf168c2df871f0df61c7468f8e9f09562b846978bdb06121d5c2368863109a0f6c60c47578b4627644d087cb0eae08cc60c83df03751bd62d185bf0e521a8438e86850e3e1a3437a8a4d11a9347e2d185bf0e3a1a1438f868d137e2934404846d11a5293639486a10e4a180c6f849e989b618e221ec43d088637d23feca4d0ffa389c4f44d1d9ac2347c68e81bf1d49347e68f81bf134e11a44d4478b88e61e2a65ece05139131362d882970b36313465e81db0bb5308e16382c518453816239886293972314239880690db21b423989d291cb0fc44e589c88deb168c4df8c3d054a099c37a82d2902b20544724d8d9426095a31cc8431a36340442b85a308b20a9411985c1128a1c7c38e868d0d0a2b5c6e0863904cd26fe7548dc1054a33a409f880f1c061dda2d4c0c10375083e42c8471137d06ee34280e90b5209ac0c9820f037619542f884b507ba17e25f1c5e31d3122c62f0848117c521be437847313a92056239884511622054449886910b21084754485d909622e440d886f192621724bfc0d917e922ce45988328fe7363450f843b0fe51ede3db843308821ec24b8ce0512fe25c2702c433084e25b2518ca3108de11cc4544941886610844a04d69853a1d7a456c8ad1c0928ee51d84731161255e2d085a3130919c611589568c7319c41348153027e02a431c865492ff10844bf412f825e119a6a2c0dd0f4e2a22095c299003e004c6598d45039204ac0434a4f81b209624d5cd6912e5239647289aa945f293c51748e592e628ec4728c93139d35de2cf8d768f6f1edc21d89709d5b11cc3bd484390863ab22a3c0950a8d35de2d085a3130528c66bb8a309d6725d4758c473108d3abe2cc852f17593ab64b884711079361e2368d86908711cc421412d87d604b42334be397c6144a755c42b086e2862754c1bf187931262d1822b189136e623988449ad311ac4c54d619ac235a2684cd9501b50f0e24083c299ff33fc684454f8592153c6dc494d88e22532679c06b0719275e21e89d687d3166425d83e893b7269421389a889d313a44ed842113990f36679888287830f341e080868997132c6ca4d219a42273a753c9d108e621aa6bbc471110d27be4f7846f13a128be6bb8a2e940f0b2404349fd940e10844fe4ea588d611bc4db4ea3904211cc48d4ea182d6021a702ca3508e2222a456c46f08e622b2459c47312751126459847314790f0e22485e109060f0c70249b38b7236a42cd854b13653a7e434846d13cd3856239846b113936a61228da881e303c40114cb58d76366a453ce15114e11cc51743e787ce32d274ec87b08e627fa740c18705b920ee41d847312cd398e21d8e8090fb04fc4a2475f8bde1d7a37ac21f0de9155643e88708aa7154c2aa80868d131a247314e9b837e357a6f0cde10bb53a66640851c9c0b38140434bb982e6328a31ac3db08110f1e5dc83c70c692ee60b58bb905990f1e2ec8de101020f1a74bc5cb0bb53a5603d8083031539761168d5a9b5b1cfc6d643ed85920fb26e8c21f1841341e2c785931cb92cbe0648d0690fb21f421088728aef0a5c2cd8576962f14cc5d6479d82ea328a064c0cd01921e723b8c23b1b61067629585df0a922a0c3b8819d0912072c5978dd0833b14ac2a4836f0ee20f3c0ce8589042a15d24fdc533162d21de500847310f918de31b86998d3227ec23888708d3311bc23988768c6f11ec43a4475846637041528c390d320b54054813f025218dc23a4e938cfe1b845ff4e91966a0f2429585df090615cc2a48df70a993a3e2c68591047a)) (q (ReplayFast.packedGroup 6 0x43607d810b02ce35dc2df87250c0603544ba850312f239f45ec810d1189042e06a810b12da11cc41f410b8a06035407d810b01ba030475685a10b8a1c9430184731096211c40e8e7d0196398c421880714d620dc14c8b168217168428180fb0b8a1ca435087270c0a1c9430186eb0e3e19ec06a89790f62241c3a58b23018220f475980c7168205cc3b683211cf639f45ec8deb0382042c331822681ab03540b787b30fb905be06a80fb15b61c94301816f02ce140c0da84ff02ce2b6c39486a10e4e181439286030e3e1bec3738223043a11cc44c8e7d101d088e14f853308e6226444a8893044314dc5ac41af835e194435c41b5943e286c73e8bd9021a237a0b7c0d515b61c7c33d816f1ace11cc413416f81aa2b6c38f867b125e310c43f40d581f62b6c392860302de059c06a850303622b6c392860308e61e343c48e7d17b204343bb41b18fca1fa473e8bd90f2604360de8ba481ab03542d180e915b61c7459583d70811035607d816f02ce140c27f80d50b4603a46238ada81ab092c56d871d0d0a168c2be83df17f603543a18a3915c21fcc69740d58b4603a456d871d0d0a15f413587270c0a09940878a3d0b4603a456d871d0d0a15f413581b517f60f741ef87270c0a1c7c37d8ae11a5e2f6c017810d0bea189c06a416f82de0f5c0d884f709fe11cc11087a91c9a2002110c4af190e1de20d8c50302de03ec27b8adb0e3e19ec6b384731066043c417416f89ee03ec56d87250dd61c7c37d867b0b46140c0b787e50fd21e7c25781b70a6e314c73c822b19f22cdc64384e109be08840c9802b07be101427c82ad187105be56d871f0cf6168c0d8810f0e86093449b410f81d22b6c38e86851c4e1c9c30287250c061bac2d184af064239f45ec85371cf21384110803f036a30bc0b7810e836324ec72f8b3682e30a5c42640fb9a7e16fc38f86e701f605c44ad895918b62584278895912ba34fc2df87250dd6258c25684fb12c905c62de8d3f0b7e1c7c07d84530dce05c42788637036206644e48c5b13b906c63e38c5b0f9905c62de8d3f0b7e1c7c07d84530e4a180c37586e7044627144e489df18b627740d8824b09f627840b88aa4844734fc2df80fb0e3a2cac39286eb04461f1c3e787c507ae098e2578caf063e13941318cb6844703ec2de8453033108064e889d5095a270a0cccdc3127103ee27b80fb12ba256c1eb83331a7e16fc39286030dd6258c2578321195e140c4b28bd90a6e39e472b82010332138404a81b90cb61a5c23783b481f713dc1998d3f0b7e1c9430186eb0e3e1bec28180fb0922088c4ef89e1095e14dc6298e791cae137c1c78dc9012a2bd2111c5031a7e13fc75385bf0e3e15044378d210b7e1c9437584af0a6e138401f86031cae39e404a8bd906421c743428ae10cba2d241578e0283631f24624891c82e312bc0db8bd90a6e39e472b819519fa0254111864b036103ee2de845102e2140c1998d3f0b7e1c94375871f0df613fc4f784af01f61d544ee875313c22b84697865d17b214dc629802f032a306426f83e1173103ee27f85bd08a234fc2df871f01f6150625787c70fa21f341eb854081f724e407d8905016a096a0b8c5031a7e13fc0b889c913be1f244ee891d13c2398c32e41718c6a24e407e835b069a0204041855f02e118d63e3879b07ae08ac59687ce8a83306432e410d81d20432190c4af0a820c8426f41b7895e150c0db421d91e6277c44a87f114aa05cc61d8ca304390b4e458896a856f1d343a185bf0e521a8438e8b2b0e4a180c38f867b15b2328c10f83b305a60adc4ca847b045a26345be8634849b1c7c33d871d19f2093459b492598ce07f247ec91d124a12b449348c9828e328a45cc8cb0f722ee44ce42d7909620fc2568846843b05cc3b682d7168a0ab4155821d03ca14446208d5e90b3180c3758537095a354c407426582e61db4132810e8f0f1e1c44988691c4e2162458cbd9037a319c0f947cb9336265c4cc84ad13011f0629b8b551cad04ae00c812a8f7f11ec74843bb812a0eea3d5c09317611dae1e48d708ecf0a6469840ff84da03fa073c03d01cd076e14481da876f0e3c1db44f9808213e2046c08d168d01ce10380728e6f024471a45a99a8632ca256c5a519b90936015868504562fec2d441bb860612b426740c189ee059c06e85bd09b6114c54484f10f4e1eac31b84ab01ba2a242e28c970e3e1c7437386fb18b62f6c07b80c1028e05240a18a9d14fe2a5c17d8e9502b20262060c24d00561dfc43f883d0e6e03042d081ba81ef037454488250f3e241c4978143127203dc54b46f58bc229321e6c3cd0866109c43f463980662eca2e9c5d3087610dc3e245d38f8e110c4e1454b8a96108421d87c08a971efc21789a4851f162c68341678b36136c0b3829f181a0a3c3b88533175a152a147c16702620a3a171c53300ce07f2098c29f0a66166c5d682590ece346c73582e301b6007c2e9813085c714cc171428f82ce13dc7368033051d1126299829f1cda2ecc171c06903f90a3e6d88c67009a07cc03c8c9a82cf13c4279828f047216e40b38da905c633d46fd88ad180213dc31b8449117211cc236876b14560dac464428f851e0a6c39f88b10c71144e2de89d6851f0b8c3e58957051e16fc38f868d161e23f44b7428f915a13dc472863682cf0a3c11c85b904e2) (q (ReplayFast.packedGroup 6 0x12ac0538d010b46170438f80fb02de04c465e85a307ae306438a8473045205c412b41318b4612ac57189d511ae33f429b813082df170438f86fb184a0bfc567857706be144413286371bca05ba132c52b04132dd472c40fb9a02098c053cd010b46170438f86e70cf60994053820901f6246a104cabb0b4608ac23d820884cb248c4348dbf139d029e19985a30b821c7c6128265014e0ff448d40a78b4630942e0871f0dce30ec01786fb17b612ac38e8685045606945fd8715197a17e405383dd164109966458ea28497217c4318861049a21aa0d8c315142503ee62d8918818303ec060878b0fcd03060d880c1088210ec07d847d146506c6060843b085e287407dc0fb018216f421181b10f6d03ee06085bd01f6092c210847308d61e143c084770f05092e3bf846308e211ec3f040fb81f60304132824b08fa168c2e087290d4210ec22088e30fb2220c0b98ca30a0628d2125c43b088210bc50b887f08da092a132c0c1088210ec2de87d308fa2732111c16701cd04c60b389d081f703ec11180c10262098e14f82558b362c5a0dac77f08421e02098c5bd1b0a1e1207dc22301f6030421d842f0b46170439286030262059c27d8e19036904c606084ff0ba503ee06084430c6e03042d18131087610bc11180fb08da11f4125c47b141503ee2e087250c061bac12581e3110a12ac6128ae302ce140c44380fb111504c606084410876088c4e6843b0882220c2ad81311351088e06082550446377c2d185c10e3e19ec2de8b37044e1e9c27f847d09b9089e2d185c10e3e19ec59b8b3b00561c74342822b17f61bec2558bdb184a069411384730e2a08c423682eb0bea003c1f286af08560c32111c2550b7a168c06085c10e3e19ec3c28e0b1b7e088a12ac0c104c610bc21d847d0b4624bc12a887e84c70304220843b0b46220c4998255845639fa113c02b0b821c7c37d84ab17b630940d28715014e0bac381870e844710cc3d2420d843e369a0ddc2ad0e2506c623b87d6835f032c62541ab91d228fc4d78aa117fd069e26580da83471eb472f87e88333235c4ea89d113ca267a0bbc3b31cad05be4cf81bf11ad042e2de850681f700bc29b8bd91cae137c0ca81af175d03de56d871d0b4608ac2fc40c19c320302073c8e7192626b2072ccfb01ab00bc5ed84ab0b4608ac59b81a5190e2fec17580a70bee17d433183e508b611746bf85111b8208340e040c18182212406a81671aee03042df871d0d0a039c0728473112d039606080d502ce35dc2df871d0d0a039c3c580c101aa059c6bb85bf0e3a1a1407383d701c9039e3f389d3143a389c4d78259111202fc2ae40e596562c9a06ac0c1109203042e2871f0cf620c45bf8b36818303ec06a80f70182059c6bb85bf0e4a180c07280e709f6042c1138d770b7e1c94301816f0e521a84375817711720b5a0bbc3d70b7e1c745958b3c81cf039406081671aee16fc39286eb0e3e1bec07b80d50a6213ec111896912d6351c0de8e0c81cb03040b38d770b7e1c7459587250dd61c7c37380f701aa05dc073883b01ca316c4c08c7b132d03966bb85bf0e3a2cac39286eb0e3e1b9c3d887490e9625b44b98975118a2b8425581bb0cae0c7c0d581a30a8613940dc86550be20f7c072840a82ef35dc31b87cb1bca042a073c29f0dce166c31b80e718b636e2073c52d12e62d6429a85710361030607b80d501f617143928603018213c427d8d77021606640b7822702ee243c3dd80e704a905de2e287250dd612b43dc890d056e232a073c3d70b8a1c9c302871d16561c94375871f0da6243c3dd874f133a233c06584af0642195c18f81a1034e05dc1ff8543196e0c04073422792d2230c73e896a833313c427d85c50e4a1bac0cc8223821611cc16b419985a625a2085c96712da25d45028978818316f406a80f702160304283410b8b7a114c2798d770216259c4b68975063e043e6028acc81ef035407d8adb0e4a03dc0cc822302ce089c087846f08e611ac131889910b22252131cadb0e3a2cac39286eb049a227c23d88a8849b0f5c2d18262844f1124111410f88e621ec43c877d021e21ca111c19901ee03ec56d87250c0616f406a8453044613c406e8a890f5a280c73e88b10f21088e2de80d508a603dc2d1810a833313ec0cc80f715b61c7434285a301aa18dc6f2847304461e1a0d8c5df0ae5066607b85a30b7a035422984fb021703746a28a891bca03260648b2f104503de07d8adb0e4a180c2de80d508a603dc0b3810b036a06640d8410b89f6042a10ec8df063e239a085c0fb021603dc56d871d0d0a1c7c34685a301aa26fc10e8815044715dc453421d8b7a114c69782ff043a17ac1e485770ed62b3c36c8e731c260d9c17d8098843b2c3c42b410b97ca03de07d8adb0e4a180c2d185bd01aa114c07b810b01ba03045448a03116204362578e7d0a6e236468a88de821716f422987e90332287a07bc5bd01aa114c56d871d0d0a1c94375871f0df6168c2b084f309f6042c57084ab1a5e2f6c01780dd1512280c07b81b7045606946438bfb05d6029c2fb8ac50bf62d946338a7e821716f422987e30332286206ac0fb01aa042c0b38d770b7e1c94301810d0a0608742398eb3139639f4425421d8a06043408581671aee16fc39280d5053e14cc27f84731d66212c110884482df26144c18e7d118d) (ReplayFast.packedGroup 6 0x3de0078a3b01ce003c06280a701aa2c3c07b80c188d611cc06040fb903211cc47440f78b46170439486a10e3e1a3437381670355039e053829f0b3614cc5d680c481ab003c43640c5801e22aa053c00f014e0314418822b0b462cfc066846d08f628a2062c88908d6030623d88a0814f20c411585a3167e029c0668d0c814f3414444405388e6204a007ce19018216f405380c5001e014c06a80e7041203dc21b84730aa903de0d8847b1b0d039e14f8eae81ab003c2d180d5014e003c06080c500a6039405385a3001e0304062805304c6170438f868d01ce096407b8637044e324c4bd40f78bc22e3c0b6847b128a0a9470940e78b46029c61282ff01820314007805304c6106c2e087250c06039c07b81710c6e25ec19d8ad881ef1b645bb876a81cf014c2f0811d171d0356210847307ee309444940538b7a06dc2d185c10e3e1a345178c2500a623c464983f7161e276a029c5a3145e1d6c2de84250b821c7c37d868d053e14cc6da83cd08e6276c68d8a4f04b2383406b81bd0392073428883eb00460d7c09783bd1621003e06285a3014e170438f868d0182040406a8181001e03dc10480e708e62c3c42e84730922168c2e085e100a63aa452685b102dd014e23985a30b821c7459587250dd6334c4078809049a014c2d8881681cf060406a800f041203dc24880c50b46029c2e087290d421c94301871f0d1a2c3c4b7820f021a11b42f080e708ea16c452688d081ef13ec007c18101aa124406285a3014e170439486a10e4a180c38f86fb0d1a1c740dd822308e603dc6978bdb0bf23794182830b01f608cc11b823510ba1cd4404800f1946354c56c86970a72024c1da40fb852e34bc1f880fa8447029c06281810376035424885a30b821ca435087250c061c7c3468b0f12de083c236847511a239f4111420f90a23aa440641bb8302035406285a30b821c7c37d868d0bd614ac1e48577102a34bc17f8acf06be35fc29a85728303031414f825501ab03142d180a70b821c7c34680d5030206ec42b8ea91b8233a4107813f1a05083e468880d19d6238a0ddcb0f0189060629785a30b821c7c346829f1b6a1dc442b416f8b46170438e8b2b0e4a1bac429884f049a216a06ac5a30b821c7c346871d02de2c3c06a885704663aa46e08ce90bf204fc406416f853e14cc3b885a30b821c7c3468db510ad03561078ea91201031606a80c5030213ec0b781bb086e10ac49741bb92561084494416f89de05ba0c0c0c501aa168c05385c10e521a8438f868d0cf6030459b81bb030213fc1fc81711d5e06c40a181471b82089c651829911b5089e4d1842b134906c62de887f085615520c0c41b0a5e17ac36c8b35079206040d841bb8b7a06de27f842482e3287c21589fe818b035406284fb09e205be2d185c10e3a2cac39286eb02de13fc239882710460934417416f925e24ec49b84ad09fe24a2062c0d5044e124405380c1020205c40b78209036e13c423985a30b821c7c33d8b37167603140dd824a836f13c42d185c10e3e19ec59b87290d421c9430181b7021a221c46488e6836f168c2e0871f0cf62cdc59d802b0e3a1a141158bfb0e4a1bac4458a1f0ed229044758231028e03ac19081b7195e06845c483dd1af508262978317041105be2d185c10e3e19ec59b8b3b03c605bc27880c5818a00ac2d185c10e3a1a141158bfb099a0fcc6438caf096a12dc3a18e208497168c2e0871d16561c94375889910f6093445a416f820213fc27884cd02de0a64757416f8b46170438f867b166e1c94375868d02de307448b89ad134612b44d2416f82de21420ddc5a30b821c74342822b17f61ca435087250c061c7c3338bf71946354c10f8ad9012614ec29c81bb0c01089e67f817101aa168c2e0871f0cf62cdc38e87250c061bac45684f109fe28c434c84af1cae344425683b307e6285a100c471142d070643f8887063e21c20b8c4fb01a905be59d85a30b821c7c33d8b37005608ac38e86850d1a3aa41528dc1187a09a405481950366193c06840d5818203540b781711286108449a41718b4630941fb8171128224bc213893282df0404113804b02dd06c60c2854d0ae505be75589fc81ab029c060816f01aa06660b8847308d611ec4144171904a11b423d893081ab040424880d501ca03de23d8e1481cb2214236847b144903562d185c10e3e19ec59b8b3b00561c74342822b17f61ca435086fb0d1a12ac6978bdb01ca35740d280f7190e08c4236814701aa0f7423a8c610be60aac32f86c30382357c6b6851082df33fc05380c10202229c59d85a30b821c7c33d8b3700561c74342822b17f61ca435087250d7a1bec34684ab1a5e2f6c0728d5d034a03dc6438471046211b40a380d507ba238c23a8c61171203ac15885f30a66215c15586a50cbe1b0c14c8b59061a0704339833d18d21442072c5a315c234bc01785c10e3e1bec5ed84ab0e3a1a14346867b04562cdc0d28c8701ee2fec07283dd07be1c12075c2ad01d609a2098c2a51b8204ec4a240a7814e04c40b780c10b46170438f86fb02ce2c3c0b881b108e606620d8cadd1cda36c45f480d9036105c62d185c10e3a2cac39286eb09fe092a0b7c131014e13fc27885a30b821c7459587250dd61c7c33d824b02de36fc10089c882df23f448c413189f6029a07dc4ab0e2a08a412b40a79a42))))) (q (q (q (ReplayFast.packedGroup 6 0x16d404082cb1bc102661df82230132129211cc5511a15085e70781808413060428d41a783aa021a0c0c5590aae021a0b3cc31183d036e2f182bf1b5d03662d182330c0d035e03f887f07b62202053cd5911c501fe1ec83d7111d00861ed8d64802b008427a80148043005401085ad1c2d00865878020806f28c429b88aa804300dc00a80210b5e08e4282807f0df10086010801509fa059c28085050df217742d58037089e0f1c1b58357091239ac06b8d7501b236342e780a700f22bdc67940d7802a1be401b8167004214041e3835706d61414227818104b500de00a80210b561be428284fd0b36171c23d849b01ae0c840d380db006e360a06bc021002a1be424d848108f6171c12e871b0dbd01fe2278bef022a09d2010c0150bba39ac00a85dd0b361b7400a85050a02149401085c700fe035c022820881af005401085c70a0a140427e859b05020c1410b830101ad085e03582d68043005437c85050b561774292859b047a164c2c8821700ba0e941b780210412304c22785590906010c043423f863a36aa11ec0150b56141429284fd0b36096c50682f884470efc1c4420d8a56177c2a48a83078215ca00ac01503a70734457419f9442290c18f8a008303011450940d780ee0922054cae51696176a053c2cd1bc100866ed83a70bb500560b3859b002a303414f800f0a4e1d04010855109e6095c73682e3175a1a9c509806900762f3c1b484f71b1d008605480a7004216f43de40a9802a0a7c7368b0f0b36059c606800f0a4e2eb413140a797ca0052010c01502ce303400785270e82306c18a831b142636c200ac329161e00540b3800f1c1e306c18a831b1426060412d80d70042029c2458047033e12340e98086814f059c007801518360c6c7078181062a284c12d80d71b1a172c25d85230b3608340538517079e0ddc08e80a8814f003c25d822306de175405342238aae156427d84ff0a46383c0238039010e120c1e9420d82ce003c00a8c1b0636383c0c0831514260f220c0c167002a003c7078c1b062a0c6c50984bb0b36096c511820d0baa304c0ec8079196102a62528d1a814f0bcc653401586520052010cba90615005600a80a902ce003c5878e8f04b6003c290850303020be200ac0150152059c0078b0f0a9226240b3848d059a085456584c90b1e122c2d986a7199a08fc1e68b9e802b02a40b3800f0bbe16f42cd8b0f07c20dc40108015047a096c2818425060a029a010c0a902ce003c5878a830a4215241c5825b01b2035c111802100450dc60548167001e14842ef85490b362c3c1f08373002a007411e84c90446096c28b81d306e2140c1828d1b014f029c3b5437195060dc424483e5808e021a1b9cb0f150614842ef854902ce0e2c12d80d901ae088c5d48023164a145c2b983730e322b2415b43e1879a08f41e443cd961e0e2c1e4c11f04b50e2e2c685911d1905c60b88421086e28221b3c3c50a0d0d962da82c904e102a605483298b6a08e41948bee867b0dbc6eb4329978609d2149c55318250a3617f83af163d08d6239846b114504fe11a847308da2382054cb0f02ce003c054828d0b7a04fa146c5b10aa213046ab847d090613b416684f71616085428f413f8a0e0d545ba8264815302a40b3800f0aa213041e78d1a8153059c5878e171aee02a4274897114a223c4146813e8153170c38f871d0d0a346c3468459015104966e0812515ad02a6007850910ae340442180a9115904fe4ed8421086626d2054cce91b8204fc054428d854a3532054c5a319d208cc61e82a51b82099c61c8d4d029a02a4094863d032d08d6406846b102104960de81251779067e25d819f0469058e1468163052509ae63082b6847f096c2c8823d047e09ac397804500450c862258180862711ac239888e861709ac011430596be0c742c4826a860331545b48b1e85fb13d445742f996ea36cc1c642d78b9e0e2c1c642d3898e09ae010826a856f20b46944265878a14941c6423b8a02115a104c23b1426008415b4167841225fc14d873f1b1a178c640829b02ce2c6c2c9859104c90ade2c8826b14250abe263826a852f118c2398e2e84d70db45df4269916e11cc52142658a3a0ca4189836505f9098e6c58d1a84b313042db83e7004509560918c66849b2c2c1c34167853609742cd8b1b0b22059c2c6873f047a261c1b6824d0b362c6c2c881670b1a2c3c2c98525042d093614d825d0b362c6c2c8803302ce16346848b13047e164c2938d691c1a0b746158bed1a35092e18e82f1071108de2938cf0846b306c6d18afa844f16ac59842238a32146c02e8ba8841b00ec684416782ce14ac2f681668363022c59940db803e005c06d41678362083414d816717ea2ecc01d852f17f1083e27582f8841b0a6c12e80d90362059c39f8d8d0a5e0c545fc41678b7a059c28341b18362082614d863917e906de299861c836306dc0d841cd88f606ee69384731bb106de14d875e836322bc2f4829b0e7e10f20d5c30707ae2d3a0c0c03b1aea007c06d416f917611cc523412f9422144c4ff40fb8f5e11cc69640f79c2a3492073c24106d61ffa06acc0f09863502062c8ed100d029e5bb806b07961292007c00f0ffa029a060c1510e25029e421800f8b46003c07380f7018a029c06a85c10e521a8407d84fb161e03044d7820d1489043640c80cd11d1) (ReplayFast.packedGroup 6 0x1be4529810f1512067c0d78803063e1fd211fc44f0df108de1228b28841b37a464a41978b16065a104c14f029a2a3c0598a9683f7166425d851504c507d629780451a96008a0efc2d300460c6c60d41d18a6a070e25d83ce81e70a6469b405381e6014c47141af9a9e24b20d3cbed16c205940998272833b090415c8d1883330ebc1af8af0832f163c2c98cb482c709040b182991a720b0c6f041818a6631541b78181163d060e62a8b1f00ce2bda0c0c06703e23664104417782ee1c1c256416384820b0c5ef413188fa0dca092c2bd1d0103ce2378d58803701a418c8e768023004400d823e81d703cc091815d04dd016e02d8de681b300741218d9a818b00d418e40c3810e0ef461b40a79cc61e5204dcc2918ae304a010c015014e003c01080c301d6036409285a30b8223b4062813106ca1c94301871f0dce149423d836f01362f3c17f8c7d08e2240a098c0a7001e036407580c3018a168c2e0871f0cf623b40108182824b168c2e088ed0e3e1c943738603018a206c1b2852506de026c5e782ff18fa205a06cc0d901d6030c2d180a70b82324438f868d024a058c0988e12824b168c2e0871f0d1a3244066847b1a0204c423889a881b3030c053800f024a346c07580a711da003c28480c3024a058c2488e130b46170438e86850e3e1a3464882a504ce2b5c06c89450c02065c08180910cc2191c52e4163814e0ada092c5a30b821c7c346847b1a02049442b40eb8186168c05380210b82003c075816301f61c94301871f0dce149423d836f179e253404d82ff18fa394204dc36f0a4a2c7c62a8dab075e026c2b285350912146c24381a682c703ac06185a3014e00842e087290d421c94301800f104203ec419852508f60dbc1f08bcf100a0edc56c828d0da903ae05380c3001e03ac2d185c10e3e1a340b1846d1226247c152887d1b81058e2d185c10e3e1a3423d8471122a049449040eb8186168c053800f1042207c2e0871f0d1a049407d40c58a4a0a640e881fb00d2019c1578057048e16a40b18c2303020da428d40c38fae11ec4214021814e003c062802115220b1c162820c8043029c00780c3018a078c28487bf1c320c846bb8021033a170438f867b035e06641158b3708e2170438e86850e3e1a342348855111e2b5c6e0826701d6065c0528e4e8333029c00780c3064235dc0ce85c10e3a11c441b883f1082211c1ed8198835f029c00780c30f7e219a0cecd77014e364443385c1167e1c7c38e868d033a06bc09889b7136a0e9c4e041af913622a41d38890833b25544ca8d3b033312a46dd4021814e003c06180c50f7e38641908d770332170438f8471004106664a3890b1056248448a85a3024e17043458dc0821b36fc43240c587e6029c0078d1b018715240ce83cf0b1e16247448574814f005405380c50576178c70e40a7814e0314299829d018604340cc81c308e206bc4d481f5037a168c64885c1028636f438f41c38456168c14e8533035e21442f185c103ea1c7c39281bd13f61a345ac827f0b0229ea0ccc0c31085043667f80c3818a14cc05381df033204340e187bf035e08ac62781a5035a168c2f7829d095632442e08c2501861c7c392871d0df61c5437586030d0a2f6c1758bfb164217dc32c83f116b21f0429a8c6b0eca176a0e1c47312a635a43d881c308fa25b2086c199018a029c255810d0b4617040d7871f10a2306423e847b01ad06be2d18c8f07fa3092086c837107a35a43bd843b035d031605383f3080a031447683d8818b03141158d5b102611bc40640a7814e043411b88ab1092168c1f58c8e846f0f2411b8d1b0bc60a7436e8583079e343c24482e3199108de5dd847d08f638e429984d3053a384c3eb85a3191e170405f82371ad21c7c0fa8069052e375434681bd039e398c063858517ba220443f802308be03a41b68a6c87e335a40d143c985762a42086c19919fd008640f881d105220bc41382330041029e1f9840511da029c08682950576350c47685bd07e223c41e4843487e314942e2871f0dce35841b783f7179e0bfc63e8a30814f10141f988ed014e043608683f0814f23b40538e1711e1029e29288ed027e12141b78bcf1aee215c5188b430daa0ff4053440587e633fa1fbc2950576350c2f18489163e31542bc84870136161c2c08d39010d0fce0cc88ed08f604fa1f8c8ed192223321f5cd6916fd0f9e3518b9487c30dbc72587670b1e3a221ecc47108e6238a1b2c36501f50f5e00f8134879b08b433843c989162f8a1e3c5e1078d0f0e2f083c300f20f1e241818118c6120450343c18a4230d2143c4830a922a0c14341c3818e070a1dbc82f129e23043ce894a850f153c14343a78952388a1c5c5630ced0dce15e85b505ad0dc62cf85a31d6235221b2c8ed027d01f6009807c86af130463f42878a5a2f5a0edc28703b50ca625d8e44825b0ba41db407d80fa04b2190c5210d11002e199800a8617053434743058aa2355a180ce1f06450196047806485f3365473842f3881a129216bcd931c6209ba165c3651bc10a7e0de8bd88503269c06587c2830723ac6df881a82ff05fc0c14217808e36b416e41838306085a131c36f079e343c0e7802307d6119c05c8d3284bb2a9453f864d1589096e1a8844c84af290450f831f13fd075e0eb8287017a008a124c14317b908f62d08d7c8103)) (q (ReplayFast.packedGroup 6 0x13dc00a8cff007e00dc45784f1114e23b4029853303f203644558cf510ae08b425585b91a3612140a3808d089a10942d08b6b1b5229c438f8715008a0f5407380d481b314cc0b7408397e200dc45788ad007e346c10f8053021e13c45c388ab053e28c201bc4fd114e22b401f801519fe13d401b8d01033a27e45db885700a6397445540378b2e00fc2ee85d10dba14cc01b823f00a500fe01f806d802a33fa01fc0f100a6020c51885cb00da00fc0178501114e1b54457403f81e2014c2e5803f005e229a01fc06d010628c407880531c32051c2d2829910ae08b412f84a90a061a6418f83090606140445785c11a26195c3cb871f034a084401f81b90d1a1c5432a8ccb0f3101b60418a3101e2014c70c81470b4a0a6442b822d0b9600bc45384a918ee06b40d2806d0666141445785c1167e1b5438f83fd0d1a1c5466583dd07be2c8401f80410f2d01b607880530b96050c03688ad005e229c14c8857045a020c5188c77034a06b4254821b1c32051c2d2825f1a361a6418f81ab01b21d8c3b0815505fe060c4558037095a1bcc37486fb0e1606620aac4a90b4a31f45a786e507ba0f7c36785f1195a139206cc699010628c407880531c32051c2e588ad005e229c25485a50532215c11685cd1a3605dc45585b501b1051e0c9846f08e622420a1c0f100a6386403680831462172c01788a7028622b40a388af0a0a1a640aa85a51ad631f41838193840221fa0aac5cb010628c40788053005e229c0a188ad028e22bc28285af09520a6442b822d0b9a346c0aa80d983060bfc06c8b4f07aa0cf20aac083146203c402985cb005e229c0a188ad028e22bc2d784a90532215c11685cd1a3622ac01b85670e121bec38a850d07aa0d7c11b8dd6828f346c2cf8e790ad61b5414688aa828703c402985cb005e229c14c8857045a346c1b58e1900da020c51885010a0622bc34c832f089a10942cf8b3f0daa2b1c5c48307028e0702078c06d010628c407888af09fa140445388ad035237fc5ff40f180da020c518859f0b8223b439288a70c06032427d88ac8193346c73e8d5301530744455406d9a02330429a82bd0b6a0a5442b829d00a603240418a310b96346c22c806d1156365c0d3406d8b6a08b412f8509037e12bc0548abd04c6143c1418143014a1bf43808155025219f4336863f16ae36dc1708611056a01b4102806303d9020e68d80f100a60a641b585cb0b9e38642e684f109ea229c45784f309ee22b421285c50e3e1c9437386fb0c0605bc45584ab18b20bfc2438199065614d4262808318c505be68d836f179d03c600a84f519fe22bc47684f1114d032614d8cfe817b03243ea8871018e24a2042ce9505f629a45d080bc8103108421b820c805f020425d808509ae129c27e84ff09f613c40178535111a3864134819f01e216940b784de805f020425d84f109fa021413484fb111a00bc2398a470a6e2922017c081097a13c427f8589065a064c25d84bf183e021427e826909ae129c27d81e3099a3864446819f15aa2a9c560802f032a06cc324865302de137c27185a7194206e20b7c6f30dd21bec385847302de066452441cd883e31ea0cfc473033d064e298859917cd0216278808109ae12fc25d85890b2213ec042800f01060b2a042c59913f5020e02d816b05860b246ce81f3170e019c1388087074a2f4a040c4fb09e214c42cc85151caa0c5402d85d1053a020c042832903e2019c0c9800f0ffe369401180810b6a021c2ca82c9016e09e20c9ce5509fe13c470c8d8109fa064c0e6849d04b507360f08e19039a10920f0c88d04d2386443b80f1038f0c7c56641939caa13f42788085070213fc6338193094a22ba0c9c88d04d238646c0811f10ee03c418f8a9b028e2a1a078c473144102160c98e551c3213f427f808519622bac3ab40eb982e332473a40858326011c04280830b3214c42e884fd03e60a7402d8483010e072c00781cc810b07cc04184ff1c3213f40428453008e046c133826e810b07cc04185991caa386418a851509fa13fc00a808509ba011c0758e2b0b6a3652075c05b01d6305c043826f038e03c2042c4cd0109064e72a84ff1c3213f4266842504b6021612e8aa503262ada041c5990a6239542e882991c32016c27e84ff099a02140fa81f3055e07840c88083010a0aec15c825a85770aec212825c8577020c04282b9877e11e46bc42af86d20e845f541f5855e39541c085990a6217440f884ff0652020c03d808509e2386414c829d00b60c5428a84fd09f632c40fa800f059a09a415c8481031d0ae62528425159227cc4f889e313ea05dc4e341f58b321ffc6d281f50b6a1aea157ce551c3213f4240825a84e71e9c010878e84e30e7c7504243823e36220efcdf91c1e09cc157837307d2077c15783730b76090c15e8270855f33040bf8a7684ff0af423e8e8106e509ce14a8e6684cf05ac60b4263837e19e45bd424183523a4c5bc423f849e3a1a106c87308e627da104cd3505863a5a101c48109060fb404341fb882a139a0d7c52f19b506662b281990a19043e737831503f50366009824516bd023604685bd0fde115455b825f18ce29fc5628aa504060832046c2fd0b6a0364663810f047e11545298507156e15842ef803f180a2b346338db3162629fc5688a9d158a0f041c88209183e023455f410f889e) (q (ReplayFast.packedGroup 6 0x113a024ca7902020004026804786ba0d3455b8429156100a606e8a84800b0014545810102062a140198001020e00a455b4045800232c455780b3080231bc1ae8ab118ce2a7c5558a7903d22f42002c101000200145428109156e2e2c009802986ba0132002c1010156005406f4003802a0372000c09d1532001403b809714f2000409e814515262a1405c8bcb106900060008aaf013e2ad404b8a791556023466786150d2e2e4c55c85d9013e2ad404b8a7900022abc66786110c8e2aac0028029013a2a6406185910b1a0234044807714de2ab416e804505a201244318179146e0b5c54580e91071000604e8a99006a025c53c8001156e000c1a98029000a023402280ff151601d4023877c808b2aac54c8aad05ba2e42001c00500ee04f40a28a9301922a12000c09714f22aac0028029013a2a64061808d013e2ad40448077093201c409e804515262acc0298133071e019413d828b0002000c6178aa880e302a404f8ab500e2027454c80050052030c0b086430c1a025c53c808900c5030e0a8814f155a03fc54540a9812e29e40138a9e80e3027454c8029000a16442c6807714de04040838a37151501160a2804480db2acc02a873680a700142c8858d0b2601e453781e303ce01c2014c06d00a62abc2008005011a027c55a808900ee025c04e8029155629e454c8ab1009e103c20b8ab71516126401e814f018601cc5428ab9006602a4307862f064a2a4c064cbcb19a902a6002858d013e2ad45378ccf178e04f40f181e715262aa40ed80e280db027454c80291562103c20b8ab7020e2a2a014c053155e025c53c8029013e2ad42008baf0d661b0430680a880a7027c55a805307260e440368ab880e335cc5544053880201c455b840f08222a2c03a8ab1011a022404e8aab1532053c004820700a501d6002809d00ea2a62038c071083600142c68593011a027c55a809d15562a6424c80c908320bbc1a1832d09b617642a38ab88193027454c809714f22aac01a8401000a16342c9808d013e2ad413680b5082e2e9c558804902262a140a2802512ee2acc6d1819b0ade07cc405407b802a0382038c071013a2a62038caad08020014046808902da054401a8aab05ba08140388ab7081e10445588a8b001201d60818a85002a02bc121407195560b441028151012e29e40278401000a023404f8ab500ee01d424c8071020204240838a851516105c5a88ab10ffe0104172830080e3013c0d8875100921cca034c38f156501160348a84800b011455b808d013e2ad40448077012e027453c8a99093201ec5578005028a04f45428a9300d239245598459071e0f9c6394005812e29e404f8ab500f62abc0028ab1008a2adc04e8a9909322aac0468089199e184430a86470d2e0ed45c9807115720584083834d0662105c545407b800a2ac403d8a6f05de0d0c0fd832a800b027c55a8391013a2a6404b8a79008a2adc04680770f561b2c36486b50d82183464f8a8501520014191840108062a2c0898e828153025c53c809d1532327c542808900ee018c054813d08b201f67248a92808b0324558809714f2027c55a8aab011a011455c8b930d92183403e40458082027c55a8391008a027454c8aab009e1cdc305807c80a7014c55c40d988022eba054c08900ee327c0318c69015103562ec8ab8819301ec537840f0692083c602408d813e2ad40468ab715560ce4558833b155e321455c820707260ccc04e8a990932025c53c804f0ac602245e48a8b007a053c2ff40a9950a01a4559408d811a0ccc71e80a91571030e0a28b531a4502a604f8ab507260234199808900f601dc6fe840f15660cac02a801f002e304404b841315322aac53c8a8b00fa081c01e814f16cd023604f8ab501122ac404b809d00820e445558a791532013c03e860d00a62ae41038619010705340a78a931516046c58a40539556010404f8ab50722027454c809714f2013c03e80530c1501f65b88a9e80db32145584069827a2a4c056860880a71cdc022c5d9155900fe08a8e82806f00dc24b8493170100de65f84950e21008e01b88ad0046210c68d803f008a229c2cc852f17e217442f185dd1a0222bc2d1800f021e070c02985351ba1011600a8cff004600844578597007e17742e8853300a606a436e88ab188a210a01fc03f0046229c01088af0b9e005467f8d1b0a0a13d40088045090a051a022ca310952008c42185a70456011433f86870d221a7c2fe83dd07be01a467d805280d3008c421822b1a36116414e82991a02215c1528cf91b822cdc6658bfb05aa06b40d28d5103b901162548699006e22b468d86e10dd6134426784ad03520bfc455818100a500fe2e58037115a008c4218d1b005e014c27884ff09fa28c434c88af0b4e170439286030192340414a836b090a0cbc0a3844d084a071a01bc0450046008428088ae804700fc01185e5115e00dc0298529114e23b4036404589f6229a01bcd1b007e008c39d852b0a9e0b8c2448a74804700dc45780451462167c2e087250c061c7c456803f002a33fc0118053049e229c0648e671a01008e01b88af008a28c42cf85c10e4a22b401f8d1b0a66020c45386d504420bfc4558b8703fa016c171836f07c2072c0e7818300d20dac061807d0045020e01b88af008a28c42cf88ad1a3616644fd8d01010639e40548c20808b) (ReplayFast.packedGroup 6 0xddc55783fb1b8e32e4545401d801a2a640018a85028a002455b807d02d200743128088803b191404b400d956e000c5428005000229bc01282f700c22abc1fd805f068e2ba4576800d009e1004545801d1526327438b8324803b2c74260805d02b2028400e829303aa04e202fc02500c20e8c02f8003150a0004537800902822a4c53480631b3e119464c8265161a3a1471c4063998600765fe8b0b00ba007400980b904b2367a030c343015d00960128aaf06ee0182012cab1156e018c0378a8b0806000c54282e7066e00940308c6d15f20e642b68ab880df2adc0018a85000a000408b804d006a338c557406386b60182012c3fb004a31d4359406180062a140a48008809f056c08b8ab700062a14002800114de2ff40268035153e005427884f5155e10fc1fd87d50f3e1f8c19d81a9156a0de43c9893d094500360018a85156e0ddc55783fb161611640018a85000a105c2328a8b1526054c1f14009953e000c5428009014a2a4c02c80a31516003455a808f004a00140008cb11556046c08b81e917462adc54c8613093201841c185fb00de2ab41128bb501850026006809b006a00241a180ab17f9002655a8ab1072200340278ab7013602c40478003150a009400280630c1e1854312869701a20ed420e835500120832058c33901622ac204dc04f156e003455a808f00062a1401280051566018c30786150c4a1a5c068809b067210c45588b01190a2aac061c5631571026e0068003150a009455a8ab7156600d404780630c2a1a5c1c7805f076a10744bb8ab105de0d0c395404f801a2ad40018a85000a000457e8cb11532046c545814f092e2dba006cab500062a140128005155e333c30786b50c4a003419d8ab701860ff4068400d956a2abc667860f0c4a1ad40028003150a009402f809b156e00341fa80c3019e013c558834b081e0932027cccf0c1e1aa435a860b009e01041738baf03ee0c3c15885a5034a08bc5b640c380062a1405180a515162a4c08d8c6f01660364558400d999e183c312808f004a2fcc00680d08137333c3078625011e0fec387800d17e502361a88dfd01c200261be8a79011e030c1788ab1072210040018a85000200d4026808d156e002408b8a99193e2e143d5400988022ac402e8003000a00045458c8302460e9461381ff001230b40ab8a93155a026c720408d80062a140028afd02362a645458c9f029e023430540c388022ac40018a8500020ce455b837d15fa32c453c8a990236327c545860f0c5e348a058c333015f0bc45fe8035191102b60018a851a46381c31640a986ee0dec0548aaf14f2183c308862f0c8e02bc0568a92815f000c5428005014a0ee4234830a815b000c542816508ca38fc20084111a462a2a044c003150a04ec0528005156e1c3c04440a980062a141bd8c9f14f1025e5558003150a02940a6863b025211640008b5b012e2ae4002809100f605ec556821501522adc0568ab105ee0d1458e8c1509822f12056c14d00a201041cc8e42815312441bb8aaf00062a14052839b000a01f438786230d62123c58c840115620e646364097800a0864555807b155902261bb8aae80fb05b4001841b02462a2c54280a5000a2bac557870f0c4618ac6f1832515621004719407b8122185a036c003150a00141c182d114f205f41be806d0c8100ce01982ef06821cb2023c3491bf900ee02a838f15e500ce1a68b0b00e1009e1a68870800700cc0018047009600ec5588023004e0ea4057801f0026006400e8a6f065a0cac12c8477163a01c2023c033016202bc00f803b156229bc1ce834709cd00ce019807a807700ec53c8047012e2a2a023c001007629e438685330046032455b8027155e0cdc00284031c3208341e28ab5070a022454980ad198500ee011803b156a0f1401380c9156e2abc19b86368077032455b8027155e0cdc01184910722023c1da86cb17861ad46e68a8a804f009c0618ab101c62acc1ca80df156a0e0453c80c9156e008c2488005069e011c5898a8b1532100c04580a9041a04f423b847f00f9009e06f8ab5070229e401d802309220014199804716262a2c00a8a99153e2aac0a7802703d2018409e8cd51525038e06f80e186ee2ad206fc0c31562032455b800507220ce406f86c71786000c08e8a8b1532100c0a7808c81bf030c55880c9156e000c08e87ab1531030e177803b0686030a064c11f0005030e19680ab89e22e72034c37d00d20ed2054c14f14ba100c0468640813b15842b68aab1572081c5b2409781560054716408d8d6218ac191800d01d902265698bae80eb1004396407199ae0e1a023c11315d500a61b980fc800b00a455a800515320404000804700cb0d64250818d04763662023c029156a0d6c0238ab700522ad40028a99020200046d9804d150a004c00a8105017a2a2c221815b01f216b43c7404780522ad40808047150a0d6c6d94047800a2a6455b810515fe2a2a014c047000a2a64080800114de014c0238005153204040ae815b04de319c28284ff002a09cc0144053836e2dd2024c35d18cd011e0238aaf02020004658404794f2023c0808001008e0ccc19a8ab1009a2a7c00b8aab03d22dc41d58613157217ec1038e36808f29e40248017153e023c080804715562dc430786150d6a1a5c5c98ab907562ac41c88429175e0ed455b84010922)))) (q (q (ReplayFast.packedGroup 6 0x2a2c0058403156e048434a400b9562003455982ed072a2a2c00e8327001618b43608363095e31a422c863305c237240038a990002057c0128cc91552009c2ec8aad00622a4c09a8e390026007c14a85a880630b3c29a800d1566118413e85a704c22e6a012cab1001a2acc176839515160074193800b0c5a1b041b18c690c660b846e48ab918a2150c54f802508be2a4a013c0071532057c0008030804b01040068ab300aa000c54280a305da00ac2f88191000e2a640af83950d820d8c2848c6908b200040128aad02ae009c018c18f0e32127455a8339156d009e16782b304f604da012c2891b39002e0068ab315622a2c176839500062a140518041000e2a6402a800500023684077832512a2052c12f8a93155a2a7c015800b06c61b0c2f981951552315c1448487026d002e0008059176a001c54c800d14de1424005401d80062a140068ab305da0e540038a99000a000453786b30d6e1b04318836301de0c944a8850904be2a4c5568059176a002e62880bb18060a2416d85d702cd001e0b6801d001a2acc003839515620e3c55a83971572000c1a3800b155e009420b8330804b000c5428ab707f605b40028a8b0246028c633873114f1002e0138aea800f00740b6800700162ad4019804714f1002e0248ab9003a001c02b8333004a2ab40a8816d001a2acc02a80030002002c5578aeb024605a45e48cc915622aa410580410c3e17ec54f8cbb1555002e0248ab9003a2adc0038333004a0cdc558800b066229e42008417015a2a2a003c025155a015c003804f0061001e00e8ab702da000c542803d000e01045458ab100a200cc53c805f155e0fec02e405180822ac401e8a8b156e000c542833f068e2abc1fd8758806300945568151001a2acc02a80010c3e1afc2fd864100a229e4018806b03c62d74555405182a2000c5428005028a0182024c025155a054400e816d001a2acc0018a85000a084c0288aaf009229e4045814500662bac091833f156201045ea864100c301ec555404980a22abc00e816d0092011c030404980a22abc0128aad0426007455b816d0006017c5588041009201861c08ab480930034559805501261264024862080bf0d0c5e4825480a3009400e8ab700062a1400283fb00a200f4003804115162ac43988a79001601760068ab305d2000c542802d000a0c3435286ab0d46189c1b080d108b204ec6738a9280a300345598055003a2adc0128aad02a2084c0018a8500a20cdc558800b14f2022c703861880170ccc556801d156e05b40018c6702462aac16e8417169a0b4427a800a80a3007455b8025155a014402bc091155501460068ab300aa054410982e900062a141fd802d0c361aa4186402580062a1400e8ab700a22abc1fd80050002009455c8b05176a29e402c8731014a2a4a012c05102d60004012839f182e00345598aa90a162abc5558a9f181219943628a4a80a300940b58001073e305c5548a9f155603540ca800d1566000c542850b05ea0e0453c40498d2e01a2012c03314f2007455b8ab50932024c0b68003150a011c0248ab100a22abc0128dc480a30d540b6801d006629e455a8093156e126402380491562000402b8bb5157200345598aab0ac61f6c74e86b50a0237242008e3b084901260008057176a2ae40b5800d15660ea40288087182e07fc5548aab0776158c366812d0da22abc2a282ef06862e32023cab700060ccc19d833918ce2abc55880279792048a00ec00d156601540018a85000a00745588041072a0d740138047156a00cc049833514f2020c5578c6702362aac54f8a8b014601245568b051572081c2b18ca9063e3102024c093001a2acc02a806d07660122028c00d00022c140b58c1718a1012634987370cdd011e1ae800d1566007455882ed072a010402a8003150a0004537839f09360f4c041856d15562ae404882070c321b043068363193e314453c80310ae207c4035403380062a140a28008804f0d7431b401d800200742078032803b0ea424d834507a613cc603400d804e29e400e8a9900062a140a2800901520032013c0271562011c0064027803a2a641bd8ab500062a140028027152601440a6813b00920e9402e800103fe021c0b58aad009f081455540498722010404984970e25009e1d2800100ba05940438465198638e4009806b058a04aa00ec00d0242007453c80490019007600e8aaf001a000c5428027080204840278ab100be2ad4004808f175e0e4419a81410d6a2a4c3658b971bd9017e090839b09420d6411d8ce4809f009c207800c804f00340018a850002009c54981410012048403240279606003200ec00d00062a141be8a79011a0ddc004814502822a645818a92801b003453c837d155e0dec55a8ab700062a1400e8ab11b8a1a9435486b10d9637345d787ab1516100454c8169022e00a4583401d801a29e40278003150a2adc1be8aaf07f60dec55a833b06fe007454982f7004e2abc55b8ab5067601440018a85000229bc09d8a9902be187408b8a8b007a054c1a683ab155601cc55c404f801a29e40008b62803b003453c8ab700ba000400e8ab5074a11940b2808706fa07fc557833b198604dc009801f017201ac7208bdf03c62ed455c8aab07260e2a012c6a90d961eaa00ec00d06f629e2006cab700062a14002800d15320514004801d1526) (ReplayFast.packedGroup 6 0x1bda001c0150032000c25d81af06e213ec00688b3079a00a4097847d02e100a600c84fb002a22cc2ab85bf0e3e19ec12880550345003600a800901f6006400184bb035e0dc42e0871f0cf600243eb8b3700b200640018009002a008c43a847d008200a406b85d9047a101c74080e9001901662e0871f0cf62cdc67c868d0a6a00246df8059184207942368249134d01662ab8019002a1e4402ac17f042d014600c80230b1201440c4818718160c6c18b804c80a3175c16e401980320024027c02101ed0126011847b056d01162e28e190089011e2cc82f8807701242fb4037890203aa018c501003b317c01b80151262007401880050bba165c011847d0b8e28543ef842d1c4a22044d387a302e62dec3408605022100de00e803100ae008c2e38005060e17742cb8015004611cc3c18e5b087211f4712807f1c2630fc1ff4031802a00c401b88bf043e005400283071ad631f427a8948806f00140188307006e00ec37686ef0dae1a0c02387950872032c66883fe808f171c011403b800a0c1c63e84f511f100de002830709a900c600a8931004e238200ec03b056e133400a801d1262238401b84f5033a289c12089a6803b0074113841b000a0c1c02780310af615f426786ed0dae0ffc0118047045a032c140819d0f69011e00a813112110076266801504be00dc018822b0466007201bc015006e24c2018c005002a013c0188047004613d423e89491c5224fa023c2270836001402382528063001423787f708fa13d40184047800a11bc0d488f509ea11f447c8e2911dd00ee4fc897c806f014470089a680631fb471487fa804f087c127823f0d36355200ece011225001600286370a063172005c47310210016002800b09fe1dbc00dc5e1005d002e002800b00ae18dc011801d004e0a64010801b090603cc02382e31799009e00a85c90b821c7c33d8e1116f6012c3d187831cc6220200eca2508e62272005c0550015001602a801d004e283c27f805511fe27b410f8775000a015c53181a90062264c1158cfb0e46382433f867b05460ab415582690cd61bc4301869b03de328c04580370a6a15442b48a670956143424b803a806f355c52f8175114900c647f81a9006e00c40de81eb0cd21b8c5ff8cf504d100de47f8535047d009e00e800500ae00dc4768637004e14d427f805913cd009e02e82c318c613fc2f088ed13ce009c52b405d91da003c28484ff13ce262c02485a3043e23b43b9827b1676180464885c1184215ac0d08213055a1c7c39483930cce1a8465180930c3e198c0e28be1028a227202cc21f00ba308201bc8dd006e13fc47b4037803a00146638020800b015402b8637000a13fc47f8a63137a06a41168058800b015c31b84ff00c223b44f3821f000a29842d8803701ea017c52b400593721dcc4f38057000a2892030c8f711a6018401088e10e8e008c2e483c3014d018647d88e100461724745405f8dea170202ec03701e90016024822d0b3e2cfc2378601184215ac1fc82a9054e14f40028b88803b015c02a801d1cc9002e00588a4803b13fc00e8a6300ba2274030813100bd018644e812500bf11c452b405d80ba012c3fc405d93163124512401d803a00844c9822b11fe06a402ccc7709ee09a200eccc10a6a380402c88ff137a06a41168b7918ee19fc13486f11bde007202cc8ed102211cc4704057802a03ea02ac5050c6d014e024821f1a7a2b64651853f1956024c1d880c080a328940108a2d1ac628940108a2d045a13d45138e0911c2013c14e83330a662492027c2270896008a01ec3d10a5a019c01e40498012012439e846b0e71012623684730eb9011e16281c90b520f5c148404580120104217842b052e012c43a40418626235201eccdf071100d600a8936806711ec14b40318b6a0822016c24703ad00a64728022804f087c01b40258bba16ac0b1401f94b62a32003c1eb1ca6354a001c5510b62000c003401d9d36299a00cc27f0045004e235889e801b02f4501831f0f41002e2398a2c801311ec01140078b32154406d85b10972148c11c8ced075a37746b78415051d00160498af28007178c66240018012004c1a182ef000e2a640008035009a045c545807500062a14051800d1566002c55a838f00aa00146428ab9153e2aac10380950ac619d437f815715522ab41d48c5680270034038800b8012001c54c834700161284090823b15cd002e004834700162bbc01a80aa80172adc0048347073a001c54c8003150a001455783fb00162a2c0ad811715fe2e0c633847714f21dfc67381411525002e55b8aaf00120d1c1ce8007153229bc54f800b14f22dd43f582768017000c54280a3007a003455982e9005a001c54c80550026002c2fb4013801a2acc1748003150a0fec01680130622028c0038a99000a0694069800b0c51004e0038a990d5a002e2fd809d15f10026005800715322bfc00c8ab50026001c54c800b02b62ac40068ab300062a140008a6f0922045c0298a790012023c63c814106662a4c022806e8033001c54c849f000e2a6457f800a8027004c20080071532002c0ad8a6f022e03f40cb8003156e001c54c815b001a2a140028001031603f40598cf716721b6c54984670f1e06d450581270a95004e20080071532002c0ad80030002319408c8019016e02d4014808480172ac40038a990002)) (q (ReplayFast.packedGroup 5 0x16004824504e9000e011800309f6002a001c0090bc2001c001800d002a002c5d582a10586176c29a80450e4a180c23d80050092003c23688e11aa628aa007c80d1aa6222a002c00b08fa13c4022871d165611ec239846b000a223c0e6889e801711ec07b800d008a1c7c00a847b01f6093c09f4007804211ec07b84fb08f6317c00785e11756000c006801505420044003800a80230d5c1428304801700342f0847b0006002400a85c90b821c7c33d801100262934005401392be043448f401188f600342f080030012012452688e0800f000c00680150bc22eac150800f097616642928bbb00120dc460d8cd9062a091c2ca83d508d6170438f867b09f600840078015000600342f0847b0012012407d87d7000e293459b822b0056203447387450e2a08c425984b1194a00ea006c5e1005e11ec2f0800d0006004423e8bbb078e0f2c0338009008a1ca43508527071a120c03c822305e2004c1518e690bb5004e2de801302da061413582d50fa5004e1e584a506a60312008c47d0bc200bc00d80130096003429980110012120c00c82c905ad0066240853308f637dc04340138026003429980110032042a00dc00d0a66004400c80130b7a0d9a008ce1b0021006624085e11cc214cc241847b04060efc0338b730445004e59a800d0a9e1204143848308f600f4043400d804211ec00d80f68013008c004847b00ad00260048029003216cc2c4800d035e0202006c5b5004611ec00c80290006002427d800d0b6216743eb822b0e42312464685c30d3a1c2c066871d09fe1a145fd8235002604fc43a8053056d00a6011847b0b5606ea007c003001d00662d581d30046002427d80030b5616742c485b10b821c747578015001a16d4024800f0bc211ec2d9858b054213fc00c87d701f6306c2918cd90b821ca435087250c061c7c33d8b37027e02fc18a8e0f1946354c56c816d0a6a0ebc2528c1308a6046c01640199656287c4598a4112f205c451582571866388a003c5c10e3e1c943338603000e2cec3eb4007917a001c459400d8046006c004c02308f616ac0dd802308f616d402740038032178c0178e190046006400684bd0e7e000c00485e31756120c01482bf077e2c2426b8bd28053006427d800d0972000c25e800900a2178c2978de1161201e401c849f05b9003600c852f09fe008c26c8cd9001a12040c38216801b178c00c852f0006008c241873f001216f4229848114b2026403c804c800700640ef8e01003212ec00a80510a5e011c60d81af0bc6002471c8e0f0b3216f416780030bb6145c68582bf05820e941bb837d03b2376c16c8a7307ca0fbc17987d908ae) (q (ReplayFast.packedGroup 4 0x8c23d800280031be424e844b0bce000403c8dd300021be400484470902112c003847b000a2dd41c6400580f214940388375002e0132000c6f90012111c54084830902021c225847b000a13f400582df0001002e633804304960e32004c49b0df100062358000800f16ac00381f308fa002423d8483006d0026003805b08f6141404f80091c8d000600080488013027c02185e700ee01e4299802f044635e41b6831c800f171c38d4005800a000e00181ba800b140427e801d01ed000628080150896111c31b8445000e11ec0188005000224bc6ef84f5180a00d418f800f120e009400a891108f6209471c81271529000627a800708f600c4280844b000a00242238637088a106c602800104ae287c52083db001e12a44bc8025001626c2000c00708f600c40048447088a3014000846d03810006225801501ba111454380c70e3621fc53e8ac3154600040078de904363252005c22d0afd00262258032800b14042238637088a001c27a8c050012002c00681a9000e13d447384a908f600c42228d2b11be111c602844b08360054019800f118a120c002803f0f222a1a002c637000a373c114857e801f097c074801e801b005449d88bd043e2b0a004c015001224bc18f80348017111c22284f5180a2a8a004c257004e0872003c0e50045) (ReplayFast.packedGroup 0 0x230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19711 : (runProg 6 (evenMask 217) (s19711,get4 s19711 0) p19711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h68 h78 h84 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4889,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1132 7),(R Z5670 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2189,Z3333⟩,⟨⟨(R u71 Z330 71),(R (R Z5013 u78 78) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7058 u28 28) u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 (R u111 Z2435 111) 127),Z3569⟩,⟨⟨Z546,Z5292,Z546,Z546⟩,Z1714,(R u116 (R u84 Z2710 84) 116),Z3809⟩,⟨⟨Z791,Z5475,Z791,Z791⟩,(R u102 Z1963 102),(R u121 Z2949 121),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4939 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1202,(R Z5759 u106 106),Z1202,Z1202⟩,Z2245,Z3390⟩,⟨⟨(R u71 Z369 71),(R Z5032 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1547 u78 78),(R (R (R Z7502 u28 28) u82 82) u92 92),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2498,Z3619⟩,⟨⟨(R u68 Z590 68),Z5345,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1782,(R u126 Z2800 126),Z3860⟩,⟨⟨Z869,Z5513,Z869,Z869⟩,(R u71 Z2013 71),(R u57 Z3021 57),Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4958 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5780 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2261,Z3469⟩,⟨⟨Z443,Z5203,Z443,Z443⟩,⟨(R u127 Z1589 127),Z7672,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2544 121),Z3663⟩,⟨⟨Z657,Z5383,Z657,Z657⟩,(R u116 Z1847 116),Z2837,(R Z4096 u78 78)⟩,⟨⟨Z1044,Z5567,Z1044,Z1044⟩,(R u102 Z2059 102),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4817⟩⟩,⟨⟨⟨Z268,(R (R Z4981 u78 78) u106 106),Z268,Z268⟩,⟨Z1353,Z5823,Z1353,Z1353⟩,Z2313,Z3522⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5269 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R (R Z1657 u88 88) u92 92),(R Z2635 u52 52),Z3756⟩,⟨⟨(R u71 Z742 71),Z5437,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1893 u38 38),Z2878,(R Z4561 u106 106)⟩,⟨⟨Z1075,Z5622,Z1075,Z1075⟩,(R u57 Z2100 57),(R u127 (R u126 Z3293 126) 127),(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4923 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z5677,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2212 u47 47),Z3341⟩,⟨⟨Z334,(R (R Z5017 u78 78) u106 106),Z334,Z334⟩,⟨Z1487,(R (R Z7133 u28 28) u92 92),Z1487,Z1487⟩,(R u127 (R u111 Z2443 111) 127),Z3579⟩,⟨⟨Z559,Z5319,Z559,Z559⟩,Z1728,Z2719,Z3827⟩,⟨⟨Z804,Z5481,Z804,Z804⟩,(R (R u102 Z1974 102) u110 110),(R u121 Z2955 121),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4944 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z5764 u106 106),Z1235,Z1235⟩,Z2249,Z3418⟩,⟨⟨(R u1 Z398 1),(R Z5037 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R (R (R Z7568 u28 28) u83 83) u92 92),Z1556,Z1556⟩,(R u57 Z2509 57),Z3635⟩,⟨⟨Z621,(R Z5353 u106 106),Z621,Z621⟩,Z1792,(R u126 Z2809 126),Z3864⟩,⟨⟨Z882,(R Z5544 u106 106),Z882,Z882⟩,(R u111 (R u71 Z2021 71) 111),(R u57 Z3034 57),Z4794⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4962 u78 78),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u121 Z1280 121),(R Z5786 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2286,Z3488⟩,⟨⟨Z453,Z5214,Z453,Z453⟩,⟨(R u127 Z1597 127),(R (R Z7737 u28 28) u92 92),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2551 121),Z3690⟩,⟨⟨(R u46 Z670 46),Z5392,(R u46 Z670 46),(R u46 Z670 46)⟩,(R u116 Z1852 116),(R u127 Z2853 127),(R Z4329 u106 106)⟩,⟨⟨Z1051,(R Z5608 u106 106),Z1051,Z1051⟩,(R u102 Z2070 102),(R u126 Z3201 126),Z4829⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4985 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1364 u28 28),Z5850,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u46 Z2351 46) 62),Z3530⟩,⟨⟨Z503,(R Z5273 u106 106),Z503,Z503⟩,(R u1 Z1666 1),(R u116 Z2645 116),Z3778⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5449,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R u102 Z1900 102),(R (R Z2902 u54 54) u64 64),(R Z4579 u106 106)⟩,⟨⟨Z1088,Z5628,Z1088,Z1088⟩,(R u121 Z2125 121),(R u126 Z3303 126),(R Z4865 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4929 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),Z5690,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u111 Z2222 111),Z3376⟩,⟨⟨(R u7 Z342 7),(R Z5022 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1497 u125 125),(R (R Z7297 u28 28) u92 92),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2454,Z3594⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5330 u106 106),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,(R Z1737 u38 38),(R (R Z2744 u54 54) u61 61),Z3832⟩,⟨⟨Z811,Z5485,Z811,Z811⟩,(R u7 Z1984 7),(R u121 Z2962 121),Z4768⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4948 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1245 57),(R Z5769 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2253,Z3427⟩,⟨⟨(R u65 Z422 65),(R Z5043 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,(R (R (R Z7590 u28 28) u83 83) u92 92),Z1574,Z1574⟩,(R u57 Z2521 57),Z3642⟩,⟨⟨Z644,(R Z5374 u106 106),Z644,Z644⟩,(R Z1816 u67 67),(R u126 Z2816 126),Z3881⟩,⟨⟨(R Z886 u20 20),(R Z5548 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,Z2036,(R u127 (R u121 Z3055 121) 127),(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4969 u78 78) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5799,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2291 u106 106),Z3495⟩,⟨⟨Z462,(R Z5225 u106 106),Z462,Z462⟩,⟨Z1614,(R (R Z7759 u28 28) u92 92),Z1614,Z1614⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3703⟩,⟨⟨(R u7 Z713 7),Z5410,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u116 Z1858 116),(R u127 Z2862 127),Z4421⟩,⟨⟨Z1058,(R Z5612 u106 106),Z1058,Z1058⟩,Z2076,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4835⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4992 u78 78) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z6554 u28 28) u92 92),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R u62 (R u46 Z2364 46) 62),Z3546⟩,⟨⟨Z522,Z5278,Z522,Z522⟩,(R u65 Z1692 65),(R u116 (R u84 Z2696 84) 116),Z3784⟩,⟨⟨Z768,(R Z5466 u106 106),Z768,Z768⟩,Z1911,(R u116 Z2921 116),Z4624⟩,⟨⟨Z1110,Z5636,Z1110,Z1110⟩,(R u46 Z2141 46),Z3317,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4933 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),(R Z5755 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2239,Z3384⟩,⟨⟨(R u71 Z362 71),(R Z5026 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z7413 u28 28) u83 83) u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2472,Z3614⟩,⟨⟨Z579,Z5340,Z579,Z579⟩,(R u102 Z1751 102),(R Z2767 u125 125),Z3840⟩,⟨⟨(R u1 Z828 1),Z5495,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1996 7),(R u126 (R u121 Z2996 121) 126),Z4782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4953 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1265 121),(R Z5774 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2257,Z3443⟩,⟨⟨(R u65 Z430 65),(R Z5051 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1580,(R (R (R Z7596 u28 28) u83 83) u92 92),Z1580,Z1580⟩,(R u121 Z2535 121),Z3649⟩,⟨⟨Z651,(R Z5378 u106 106),Z651,Z651⟩,Z1823,Z2828,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R Z938 u20 20),Z5560,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2054 u38 38),(R u121 Z3059 121),Z4808⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4973 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1337 u92 92),Z5818,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2295,Z3505⟩,⟨⟨Z480,(R Z5248 u106 106),Z480,Z480⟩,Z1635,(R Z2611 u82 82),Z3715⟩,⟨⟨(R u71 Z733 71),Z5431,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u68 Z1862 68),(R u127 Z2866 127),(R Z4473 u106 106)⟩,⟨⟨Z1070,Z5617,Z1070,Z1070⟩,(R u57 Z2089 57),(R u127 (R u111 Z3257 111) 127),Z4842⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4997 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1393 u83 83),(R (R (R Z6961 u28 28) u83 83) u92 92),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u111 Z2429 111),Z3563⟩,⟨⟨(R Z541 u67 67),Z5287,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u65 Z1700 65),(R u116 Z2703 116),Z3801⟩,⟨⟨Z779,(R Z5470 u106 106),Z779,Z779⟩,(R u102 Z1953 102),(R u57 Z2945 57),(R Z4735 u78 78)⟩,⟨⟨(R Z1126 u88 88),(R Z5664 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u46 Z2149 46),Z3325,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4896,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),Z5672,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z3335⟩,⟨⟨(R u71 Z331 71),(R (R Z5014 u78 78) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7072 u28 28) u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 (R u111 Z2437 111) 127),Z3570⟩,⟨⟨Z547,Z5293,Z547,Z547⟩,Z1715,(R u116 (R u84 Z2711 84) 116),Z3823⟩,⟨⟨Z801,Z5476,Z801,Z801⟩,(R u102 Z1966 102),(R u121 Z2951 121),(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4940 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1203 u20 20),(R Z5761 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2246,Z3412⟩,⟨⟨(R u1 Z389 1),(R Z5033 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R (R Z7524 u28 28) u82 82) u92 92),Z1553,Z1553⟩,Z2500,Z3620⟩,⟨⟨(R Z595 u92 92),Z5346,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1787,(R u126 Z2803 126),Z3861⟩,⟨⟨Z871,(R Z5522 u106 106),Z871,Z871⟩,(R u71 Z2016 71),(R u57 Z3022 57),Z4791⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4959 u78 78),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u121 Z1276 121),(R Z5781 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2262,Z3470⟩,⟨⟨Z446,Z5210,Z446,Z446⟩,⟨(R u127 Z1592 127),(R (R (R Z7690 u28 28) u88 88) u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2547 121),Z3665⟩,⟨⟨(R u46 Z659 46),Z5384,(R u46 Z659 46),(R u46 Z659 46)⟩,(R u68 Z1848 68),Z2838,(R Z4103 u78 78)⟩,⟨⟨Z1046,(R Z5588 u106 106),Z1046,Z1046⟩,Z2061,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4818⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4982 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1355,Z5826,Z1355,Z1355⟩,(R u111 Z2334 111),Z3524⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5270 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R (R Z1658 u88 88) u92 92),(R Z2636 u52 52),Z3763⟩,⟨⟨(R u71 Z745 71),Z5438,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1894 u38 38),Z2888,(R Z4563 u106 106)⟩,⟨⟨Z1076,Z5623,Z1076,Z1076⟩,(R u57 Z2102 57),(R u127 (R u126 Z3294 126) 127),(R Z4862 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4925 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),Z5678,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2213,Z3372⟩,⟨⟨(R u7 Z336 7),(R (R Z5018 u78 78) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,(R (R (R Z7217 u28 28) u83 83) u92 92),Z1490,Z1490⟩,(R u127 (R u111 Z2444 111) 127),Z3589⟩,⟨⟨(R Z569 u28 28),Z5320,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1732,Z2735,Z3828⟩,⟨⟨(R Z805 u78 78),Z5482,(R Z805 u78 78),(R Z805 u78 78)⟩,(R (R u102 Z1975 102) u110 110),(R u121 Z2956 121),(R Z4747 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4945 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1239 57),(R Z5765 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2250,Z3422⟩,⟨⟨(R u65 Z415 65),(R Z5038 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),Z1558,Z1558⟩,(R u57 Z2512 57),Z3637⟩,⟨⟨Z637,Z5354,Z637,Z637⟩,(R Z1813 u67 67),(R u126 (R u102 Z2812 102) 126),Z3866⟩,⟨⟨Z883,(R Z5545 u106 106),Z883,Z883⟩,(R u71 Z2022 71),(R u127 (R u121 Z3045 121) 127),Z4795⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4963 u78 78),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1288,Z5789,Z1288,Z1288⟩,Z2287,Z3489⟩,⟨⟨Z456,Z5217,Z456,Z456⟩,⟨(R u127 Z1598 127),(R (R Z7744 u28 28) u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2556,Z3691⟩,⟨⟨Z705,Z5398,Z705,Z705⟩,(R u68 Z1853 68),(R u127 Z2856 127),(R Z4331 u106 106)⟩,⟨⟨Z1053,(R Z5609 u106 106),Z1053,Z1053⟩,(R u102 Z2071 102),(R u126 Z3203 126),Z4830⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z4986 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z6130 u28 28) u92 92),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 (R u46 Z2354 46) 62),Z3531⟩,⟨⟨Z512,(R Z5274 u106 106),Z512,Z512⟩,(R u1 Z1668 1),(R u116 Z2647 116),Z3780⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5451,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,(R u102 Z1902 102),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4580 u106 106)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5629,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2126 121),(R u126 Z3304 126),(R Z4866 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4930 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),Z5691,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2224,Z3378⟩,⟨⟨(R u7 Z343 7),(R Z5023 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1498 u125 125),(R (R (R Z7322 u28 28) u83 83) u92 92),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u46 Z2465 46),Z3610⟩,⟨⟨(R u68 Z574 68),Z5332,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u102 Z1739 102),Z2758,Z3833⟩,⟨⟨(R u1 Z814 1),Z5486,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1987 7),(R u121 Z2963 121),(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4949 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5770 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2254,Z3428⟩,⟨⟨(R u65 Z424 65),(R Z5044 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u63 63),(R (R (R Z7591 u28 28) u83 83) u92 92),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z2522 57),Z3644⟩,⟨⟨(R Z646 u78 78),(R Z5375 u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1818,(R u126 (R u102 Z2818 102) 126),Z3997⟩,⟨⟨(R Z887 u20 20),Z5551,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2047,(R u127 (R u121 Z3056 121) 127),Z4804⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4970 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5800,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2292 u106 106),Z3498⟩,⟨⟨Z464,Z5227,Z464,Z464⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7765 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2585 u54 54) u58 58),Z3708⟩,⟨⟨(R u7 Z716 7),(R Z5421 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u68 Z1859 68),Z2863,Z4433⟩,⟨⟨Z1062,(R Z5613 u106 106),Z1062,Z1062⟩,Z2081,(R u127 (R u111 Z3247 111) 127),Z4836⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4993 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1390 u92 92),(R (R Z6891 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u62 (R u46 Z2367 46) 62),Z3547⟩,⟨⟨Z525,Z5280,Z525,Z525⟩,(R u65 Z1694 65),(R u116 (R u84 Z2699 84) 116),Z3786⟩,⟨⟨Z770,(R Z5467 u106 106),Z770,Z770⟩,Z1914,(R Z2928 u88 88),Z4625⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5648,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u46 Z2143 46),Z3319,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4934 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z5756 u106 106),Z1191,Z1191⟩,Z2242,Z3385⟩,⟨⟨(R u71 Z364 71),(R Z5029 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1539 126),(R (R Z7446 u28 28) u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u111 Z2485 111),Z3615⟩,⟨⟨(R u68 Z581 68),(R Z5342 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u102 Z1757 102),(R Z2769 u125 125),Z3854⟩,⟨⟨(R u65 Z854 65),Z5496,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),(R u126 (R u121 Z2998 121) 126),Z4786⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4954 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1268 121),(R Z5775 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2258,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z5052 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1583 127),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2538 121),Z3651⟩,⟨⟨Z653,(R Z5379 u106 106),Z653,Z653⟩,Z1829,Z2829,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R Z940 u20 20),Z5563,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2055,(R u121 Z3060 121),Z4810⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4974 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5819,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,(R u46 Z2300 46),Z3506⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5249,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1642,Z2613,Z3716⟩,⟨⟨(R u71 Z736 71),(R Z5433 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 (R u68 Z1863 68) 116),(R u127 Z2868 127),(R Z4556 u106 106)⟩,⟨⟨Z1072,Z5618,Z1072,Z1072⟩,(R u57 Z2095 57),(R u127 (R Z3259 u125 125) 127),Z4847⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4999 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1447,(R (R Z6972 u28 28) u92 92),Z1447,Z1447⟩,(R u127 (R u111 Z2430 111) 127),Z3564⟩,⟨⟨(R Z543 u67 67),Z5288,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u65 Z1701 65),(R u116 (R u84 Z2705 84) 116),Z3803⟩,⟨⟨Z780,(R Z5471 u106 106),Z780,Z780⟩,(R u102 Z1954 102),(R u57 Z2946 57),(R Z4736 u78 78)⟩,⟨⟨(R Z1127 u82 82),(R Z5665 u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2151,Z3326,Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4921 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z5673,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2204,Z3337⟩,⟨⟨(R u71 Z332 71),(R (R Z5015 u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1475,(R (R (R Z7097 u28 28) u83 83) u92 92),Z1475,Z1475⟩,(R u127 (R u111 Z2439 111) 127),Z3572⟩,⟨⟨Z550,Z5296,Z550,Z550⟩,Z1720,(R u116 (R u84 Z2712 84) 116),Z3824⟩,⟨⟨Z802,Z5478,Z802,Z802⟩,(R (R u102 Z1971 102) u110 110),(R u121 Z2952 121),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4942 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1205 u20 20),(R Z5762 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2247,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z5034 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R (R (R Z7527 u28 28) u82 82) u92 92),Z1554,Z1554⟩,(R Z2506 u110 110),Z3632⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,Z1788,(R u126 (R u102 Z2806 102) 126),Z3862⟩,⟨⟨Z873,(R Z5542 u106 106),Z873,Z873⟩,(R u111 (R u71 Z2018 71) 111),(R u57 Z3032 57),Z4792⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4960 u78 78),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u121 Z1277 121),(R Z5783 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2274,Z3471⟩,⟨⟨Z450,(R Z5212 u106 106),Z450,Z450⟩,⟨(R u127 Z1594 127),(R (R (R Z7693 u28 28) u88 88) u92 92),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2548 121),Z3670⟩,⟨⟨Z663,Z5388,Z663,Z663⟩,Z1849,Z2848,(R Z4213 u106 106)⟩,⟨⟨Z1049,Z5589,Z1049,Z1049⟩,(R u102 Z2067 102),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4826⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4983 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1358,Z5832,Z1358,Z1358⟩,(R u111 Z2336 111),Z3525⟩,⟨⟨Z497,(R Z5271 u106 106),Z497,Z497⟩,Z1659,(R Z2637 u52 52),Z3775⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5440,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R u102 Z1898 102),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4564 u106 106)⟩,⟨⟨Z1077,Z5625,Z1077,Z1077⟩,Z2105,(R u126 Z3301 126),(R Z4863 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4927 u78 78) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1145 7),Z5680,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u111 Z2216 111),Z3373⟩,⟨⟨(R u7 Z337 7),(R (R Z5019 u78 78) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1495 u125 125),(R (R Z7250 u28 28) u92 92),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u127 (R u111 Z2446 111) 127),Z3591⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z5322,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,(R Z1734 u38 38),(R (R Z2740 u54 54) u61 61),Z3829⟩,⟨⟨(R Z806 u78 78),Z5483,(R Z806 u78 78),(R Z806 u78 78)⟩,(R (R u102 Z1976 102) u110 110),(R u121 Z2957 121),(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),(R Z5766 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2251,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5039 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1559,(R (R (R Z7588 u28 28) u83 83) u92 92),Z1559,Z1559⟩,(R u57 Z2515 57),Z3639⟩,⟨⟨Z638,Z5361,Z638,Z638⟩,(R Z1814 u67 67),(R u126 Z2813 126),Z3868⟩,⟨⟨Z884,(R Z5546 u106 106),Z884,Z884⟩,(R u111 (R u71 Z2023 71) 111),(R u121 Z3047 121),Z4796⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z4966 u78 78),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1296,Z5792,Z1296,Z1296⟩,(R Z2289 u106 106),Z3491⟩,⟨⟨Z459,Z5218,Z459,Z459⟩,⟨Z1600,(R (R Z7750 u28 28) u92 92),Z1600,Z1600⟩,Z2560,Z3694⟩,⟨⟨(R u7 Z707 7),Z5400,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u116 (R u68 Z1854 68) 116),(R u127 Z2859 127),Z4349⟩,⟨⟨Z1054,(R Z5610 u106 106),Z1054,Z1054⟩,(R u102 Z2072 102),(R u126 Z3206 126),Z4832⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4987 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1379,Z6210,Z1379,Z1379⟩,(R u62 (R u46 Z2358 46) 62),Z3534⟩,⟨⟨Z515,(R Z5275 u106 106),Z515,Z515⟩,(R u1 Z1672 1),(R Z2665 u83 83),Z3782⟩,⟨⟨Z758,(R Z5464 u106 106),Z758,Z758⟩,(R u102 Z1903 102),(R u116 Z2910 116),Z4592⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5630,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2128 121),(R u126 Z3305 126),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4931 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1169 71),(R Z5753 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2226 111),Z3380⟩,⟨⟨(R u7 Z344 7),(R Z5024 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1530 126),(R (R Z7355 u28 28) u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u46 Z2467 46),Z3611⟩,⟨⟨Z576,Z5333,Z576,Z576⟩,(R u102 Z1744 102),Z2761,Z3835⟩,⟨⟨(R u1 Z817 1),Z5489,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1990 7),(R (R u121 Z2964 121) u125 125),Z4776⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4950 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1250 57),(R Z5771 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2255,Z3437⟩,⟨⟨(R u65 Z427 65),(R Z5048 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u63 63),(R (R (R Z7592 u28 28) u83 83) u92 92),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2524 57),Z3645⟩,⟨⟨(R Z647 u78 78),(R Z5376 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1819,Z2825,(R Z4065 u78 78)⟩,⟨⟨Z932,Z5552,Z932,Z932⟩,(R Z2052 u38 38),(R u127 (R u121 Z3057 121) 127),Z4805⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4971 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5802,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2293,Z3500⟩,⟨⟨Z465,Z5231,Z465,Z465⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7802,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3712⟩,⟨⟨(R u7 Z719 7),Z5424,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 (R u68 Z1860 68) 116),Z2864,Z4435⟩,⟨⟨Z1064,(R Z5614 u106 106),Z1064,Z1064⟩,Z2083,(R u127 (R u111 Z3254 111) 127),(R Z4839 u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4994 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z6922 u28 28) u92 92),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,(R u46 (R Z2370 u38 38) 46),Z3550⟩,⟨⟨Z529,Z5285,Z529,Z529⟩,(R u65 Z1695 65),(R u116 (R u84 Z2701 84) 116),Z3787⟩,⟨⟨Z774,(R Z5468 u106 106),Z774,Z774⟩,Z1923,(R u57 Z2939 57),Z4641⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5650,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2145,Z3321,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4937 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,(R Z5757 u106 106),Z1196,Z1196⟩,Z2243,Z3386⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5030 u78 78),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u126 Z1541 126),(R (R Z7449 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u111 Z2487 111),Z3616⟩,⟨⟨(R u68 Z583 68),Z5343,(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1762 u106 106),(R Z2770 u125 125),Z3858⟩,⟨⟨(R u65 Z856 65),Z5500,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),Z3018,Z4787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4956 u78 78) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5776 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2259,Z3446⟩,⟨⟨Z436,(R Z5198 u106 106),Z436,Z436⟩,⟨(R u127 Z1586 127),(R (R Z7643 u28 28) u92 92),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2541 121),Z3656⟩,⟨⟨Z654,(R Z5380 u106 106),Z654,Z654⟩,(R (R Z1843 u4 4) u52 52),Z2831,(R Z4091 u78 78)⟩,⟨⟨Z1023,Z5564,Z1023,Z1023⟩,(R u102 Z2057 102),Z3071,Z4811⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4976 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5820,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,(R u46 Z2302 46),Z3519⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5250,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,(R (R Z1653 u88 88) u92 92),Z2632,Z3722⟩,⟨⟨(R u71 Z739 71),Z5434,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u116 (R u68 Z1864 68) 116),(R u127 Z2869 127),(R Z4559 u106 106)⟩,⟨⟨Z1073,Z5619,Z1073,Z1073⟩,(R u57 Z2097 57),(R u127 (R u126 Z3291 126) 127),(R Z4859 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5000 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R (R Z6994 u28 28) u92 92),Z1461,Z1461⟩,(R u127 (R u111 Z2433 111) 127),Z3566⟩,⟨⟨(R Z544 u67 67),Z5289,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1706,(R u116 (R u84 Z2707 84) 116),Z3805⟩,⟨⟨Z783,Z5473,Z783,Z783⟩,(R u102 Z1957 102),(R u57 Z2947 57),(R Z4739 u78 78)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z5666 u106 106),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u46 Z2154 46),Z3327,Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4922 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1139 7),Z5674,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2210 u47 47),Z3339⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5016 u78 78) u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1481,(R (R Z7130 u28 28) u92 92),Z1481,Z1481⟩,(R u127 (R u111 Z2441 111) 127),Z3577⟩,⟨⟨Z553,(R Z5317 u106 106),Z553,Z553⟩,Z1726,(R u116 Z2713 116),Z3826⟩,⟨⟨Z803,Z5479,Z803,Z803⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z2953 121),(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4943 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1207 u20 20),(R Z5763 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2248,Z3417⟩,⟨⟨(R u1 Z396 1),(R Z5036 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1555,(R Z7551 u82 82),Z1555,Z1555⟩,Z2507,Z3633⟩,⟨⟨Z609,Z5349,Z609,Z609⟩,Z1791,(R u126 Z2807 126),Z3863⟩,⟨⟨Z881,(R Z5543 u106 106),Z881,Z881⟩,(R u71 Z2019 71),(R u57 Z3033 57),Z4793⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R Z4961 u78 78),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u121 Z1279 121),(R Z5784 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2285,Z3472⟩,⟨⟨Z452,Z5213,Z452,Z452⟩,⟨(R u127 Z1595 127),(R Z7714 u88 88),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2550 121),Z3689⟩,⟨⟨(R u46 Z665 46),Z5390,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u68 Z1851 68),(R Z2850 u63 63),Z4224⟩,⟨⟨Z1050,Z5596,Z1050,Z1050⟩,(R u102 Z2069 102),(R Z3120 u92 92),(R Z4828 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4984 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1363 u28 28),Z5833,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z3528⟩,⟨⟨Z500,(R Z5272 u106 106),Z500,Z500⟩,(R u1 Z1663 1),(R u116 Z2642 116),Z3776⟩,⟨⟨(R u71 Z748 71),(R Z5444 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1899 102),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4571 u106 106)⟩,⟨⟨Z1079,Z5626,Z1079,Z1079⟩,(R u121 Z2123 121),(R u126 Z3302 126),(R Z4864 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4928 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z5685,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u111 Z2220 111),Z3375⟩,⟨⟨(R u7 Z338 7),(R Z5021 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1496 u125 125),(R (R Z7253 u28 28) u92 92),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u111 Z2449 111),Z3593⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z5324,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,(R Z1735 u38 38),(R (R Z2741 u54 54) u61 61),Z3830⟩,⟨⟨(R Z808 u78 78),Z5484,(R Z808 u78 78),(R Z808 u78 78)⟩,(R u7 Z1981 7),(R u121 Z2961 121),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4947 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1244 57),(R Z5768 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2252,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5040 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1565,(R (R (R Z7589 u28 28) u83 83) u92 92),Z1565,Z1565⟩,(R u57 Z2518 57),Z3641⟩,⟨⟨Z641,(R Z5373 u106 106),Z641,Z641⟩,(R Z1815 u67 67),(R u126 (R u102 Z2815 102) 126),Z3875⟩,⟨⟨(R Z885 u20 20),(R Z5547 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2030,(R u121 Z3048 121),Z4797⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4967 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5796,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2290 u106 106),Z3493⟩,⟨⟨Z461,Z5219,Z461,Z461⟩,⟨Z1606,(R (R Z7755 u28 28) u92 92),Z1606,Z1606⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3696⟩,⟨⟨(R u7 Z710 7),Z5409,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u68 Z1857 68),(R u127 Z2860 127),Z4359⟩,⟨⟨Z1056,(R Z5611 u106 106),Z1056,Z1056⟩,Z2074,(R u126 Z3208 126),Z4833⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4988 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z6410 u28 28) u83 83) u92 92),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,(R u62 (R u46 Z2360 46) 62),Z3545⟩,⟨⟨Z517,Z5277,Z517,Z517⟩,(R u65 Z1689 65),(R u116 Z2695 116),Z3783⟩,⟨⟨Z764,(R Z5465 u106 106),Z764,Z764⟩,(R u102 Z1905 102),(R u116 Z2916 116),Z4596⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5633,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2131 u106 106),(R u126 Z3306 126),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4932 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1171 71),(R Z5754 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2233 111),Z3382⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5025 u78 78),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u126 Z1533 126),(R (R Z7358 u28 28) u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u46 Z2469 46),Z3613⟩,⟨⟨(R u68 Z577 68),Z5337,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u102 Z1750 102),(R Z2766 u125 125),Z3839⟩,⟨⟨(R u1 Z823 1),Z5494,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1993 7),(R u126 (R u121 Z2992 121) 126),Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4952 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1251 57),(R Z5772 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2256,Z3441⟩,⟨⟨(R u65 Z428 65),(R Z5049 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u63 63),(R (R (R Z7593 u28 28) u83 83) u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2525 57),Z3647⟩,⟨⟨(R Z649 u78 78),(R Z5377 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1820,Z2826,(R (R Z4081 u78 78) u106 106)⟩,⟨⟨Z935,Z5559,Z935,Z935⟩,(R Z2053 u38 38),(R u121 Z3058 121),Z4806⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4972 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5817,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,(R Z2294 u106 106),Z3501⟩,⟨⟨Z469,(R Z5237 u106 106),Z469,Z469⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u116 Z2589 116),Z3713⟩,⟨⟨(R u7 Z722 7),Z5428,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 Z1861 116),(R u127 Z2865 127),Z4437⟩,⟨⟨Z1067,(R Z5615 u106 106),Z1067,Z1067⟩,(R u57 Z2086 57),(R u127 (R u111 Z3256 111) 127),Z4840⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4995 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z6936 u28 28) u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R u111 Z2428 111),Z3551⟩,⟨⟨(R Z540 u67 67),Z5286,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u65 Z1698 65),(R u116 (R u84 Z2702 84) 116),Z3789⟩,⟨⟨Z775,(R Z5469 u106 106),Z775,Z775⟩,(R u102 Z1951 102),(R u57 Z2941 57),(R Z4734 u78 78)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z5663 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u46 Z2147 46),Z3323,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4938 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,(R Z5758 u106 106),Z1197,Z1197⟩,Z2244,Z3388⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5031 u78 78),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u126 Z1544 126),(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u111 Z2489 111),Z3617⟩,⟨⟨(R u68 Z587 68),Z5344,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1773,(R Z2771 u125 125),Z3859⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5511 u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,(R u111 (R u71 Z2012 71) 111),(R u57 Z3020 57),(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4957 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5779 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2260,Z3447⟩,⟨⟨Z440,Z5200,Z440,Z440⟩,⟨(R u127 Z1588 127),(R (R Z7648 u28 28) u92 92),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2542 121),Z3661⟩,⟨⟨(R u46 Z656 46),Z5382,(R u46 Z656 46),(R u46 Z656 46)⟩,Z1845,Z2832,(R Z4092 u78 78)⟩,⟨⟨Z1032,Z5566,Z1032,Z1032⟩,(R u102 Z2058 102),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4816 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4979 u78 78),Z247,Z247⟩,⟨Z1341,Z5821,Z1341,Z1341⟩,(R u46 Z2304 46),Z3521⟩,⟨⟨(R Z490 u106 106),(R Z5268 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,(R (R Z1654 u88 88) u92 92),(R Z2634 u52 52),Z3742⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5435,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1871,Z2874,(R Z4560 u106 106)⟩,⟨⟨Z1074,Z5620,Z1074,Z1074⟩,(R u57 Z2099 57),(R u127 (R u126 Z3292 126) 127),(R Z4860 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5012 u78 78) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6997 u28 28) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u111 Z2434 111),Z3568⟩,⟨⟨(R Z545 u67 67),Z5290,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1712,(R u116 (R u84 Z2708 84) 116),Z3806⟩,⟨⟨Z790,Z5474,Z790,Z790⟩,(R u102 Z1960 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z1129,(R Z5669 u106 106),Z1129,Z1129⟩,(R Z2160 u58 58),Z3328,Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19711 ok19711)
