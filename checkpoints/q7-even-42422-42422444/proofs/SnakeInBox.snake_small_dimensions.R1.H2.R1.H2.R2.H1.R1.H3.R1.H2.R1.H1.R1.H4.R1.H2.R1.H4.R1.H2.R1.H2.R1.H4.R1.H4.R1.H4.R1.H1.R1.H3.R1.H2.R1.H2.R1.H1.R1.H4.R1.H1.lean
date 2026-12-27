import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s41421 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7969930297422576746566) (lf 155653)) (node (lf 1026915284114751620) (lf 136354072559706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 9150593984532266614870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926708973774) (lf 1130534361910591562) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1400971) (lf 15435874315) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 1103483072902791176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711983305) (lf 7674701293364533772296) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812127763) (lf 123154631475296) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 7896071256936496496698) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107603027) (lf 1130522264061280282) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7453313350578433622038) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361549) (lf 102266795671606) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 7896161336625625464904) (lf 1581121) (lf 1581121)) (node (lf 5973385289) (lf 1130504673351368752) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 15436071014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101460473106039095364) (lf 1008926171754922074) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1013431976714764496) (lf 7969624018563054534664) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446929) (lf 1008905281033994292) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1103512759717183496) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 8781587002582412951560) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670941) (lf 10469900316) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 954865384040333370) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1130512369127571492) (lf 14564368595) (lf 14564368595)) (node (lf 2056429) (lf 7969885235038023893014) (lf 2056429) (lf 2056429))) (node (node (lf 1564831) (lf 119859250413626) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1008916276150272072) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454570708) (lf 1103486374658949176) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309861) (lf 8781587021274110623786) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 7527109346167288709164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564335817) (lf 123152819372128) (lf 14564335817) (lf 14564335817)) (node (lf 195719848296484) (lf 7231862342004387381256) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187975) (lf 1008908580441292858) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 1130517865075179532) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 7453250294686092181516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963870385950048390) (lf 1116978477548781596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 102263037968442) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511405016791359471638) (lf 1130507971215212582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991297) (lf 6789167521225479897124) (lf 991297) (lf 991297))) (node (node (lf 123155906789520) (lf 119860189937736) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926681079912863791333380) (lf 1008918473831350348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956933029609626) (lf 1103490773108179006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 7674701319752812838968) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 918828890439909420) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221763) (lf 8456634474) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400242012121219142) (lf 7231889363602151653384) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288473613) (lf 117657073172566) (lf 3288473613) (lf 3288473613)) (node (lf 169328549208100) (lf 981884781841825846) (lf 169328549208100) (lf 169328549208100)) (node (lf 101553901350691461298487312) (lf 1130514567211335702) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 6493992586751244533782) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 11543593004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 8412724209487914467392) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076798002144061571222) (lf 1130500274902138922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 8781415882289246978086) (lf 3211529) (lf 3211529))) (node (node (lf 15235113123) (lf 123159530176596) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 9150593983432754987092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825498701915) (lf 1103512763743715396) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277119) (lf 7969930289725995352120) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 7969930299621600002122) (lf 548871)) (node (lf 56628540137507) (lf 15033253984) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489704943750) (lf 1035945569153761366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1008928926440472734) (lf 1130534362313244752) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 42333143965709) (lf 868363) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243183) (lf 864790092018352180) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301381) (lf 1103489669972656136) (lf 121510062301381) (lf 121510062301381)) (node (lf 16644882632) (lf 7674728314962298044424) (lf 16644882632) (lf 16644882632))) (node (node (lf 1269907) (lf 126452897923174) (lf 1269907) (lf 1269907)) (node (lf 105015642841239) (lf 864793391492759610) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 1130494776941264932) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8781478923887937257494) (lf 16712130743) (lf 16712130743))) (node (node (lf 1810589) (lf 116560447045686) (lf 1810589) (lf 1810589)) (node (lf 106115691389105) (lf 954873080621727816) (lf 106115691389105) (lf 106115691389105)) (node (lf 8120901705) (lf 1130511270421233712) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 7969786166841337839658) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 32438747488291) (lf 16643981424) (lf 32438747488291) (lf 32438747488291)) (node (lf 110514274869385) (lf 1035947769519194202) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778806307) (lf 7231799291609604079624) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980775231620) (lf 98965375664180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 7084387493895012302902) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 1130493675819008012) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 6272568601973985820684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116560313417874) (lf 7084369465202851627036) (lf 116560313417874) (lf 116560313417874)) (node (lf 136901614297269) (lf 8486484160886587736122) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832836821) (lf 1130517866685792292) (lf 14832836821) (lf 14832836821)) (node (lf 1941725) (lf 7969930271034297679894) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 12483166266) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1035937872975020104) (lf 13624729795) (lf 13624729795)) (node (lf 1794139) (lf 1130512370469748792) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 8781478938181588418608) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 837764097147093036) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 123153758945376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307497681061) (lf 7969732104954111623176) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1302667) (lf 102262098051079) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 8486367065097252634678) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 7583965233) (lf 7231952416195958210572) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972877321) (lf 1116978477951549468) (lf 5972877321) (lf 5972877321)) (node (lf 1126004372998078634) (lf 8043681241621995257920) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610110881991) (lf 1130512369261789222) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7010555471708161441828) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1026932872340865100) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853205) (lf 1130517868430622782) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 7453367412465659838520) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 1116978478823964700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 8265123224305089069100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981897982156300426) (lf 1130480481410842632) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911047) (lf 7674638242969750470664) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 1035947770123173978) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319140) (lf 1008906380545622070) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085573321) (lf 1130525562327777302) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 6789149499130388987926) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1026926275673751616) (lf 106115691405487) (lf 106115691405487)) (node (lf 1777753) (lf 1130511270018580522) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7305739406784581795878) (lf 3178765) (lf 3178765))) (node (node (lf 10773132750418740527108) (lf 136353669906516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 1035944470984310868) (lf 1630279) (lf 1630279)) (node (lf 69825364451359) (lf 1130517868967493702) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178821) (lf 8781623057767711047736) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 126459138850916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1117010363385987158) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510338129) (lf 1130534363252768862) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000833945388945089052676) (lf 1138800) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8043744285419708792884) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 1103492968507588616) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545429098570) (lf 7674737322161552801800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 136348770959472) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 900822188511789114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 1130500274499485732) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8781505945485701529622) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 963880278936961096) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622509769) (lf 1130514568956166192) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277083) (lf 7969822195638356869162) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 1117012562409291866) (lf 14564270279) (lf 14564270279)) (node (lf 15369789603) (lf 7969669054559328321544) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 981884783653765174) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 7896044233139708969014) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291535) (lf 7674521151578461880332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691175955) (lf 900805695837372444) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 1008908578629353530) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1761367) (lf 1103512761596231716) (lf 1761367) (lf 1761367)) (node (lf 8523604031) (lf 7305658335394219212826) (lf 8523604031) (lf 8523604031))) (node (node (lf 12953313437) (lf 125357211287616) (lf 12953313437) (lf 12953313437)) (node (lf 15235375299) (lf 109959619362888) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224275482) (lf 1103500668310323256) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 7969876242132420296752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 864785694911365164) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 125352782200932) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433735) (lf 102263910547514) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1130496975025029142) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 8781478918390379118604) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 135804250415255) (lf 1130517866820010022) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 7969822192339821985828) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1117004866230616140) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 1130512371275055172) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 8781532985775163473976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960357789828) (lf 12080734260) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 7305739390291907379208) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940557) (lf 1117012563684425818) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 1035927977370370102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322191048) (lf 1130496975293464602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040053) (lf 8781397859094644441110) (lf 2040053) (lf 2040053))) (node (node (lf 8043492070650799079562) (lf 116560312827956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 105560633327680) (lf 105015911309487) (lf 105015911309487)) (node (lf 5973401685) (lf 1130514568553513002) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 8191183122324250886182) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565667) (lf 14362214486) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 116556689178708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 105785658228184424395685918) (lf 1130525565549002822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 7969876249829001691198) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 15301853284) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 8486511200076538052698) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321425) (lf 7231754255613330292744) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 1138814) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 8265123228703135580212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1103500665089097736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7674755336560062316552) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474323) (lf 136348771008632) (lf 14295474323) (lf 14295474323)) (node (lf 1515577) (lf 918836585679126586) (lf 1515577) (lf 1515577)) (node (lf 1531272257522516036) (lf 1130507971080994852) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16711884985) (lf 7969876227838769135638) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 981894677043822664) (lf 5033746499) (lf 5033746499)) (node (lf 136904298930389) (lf 1130522265537675312) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7305793452179133595690) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 9150404810258172526636) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455598217) (lf 9150612004428334268512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 8781343808202534502408) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 918836587893719098) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 837769593363054646) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448519) (lf 1130511268005314572) (lf 14027448519) (lf 14027448519)) (node (lf 16040902830) (lf 7674584201973245181964) (lf 16040902830) (lf 16040902830))) (node (node (lf 118209782145171) (lf 1035913683316555804) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115739) (lf 1035930176393625658) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470535) (lf 1103478676869480486) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040481) (lf 7674674281662374150170) (lf 1040481) (lf 1040481))) (node (node (lf 15100780689) (lf 12885934144) (lf 15100780689) (lf 15100780689)) (node (lf 55530505183301) (lf 963882477557563468) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245066907) (lf 1103512762938409016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 8781623053369664536624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 7822338316140471222316) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291233317385855918090) (lf 1117019159479058534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808365639) (lf 7969741112153366380552) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695919) (lf 981894679258415176) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869924) (lf 8043744286519220420662) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192777) (lf 1130504671606538262) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 6125012669280108625942) (lf 2007219) (lf 2007219))) (node (node (lf 50029859659795) (lf 117659287601196) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823350956087) (lf 963875881829974080) (lf 69823350956087) (lf 69823350956087)) (node (lf 122609976533143) (lf 1130525563401519142) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 963886876946251860) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 1103500669115629636) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 8781541992974418231352) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 13691347020) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1035922479812231212) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104516) (lf 1130494775062216712) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076870067985174806694) (lf 8191183105831576469512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1450129) (lf 123154362925152) (lf 1450129) (lf 1450129)) (node (lf 93696104730989123407855638) (lf 100064014762038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322158224) (lf 1130511268944838682) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 6789194535126662774806) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 12080463924) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 1116998269160849472) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8120901719) (lf 1130525563669954602) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 9150566962934502342742) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025162959) (lf 1130517869235929162) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 8191291226307494019142) (lf 286725)) (node (lf 1026919682161262724) (lf 14630764634) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 1008923972731666518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8265145767599913156766) (lf 1130522267685158992) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1663115) (lf 15436177510) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 819754095744565300) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 1130504670667014152) (lf 130305886871749) (lf 130305886871749)) (node (lf 16644882660) (lf 7969849198544423469064) (lf 16644882660) (lf 16644882660))) (node (node (lf 3422773267) (lf 1117018061242564708) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 8043645209526441345082) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7674674279463350894614) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361549) (lf 105565330604086) (lf 10537361549) (lf 10537361549)) (node (lf 35738356228145) (lf 8265096218100487585864) (lf 35738356228145) (lf 35738356228145)) (node (lf 8120901717) (lf 1103486374122078256) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 917610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1026940570264436826) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859683) (lf 8781280757807751200776) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 837768496066019380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 98963563561012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1130534357481406472) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 8781623031379431981064) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670917) (lf 10470015004) (lf 14295670917) (lf 14295670917)) (node (lf 8120705081) (lf 8043744288718243676218) (lf 8120705081) (lf 8120705081)) (node (lf 14832804051) (lf 1103492970386636836) (lf 14832804051) (lf 14832804051)) (node (lf 2056413) (lf 7674755344256643710998) (lf 2056413) (lf 2056413))) (node (node (lf 1826975) (lf 123157785346106) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 1026930673317609544) (lf 13624713411) (lf 13624713411)) (node (lf 1117012018962530504) (lf 1130507972423172152) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326245) (lf 7010591507102250238000) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 837765199679471754) (lf 8043618180232095678508) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311039013001) (lf 1117015860944126048) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676963) (lf 7305649318299359805448) (lf 15906676963) (lf 15906676963))) (node (node (lf 1302673) (lf 1035930177937129530) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 7896071254737473241142) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1130522263121756172) (lf 16040714443) (lf 16040714443)) (node (lf 7584211025) (lf 7969759128750899150860) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386419851398) (lf 85770363551772) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276715) (lf 1116994970223247418) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038389123694614) (lf 1103489671985922086) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 925793) (lf 7010528450110397169700) (lf 925793) (lf 925793))) (node (node (lf 123158188507292) (lf 123158724870216) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943859833552900) (lf 1008918474234003532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224362949183415074970) (lf 1130512370872401982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 7969849224932702535736) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300482) (lf 136347898544234) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040911075) (lf 7674611221371986198536) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957261) (lf 1117010364661170262) (lf 5435957261) (lf 5435957261)) (node (lf 12416622771) (lf 981884782781349942) (lf 12416622771) (lf 12416622771)) (node (lf 101553901350691461298454544) (lf 1103496267982045206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 7674584207470803320854) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251082) (lf 11543642156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 1008911877164236864) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076770979996205891734) (lf 1130504672948715562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 125358553464916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1008922873220038740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825498701911) (lf 1130534361507938372) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 8191291218610912624696) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 8191291228506517274698) (lf 286731)) (node (lf 10846928735012479320070) (lf 15033303136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 1035945569556414550) (lf 1646665) (lf 1646665)) (node (lf 1004422578034032798) (lf 1130525566756962392) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 42333143932933) (lf 1138794) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 864790092957876276) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323589) (lf 1130511267736879112) (lf 130306155323589) (lf 130306155323589)) (node (lf 16644866248) (lf 7969876220142187741192) (lf 16644866248) (lf 16644866248))) (node (node (lf 1466515) (lf 126452293746699) (lf 1466515) (lf 1466515)) (node (lf 105015642742935) (lf 8043681238323460374586) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 1103475378200330276) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7231979443291280621590) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 117659958689846) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 8043744296414825070664) (lf 12953575609) (lf 12953575609)) (node (lf 123709622509781) (lf 1103490772168654896) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522841) (lf 7231952432688632627242) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1032304) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013063) (lf 119854284488794) (lf 119311039013063) (lf 119311039013063)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 837769590141796359) (lf 253969) (lf 253969)) (node (lf 11216124835161333661712) (lf 7379535399074901999670) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 6493929530858903093260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 116560313335940) (lf 8043681221830785957916) (lf 116560313335940) (lf 116560313335940)) (node (lf 136902151184567) (lf 981886980462428218) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368581) (lf 1103500666968145956) (lf 14564368581) (lf 14564368581)) (node (lf 137455329968348) (lf 8781587010278994346006) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12819095703) (lf 12483280954) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1035937873914544200) (lf 14161600707) (lf 14161600707)) (node (lf 52232909905947) (lf 1103492971728814136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 7969849220534656024624) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 7379562415175108132908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1117015861346893920) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 8781388844198808289288) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 102263910432826) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 864791191127326774) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297862) (lf 1103472078725873686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 7453313345080875483148) (lf 811059) (lf 811059))) (node (node (lf 5973155863) (lf 98967589650476) (lf 5973155863) (lf 5973155863)) (node (lf 1126004372998078618) (lf 900825486107148352) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610110881943) (lf 1103492970520854566) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 13422805064) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 112158642618444) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853197) (lf 1130522266477199422) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 7674728341350577111096) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79174032212100) (lf 11543085063) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 981879284283686956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981896882577490058) (lf 1103464381204840456) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911015) (lf 7969786148149640167432) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 1035947767908483083) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1026920777712959542) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1130534358420930582) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 7010510428015306260502) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1035933474525855808) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287348821) (lf 1103490771766001706) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 7453313359374526644262) (lf 3195149) (lf 3195149))) (node (node (lf 10773348923200854310916) (lf 14228111444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 116555749605460) (lf 56630687899719) (lf 56630687899719)) (node (lf 69825364418639) (lf 1103500669249847366) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195205) (lf 8781650079365475319864) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 15301689444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 117656200757334) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321437) (lf 6051162634893771505672) (lf 15101321437) (lf 15101321437))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8265105214304626065460) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 1130514566271811592) (lf 130305886822541) (lf 130305886822541)) (node (lf 1630363545429098538) (lf 7969885227341442498568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 8456634375) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7896125300132025040954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 1103483074781839396) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 7305793441184017317910) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 9150548940839411433544) (lf 1597507) (lf 1597507)) (node (lf 136904298930391) (lf 1103496269726875696) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293467) (lf 8191183124523274141738) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 7822239236948668891180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502125705) (lf 119855224062042) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 100064887128118) (lf 647179) (lf 647179)) (node (lf 105564995961004) (lf 8043618185729653817398) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731143) (lf 1103483073171226636) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 7969669056758351577100) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3691241495) (lf 9150503880653881835548) (lf 3691241495) (lf 3691241495)) (node (lf 136351858475188) (lf 1008908579568877626) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232775721031) (lf 1130534359360454692) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 7010528444612839030810) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100797085) (lf 12885770304) (lf 15100797085) (lf 15100797085)) (node (lf 8338874188302428700867) (lf 1117002666804641864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558295504352788506) (lf 1130522266074546232) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7674737344151785357360) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 900814490990870572) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 1117018060370149476) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695879) (lf 1026926277485690944) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 918834387998048310) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 1103478675795738646) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 7969849200743446724620) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 109962706092076) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244535) (lf 954868682575216704) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976631495) (lf 1103500667102363686) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 8781478931584518651940) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 126457528238156) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 8265105231896812109908) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304989) (lf 1130514570298343492) (lf 15101304989) (lf 15101304989)) (node (lf 3277113) (lf 7674737348549831868472) (lf 3277113) (lf 3277113)))) (node (node (node (lf 109960827576454) (lf 12214951990) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 1103472077786349576) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 7453313342881852227592) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187977) (lf 119855223881735) (lf 1187977) (lf 1187977)) (node (lf 30239992635415) (lf 1035927978309894198) (lf 30239992635415) (lf 30239992635415)) (node (lf 8265082710607389065360) (lf 1130500273828397082) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007269) (lf 6494019608349008805910) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539944263818) (lf 119858847760436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 105561572851776) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769431) (lf 1130517867088445482) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 8781478932684030279718) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436579) (lf 136353804124246) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1117009264277127252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 105785658223678075989245982) (lf 1103512763877933126) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7674737351848366751806) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 15435907174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 1008926170412744794) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101305049) (lf 7305541231908302716936) (lf 15101305049) (lf 15101305049))) (node (node (lf 112710479093893) (lf 810742500255236140) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 981883683269722164) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1130522262853320712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 8781559980984648679432) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295670931) (lf 94568469331996) (lf 14295670931) (lf 14295670931)) (node (lf 3825655861) (lf 918836586081779770) (lf 3825655861) (lf 3825655861)) (node (lf 186922882998354) (lf 1103489671851704356) (lf 186922882998354) (lf 186922882998354)) (node (lf 1121531563521802424) (lf 8191237156723686408214) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375858207) (lf 12214845494) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 981894678385999944) (lf 6644359235) (lf 6644359235)) (node (lf 136903762026697) (lf 1130525564072607792) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178789) (lf 7674728333653995716650) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 819749698637578284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1026943868799320160) (lf 14564270277) (lf 14564270277)) (node (lf 195719848542276) (lf 6125057697579801018376) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647215) (lf 963872584167505978) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 837769593765707830) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966989007) (lf 1130512367516958732) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 7969732107153134878732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118209782210711) (lf 1035913683719208988) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 1035930177333149754) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 1130500274633703462) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040449) (lf 7969822186842263846938) (lf 1040449) (lf 1040449))) (node (node (lf 15101075613) (lf 112163608428616) (lf 15101075613) (lf 15101075613)) (node (lf 55531042054213) (lf 963882478899740748) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245001371) (lf 1130534360702631992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 7231979461982978293816) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 8043699245025388494892) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291233317385788735498) (lf 126452293828710) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 56631493189671) (lf 8781397851398063046664) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7600842271574581133446) (lf 109960491778120) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328549208114) (lf 963870384271835190) (lf 169328549208114) (lf 169328549208114)) (node (lf 53331750363153) (lf 1130507970141470742) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 6272586621870053474326) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 981890278997311552) (lf 69823216705591) (lf 69823216705591)) (node (lf 135804653068439) (lf 1103512761730449446) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 13691240524) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8265123246295321624660) (lf 125908377182341) (lf 125908377182341)) (node (lf 8265136760400524181660) (lf 1130522266879852612) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3506491) (lf 7674755362948341383224) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 14228217940) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1116987273641852972) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711999717) (lf 8781478916191355863048) (lf 16711999717) (lf 16711999717))) (node (node (lf 1712273) (lf 123154631360608) (lf 1712273) (lf 1712273)) (node (lf 93696104703966975552176150) (lf 7379562422871689527354) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229187940496) (lf 1130512368456482842) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 7969786155846221561878) (lf 8523800663) (lf 8523800663))) (node (node (lf 19059154970) (lf 12080513076) (lf 19059154970) (lf 19059154970)) (node (lf 864796144299262110) (lf 918844282260521032) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287332425) (lf 1103512761998884906) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 8781505954281794551846) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436549) (lf 126458467762266) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 981902374967394390) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025162911) (lf 1130522267282505802) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 8191246189211708604484) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 8781623065464292442182) (lf 548869)) (node (lf 1026919682631049348) (lf 125359358771296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 1026938369899003990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008928926708973726) (lf 1130525566220091472) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1155085) (lf 868359) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 7379562419573154644020) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 15436906696) (lf 7305793433487435923464) (lf 15436906696) (lf 15436906696))) (node (node (lf 5570256915) (lf 125353654730852) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 8486367067296275890234) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 1130534358689366042) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7969822184643240591382) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (node (lf 4362592305) (lf 954873079279550536) (lf 4362592305) (lf 4362592305)) (node (lf 6510288969) (lf 1130507971886301232) (lf 6510288969) (lf 6510288969)) (node (lf 3293463) (lf 7969930279830390702118) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 16643981418) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1035947768177016922) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913040483) (lf 6272568599774962565128) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 864790093830291508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 98964503085108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 8781650052977196253192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 98966516678788) (lf 7527046286976412385308) (lf 98966516678788) (lf 98966516678788)) (node (lf 11511308769138242404404) (lf 963872583295090746) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14295916741) (lf 1130514568150859812) (lf 14295916741) (lf 14295916741)) (node (lf 2007277) (lf 7969903249436533407766) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1026930674659786824) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454570696) (lf 1103489673193881656) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162407) (lf 7231952435987167510576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 837764095804915756) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 123153758896224) (lf 14027399305) (lf 14027399305)) (node (lf 15369789637) (lf 7453223270889304653832) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433745) (lf 1035930178205564986) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 8043645207327418089526) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 1130525561656688652) (lf 14966972615) (lf 14966972615)) (node (lf 7584210993) (lf 7010555458514021908492) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551422750854) (lf 1116978477548830748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276699) (lf 102263038017594) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 1130511269750145062) (lf 119311441748167) (lf 119311441748167)) (node (lf 925761) (lf 7674611236765148987428) (lf 925761) (lf 925761))) (node (node (lf 123158188507280) (lf 125357748158536) (lf 123158188507280) (lf 123158188507280)) (node (lf 112713432342723) (lf 9150593979034708475980) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224371956382669815962) (lf 1130514569895690302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 8781505964177399201848) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 8043744281021662281772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 136347898544240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007367) (lf 8781415865796572561416) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288473609) (lf 117657073336406) (lf 3288473609) (lf 3288473609)) (node (lf 12148170917) (lf 1008906379203444790) (lf 12148170917) (lf 12148170917)) (node (lf 101553901350691461164236816) (lf 1130517865746268182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 7969732112650693017622) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 136350985551916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 9150593972437638709312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076798002144061472918) (lf 1130507971483648042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 7010591501604692099110) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 14227947604) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1026937271729553492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69825364451415) (lf 1130514570432561222) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 8781587028970692018232) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 8781623067663315697738) (lf 286739)) (node (lf 10847144907794593103878) (lf 136354475212896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1035945570495938646) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843297) (lf 1103512765085892696) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 1106032) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 8043681235024925491252) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 1103490769484300296) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 8191237149027105013768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1728659) (lf 136348770959466) (lf 1728659) (lf 1728659)) (node (lf 7010591510958326464662) (lf 8486403096093294919738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602707) (lf 1130496975964553252) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 7453340372176197894166) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 119858981978166) (lf 14832345229) (lf 14832345229)) (node (lf 12953575601) (lf 8265105225299742343240) (lf 12953575601) (lf 12953575601)) (node (lf 119311441764553) (lf 1130512369932877872) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195163) (lf 7305739408983605051434) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 16644030584) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399367) (lf 1117012562409242714) (lf 14027399367) (lf 14027399367)) (node (lf 15504023779) (lf 7453160220494521352200) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 837769595577647158) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 7527109351664846848054) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 7231799293808627335180) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 116560313417860) (lf 8265042150715703230492) (lf 116560313417860) (lf 116560313417860)) (node (lf 136902151184565) (lf 981886980865081402) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804037) (lf 1103503965503078436) (lf 14832804037) (lf 14832804037)) (node (lf 8523735135) (lf 8781623039076013375510) (lf 8523735135) (lf 8523735135))) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 109958679838792) (lf 15235342531) (lf 15235342531)) (node (lf 52232909840411) (lf 1130514569493037112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1035953265735155812) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676933) (lf 6272640657369000624136) (lf 15906676933) (lf 15906676933))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 864791192469504054) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 1130493676490096662) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674674273965792755724) (lf 679987) (lf 679987))) (node (node (lf 5973155849) (lf 100067101294636) (lf 5973155849) (lf 5973155849)) (node (lf 1126004372998013082) (lf 900825487046672448) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135804250415303) (lf 1130514568285077542) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1117004865827897420) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832853149) (lf 1130525565012131902) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 7969876246530466807864) (lf 3506485) (lf 3506485)))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 9150566939844758159404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981897982089117834) (lf 1130485978969063432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 8781442887394336833544) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187981) (lf 119856096428122) (lf 1187981) (lf 1187981)) (node (lf 34638441930791) (lf 1026920779055136822) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 1130493676758532122) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7453232285785140805654) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372719) (lf 1035933474928508992) (lf 106115691372719) (lf 106115691372719)) (node (lf 48934106603593) (lf 1130512369530224682) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927598900822020) (lf 123159664394326) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687883331) (lf 1117009263874359380) (lf 56630687883331) (lf 56630687883331)) (node (lf 105784551419033653416149022) (lf 1130522267014070342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 7305793463174249873470) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 15301738596) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453641) (lf 117656200806486) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 6272523563778688778248) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017453136398098442) (lf 1106046) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 963869283820683316) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 1103496267042521096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1630361895557480490) (lf 8191246156226359771144) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013756563) (lf 9060728944) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8043699252721969889338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8043744303020015894674) (lf 1130504672546062372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130777) (lf 7453367393773962166294) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596059) (lf 12214681654) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 963880279876485192) (lf 4765294659) (lf 4765294659)) (node (lf 136903762043081) (lf 1130517867491098672) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326235) (lf 8781478934883053535274) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8043600165833586163756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 1117012562812010586) (lf 13490512009) (lf 13490512009)) (node (lf 15504007331) (lf 6789095448238279049224) (lf 15504007331) (lf 15504007331))) (node (node (lf 253959) (lf 1116992772475125814) (lf 253959) (lf 253959)) (node (lf 97318457409680) (lf 8264979114614571089974) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 1130504670935449612) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 6272586616372495335436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838921751) (lf 981870487788011548) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 1026922978078392378) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775720983) (lf 1103475378334548006) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040505) (lf 8781415875692177211418) (lf 1040505) (lf 1040505))) (node (node (lf 15101075615) (lf 12885819456) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 109959619412040) (lf 1613893) (lf 1613893)) (node (lf 122610379350219) (lf 1103503966845255736) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244331) (lf 7969885249331675054128) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 9150485875051465343020) (lf 130304007577771) (lf 130304007577771)) (node (lf 99739700883462732043010058) (lf 126451354255462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9003074083391570215076) (lf 7453232278088559411208) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433759) (lf 1116998270033264704) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 8486457137089800208438) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 7969885229540465754124) (lf 2007267) (lf 2007267))) (node (node (lf 50029725442067) (lf 112161729380396) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244511) (lf 8043744292016778559552) (lf 35738356244511) (lf 35738356244511)) (node (lf 122609976631447) (lf 1130522264866586662) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 7969849213937586257956) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 13691076684) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 963886875604074580) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1103496271069052996) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 7969885253729721565240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 12483387450) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 1130493675550572552) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 7674674271766769500168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 119855828156506) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 100063075188790) (lf 34638307581975) (lf 34638307581975)) (node (lf 941365585509941392) (lf 1130504671874973722) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 6789167513528898502678) (lf 2007253) (lf 2007253))) (node (node (lf 8043618171440365453450) (lf 123157382692916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7084410014100092207262) (lf 1116998268758130752) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510288983) (lf 1130522265135022122) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 7305766428382346068006) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 14362329174) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 981902373625217110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025195735) (lf 1130534361642156102) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 7969885257028256448574) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 15435956326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1008926170815397978) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305041) (lf 7453115184498247565320) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552835717) (lf 837764092583575559) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 1008905279691817012) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 1103503963624030216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 7969930263337716285448) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12147990661) (lf 109961632350236) (lf 12147990661) (lf 12147990661)) (node (lf 8120639543) (lf 9150503897146556252218) (lf 8120639543) (lf 8120639543)) (node (lf 186922681647172) (lf 1130511269615927332) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056411) (lf 8781532967083465801750) (lf 2056411) (lf 2056411))) (node (node (lf 1302683) (lf 105565599039546) (lf 1302683) (lf 1302683)) (node (lf 5570650179) (lf 1008916275210747976) (lf 5570650179) (lf 5570650179)) (node (lf 136904298930377) (lf 1103512762401538096) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195173) (lf 7674737340853250474026) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 7084387488397454164012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 1035951067114553440) (lf 119310502109321) (lf 119310502109321)) (node (lf 195719848542244) (lf 6272631650169745866760) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81605370723245044590002182) (lf 981886982408585274) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 837769594705231926) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1130514566540247052) (lf 16040730831) (lf 16040730831)) (node (lf 16040706222) (lf 6789149493632830849036) (lf 16040706222) (lf 16040706222))) (node (node (lf 819742003734659206) (lf 1035913684658733084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 102262098444346) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511432038939215151174) (lf 1103483074916057126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991345) (lf 8191183115727181119514) (lf 991345) (lf 991345))) (node (node (lf 15101075601) (lf 116561655005256) (lf 15101075601) (lf 15101075601)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956933029675210) (lf 1103489673596534846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 7305766438277950718008) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455107) (lf 1117019159881777254) (lf 113813212455107) (lf 113813212455107)) (node (lf 65428391780423) (lf 6494019600652427411464) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187857) (lf 981896878281670732) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869924) (lf 8265123229802647207990) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553310987325458780586000) (lf 1130511268676403222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 6789095455934860443670) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 123156845821996) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705567) (lf 981890279399964736) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076798002144061571270) (lf 1130534359494672422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 7969930278730879074340) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 117661971955796) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 1008922871877861460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 1103503967650562116) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7969903268128231079992) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 94566456623148) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301387) (lf 1103478674856214536) (lf 121510062301387) (lf 121510062301387)) (node (lf 15504023753) (lf 7231979435594699227144) (lf 15504023753) (lf 15504023753))) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 7527136375461634375738) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 1130514567479771162) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7231952421693516349462) (lf 8523800631) (lf 8523800631))) (node (node (lf 19059154956) (lf 136351522422836) (lf 19059154956) (lf 19059154956)) (node (lf 864796144030826654) (lf 9150503904843137646664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526963769429) (lf 1130534359763107882) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455))) (node (node (lf 810742502000967812) (lf 14630600794) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044291) (lf 1008923971389489238) (lf 127008023044291) (lf 127008023044291)) (node (lf 122610245099727) (lf 1130525565817438282) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408201) (lf 7969930296323065118788) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 8781650087062056714310) (lf 286727)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1026938371241181270) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1008928926708908190) (lf 1103512764549021776) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 24740152582149) (lf 1106026) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 8265006135112823734324) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 1130507969201946632) (lf 121509793849485) (lf 121509793849485)) (node (lf 136354878750920) (lf 7453367386077380771848) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1237139) (lf 126451354222603) (lf 1237139) (lf 1237139)) (node (lf 105015642841255) (lf 864793390150582330) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698586323) (lf 1103473179177041956) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 8191183113528157863958) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286285) (lf 112162400469046) (lf 1286285) (lf 1286285)) (node (lf 1441187619047669808) (lf 9150539933640156676168) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8120967257) (lf 1103489672657010736) (lf 8120967257) (lf 8120967257)) (node (lf 3326231) (lf 7010555475006696325162) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1032298) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 1035947768579670106) (lf 13490512069) (lf 13490512069)) (node (lf 7181475939) (lf 6789077433839769534472) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 1116991672963498036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 98964503134260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 6051207673089068548108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 116558702723204) (lf 8043555121041219354652) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115288719541) (lf 8265123232001670463546) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510599237829) (lf 1103496268921569316) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 8191264178321450680342) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 12483117114) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1035937872572366920) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454554312) (lf 1103490772705525816) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211559) (lf 7674674293757002055728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 837764096207568940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 1117015860944175200) (lf 14564270217) (lf 14564270217)) (node (lf 15369789605) (lf 7674584199774221926408) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695889) (lf 102263910383674) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8265006136212335362102) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1130534357749841932) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 7969786150348663422988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825393673) (lf 85770363600924) (lf 3825393673) (lf 3825393673)) (node (lf 102816351084699) (lf 1116994970625966138) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441748119) (lf 1103490771497566246) (lf 119311441748119) (lf 119311441748119)) (node (lf 794689) (lf 7969759141945038684196) (lf 794689) (lf 794689))) (node (node (lf 123158188490896) (lf 13422690376) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111478853827) (lf 1008918475173527628) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305051) (lf 1103496270666399806) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 7305793459875714990136) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899086345) (lf 900805696709787676) (lf 4899086345) (lf 4899086345)) (node (lf 1062946280693907620) (lf 9150548925446248644652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 927853687049044106) (lf 1103458883646619656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15504007335) (lf 6789194527430081380360) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957257) (lf 1008926172627337306) (lf 5435957257) (lf 5435957257)) (node (lf 12416622757) (lf 1008906379606097974) (lf 12416622757) (lf 12416622757)) (node (lf 123709085573325) (lf 1130522263792844822) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 8191093041535610290198) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 11543756844) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 1008911878103760960) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076798001593970114710) (lf 1103489672254357546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 7231952430489609371686) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 14227996756) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1035944470044786772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69825364451407) (lf 1103496271203270726) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 8191327247407931654200) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 8781623070961850581072) (lf 548883)) (node (lf 10847144912192639614982) (lf 15033417824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 117655261233238) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018385) (lf 1130534362850115672) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 917515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 900818889037381684) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 1130512367248523272) (lf 130306155323533) (lf 130306155323533)) (node (lf 58830516477995) (lf 8781532959386884407304) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 9329164394) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 900822187169611834) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134467) (lf 1103478676735262756) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7969849206241004863510) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 963880278534307912) (lf 12953526449) (lf 12953526449)) (node (lf 136903762043093) (lf 1103492971191943216) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7674674290458467172394) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3293535) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 6863008545114027376684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 119855224012890) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369789635) (lf 7674521149379438624776) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 918834388870463542) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 7822257256844736544822) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 7453160222693544607756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 900805694495195164) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 981886981804605498) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834406084) (lf 1130525563267301412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735103) (lf 6789149501329412243482) (lf 8523735103) (lf 8523735103))) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1117002666804592712) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224275530) (lf 1103496270263746616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 7674728336952530599984) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 1351106279510458404) (lf 8486367059599694495788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1117018059967430756) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901))) (node (node (lf 1302663) (lf 102263642112058) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 900819989488533558) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 1130494776001740822) (lf 44535523156041) (lf 44535523156041)) (node (lf 1666396739890462770) (lf 7969822179145682452492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 153937533927446) (lf 102266124582956) (lf 153937533927446) (lf 153937533927446)) (node (lf 1126002723126591642) (lf 954868681635692608) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 119311441649815) (lf 1103496269055787046) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 7453313358275015016484) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 123158993305676) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 112158642667596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 1130534361105285182) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 8191237175415384080440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900799099506311300) (lf 11543863340) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 981879285223211052) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1103466580228128776) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7231952413996934955016) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456909) (lf 119856096477274) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 1035927976967716918) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085524113) (lf 1130494776270176282) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 7969741119849947774998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 112162266251316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 1035933475868033088) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426882133) (lf 1103492970789290026) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1117009263874408532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 105785658228184424664121374) (lf 1103503967784779846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342661) (lf 7674728344649111994430) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1117010363788755030) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321433) (lf 6493884492663606050824) (lf 15101321433) (lf 15101321433))) (node (node (lf 112710479126669) (lf 1032203) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 963869284760207412) (lf 16040583343) (lf 16040583343)) (node (lf 8117504253868195217548) (lf 1130517864806744072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8781541966586139164680) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147990675) (lf 9329164400) (lf 12147990675) (lf 12147990675)) (node (lf 9076653868811560468630) (lf 8486421110491804434490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1103486373316771876) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7674728322658879438870) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112407) (lf 12214730806) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 123709622493385) (lf 1103500667773452336) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440925) (lf 8781505956480817807402) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 819749697698054188) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 1026943867859796064) (lf 14027399365) (lf 14027399365)) (node (lf 1035953273856082082) (lf 7674539163777948139528) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 385055) (lf 900822189384204346) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 8486340043499488362550) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 1130507969470382092) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 7010501415318493364236) (lf 16040902862) (lf 16040902862))) (node (node (lf 84023517546408279781031942) (lf 1026906485403975708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261812) (lf 1035930175990972474) (lf 136352328261812) (lf 136352328261812)) (node (lf 48934106488855) (lf 1130496976098770982) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040497) (lf 7231952423892539605018) (lf 1040497) (lf 1040497))) (node (node (lf 12953297041) (lf 136352327729216) (lf 12953297041) (lf 12953297041)) (node (lf 46734412161093) (lf 8265105227498765598796) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 1130525564609478712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7969930285327948841008) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 900814491930394668) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1117019159479009382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 918844284475113544) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 954863185017077814) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1103483073842315286) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 7969930265536739541004) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 963875880890449984) (lf 69823350956091) (lf 69823350956091)) (node (lf 118211661586583) (lf 1103503965637296166) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 15235063971) (lf 13691125836) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 9150548947436481200212) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 1130517868833275972) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 8191246182614638837816) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 13422911560) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1008900882987483180) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 1103473177297993736) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 7969822176946659196936) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 119856096591962) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 100064014712886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322190992) (lf 1130507970409906202) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 7969759134248457289750) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539877081226) (lf 126455917625396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327662) (lf 105561572900928) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 5973401673) (lf 1103503965905731626) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 7453340380972290916390) (lf 3211535) (lf 3211535))) (node (node (lf 125906229502117) (lf 123159932829786) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 981902374027870294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025195727) (lf 1103496271471706186) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 7674737355146901635140) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 136354877866086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 9150593986731289870426) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101272273) (lf 7674476113383164837896) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552966797) (lf 900814492802809900) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 1008905280094470196) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898083468) (lf 1130525561388253192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 14295474309) (lf 10469851164) (lf 14295474309) (lf 14295474309)) (node (lf 4362543157) (lf 918836587021303866) (lf 4362543157) (lf 4362543157)) (node (lf 186922882998340) (lf 1103490771363348516) (lf 186922882998340) (lf 186922882998340)) (node (lf 2056379) (lf 7674737329858134196246) (lf 2056379) (lf 2056379))) (node (node (lf 1302679) (lf 117660227125306) (lf 1302679) (lf 1302679)) (node (lf 6644392003) (lf 9150593976835685220424) (lf 6644392003) (lf 6644392003)) (node (lf 1008925627905638600) (lf 1130534360165761072) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260709) (lf 7969930282029413957674) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 7379535393577343860780) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490495625) (lf 1035951068054077536) (lf 13490495625) (lf 13490495625)) (node (lf 1603336999258325028) (lf 6493992579054663139336) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 981886982677020730) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 7379562420672666271798) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1103496267310956556) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 7010528436916257636364) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963857191810515078) (lf 85769424027676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629402) (lf 1116994970223198266) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103367511432038939215151126) (lf 1130504672680280102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991329) (lf 6789149506826970382372) (lf 991329) (lf 991329))) (node (node (lf 105563720745104) (lf 117661166649416) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926090784102505085681668) (lf 981896877409255500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956933029675162) (lf 1130511271360757822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 7453340390867895566392) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 136347495825514) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 6789167505832317108232) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 981884781439172662) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553901283135817486237712) (lf 1130512368188047382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 6272631657866327261206) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 126455380754476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 981890280339488832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8191327264458147414166) (lf 1103478677137915946) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 6789167522324991524902) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1008922872280514644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034775) (lf 1130525565414785092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 8191264197013148352568) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1269899) (lf 15301959780) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 1130500272620437512) (lf 130306155323595) (lf 130306155323595)) (node (lf 16711999689) (lf 7305766411889671651336) (lf 16711999689) (lf 16711999689))) (node (node (lf 1204243) (lf 123154363039840) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 7822284280641524072506) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 1130517866014703642) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305739397988488773654) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286299) (lf 12080627764) (lf 1286299) (lf 1286299)) (node (lf 860289795624386718) (lf 918844283602698312) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510288981) (lf 1103483075587145776) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682631049378) (lf 14630649946) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023109831) (lf 1008923971792142422) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610245099679) (lf 1103512764146368586) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162443) (lf 8191291225207982391364) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p41421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44460c09110a25f03943de82a3070244b60c381bea1ab449c058825d1b3e44ac65180e500aa095c6be8271048a1c7c1bb90d506fe0e041c582931b7635740e782a30f7a1d2c3d2820b05e24414675512ba24e012c02e911f00d541e61519079041544a642f87a4a24f02c4892d1132241448e430878ca2431c8438f826904da02041479102a23f02c4390871f017e030c062837b055e03b4134911d84da440e0e98242816343d46be80b12226367c1248cc701da43d46be91131b3e02c41248cc700fa091c8818d32a06b11bc38e9083090a12046fa8de31c12016c2528395081a446470884c10c0e182c30685312069446e42f87f0a233129402d8195017a1dd43bc874b0ea620243fa84dd0bbe0fba88bc78d222b21843bb511383421c7c144838d06f5444638f871d221f01fc0b9510d8dce1b6c02f806106264352885c71f03420e2c1bd510981d601aa883c1a721794416083813ca207012c0c380a0a2031e0c42587aaa1ff217c3af50fd83420dea87dc14300da10bc2ae50f988de115287bc86510a143d638f82a181020a82879c48108d1417e041905e90db1d643d640b18e3a1b9436d896712b602c443681af034e384468285e50b5a256470090830acd21b64b3886d21cb1cec4a850b5808201aa422c863108921b685a89610e3e253c437886d1afa08ac87250b590de1c7c4a7871d12b6246c0b990b4816321bc0d590e301623412878c301027943b63d680bd0eb21df2871c71f0e3a438a058d0ef0356258438f894f10de21b46be822b0e3a256c0ab891b21ca0ddc175830b01623572436c71f05430a3c11f40b18e3a256c38f894f02ae246c6dd886b10da258405881cf0456082c3d487530ef243944a8837b01b20a246cf90ed1c22436405e82a112c543b638e86db0da6181c30b871b06462592872c86b10da1c744ad896701620e041c681bb1b3e257486e85e11c1202d68158e1081631c7c05a80b7031e43b4682819119d602c4872837f0f7a0bac185874b1aba1e941058a6d039235f44379094840b013c85f41ff83fe006410250ef8e3e0c041c58376a1db063c875c71f0e3a43a603f90e6a1cb063c05b80ab0e3e02c41bd8381071a0a8c6cf4a6d816e02d4493c1cf041502c60c780b7016a02c4055871f0e3a032c06c829305120a3c8728d5d1b3e35f470881cf0c16181c493837705d6082c3d287a70e961d3c3de87b3054608bc5368d0521cf04240bb4a6d8e3a1b6c369819102b633ac180854b1b761c6c1918a6c924f063c05b80b101561c741c090e7054634143de874b0f6206ec117815b02a6249a873c71f0e3a06ec0b950e58e3e1c740cc819519d63414871c10f02ed438615190df817a1ef442f8774a1bb1c7407482a30f7a1d2c3ba80bd0946129486b50db8092028286cc71d096212b486bcdf52106380286ac71f019e03441bf50d3a19234ca868c71f219f030c866c0c506fd432e03082932193074410d50c7835604f2862c52b0255430e030829303a20872860c73514ad29fe85b8a7b94fe1cdc53d50bf81e601aa85ec71f0e3a42ee03f8176a173131430550b78e6a1cf453e50b582ae3412859c6e50db6100c20284c50ac10de6262862086ef0de406a8376a163035c1bd50af8dea0f3c2ea852ea15b1bd42c7871aa157076c0ee86ee812f025c24f50a982ae05ea3e3c8630f8d14f637f83eb0a79429e38486f106561c6a852d06500611f4643287d090ab140428d42f9826a0be2414c8550d9d1e5e3cb881590ba20523edc82910661f6a851c81121432194411475d903e16bc3ae8824a13f204440ec8651039427638f834b069a0b4c11e47c990ba1f2284dc02b005a18da84cc7030aea425e09a853ea12b0a3c11d44fb851a08f2278c4f1018e13ea849c56d212313fc28c508f802e00b41ef508d86960d3c04081d3051e08f2845c05d01ea01aa843c5cf210d01c602e844700e142262e89087838607040d08390a10b0b9408581248acb0ea42b25083810612fc1d4846ca103041c092507f8cca1bba83ec1250056080a83dc2a520f31e9442f87bc869f1c7c1a75077818e035c0e0507580c6100c3858400a0e70174079806ca0e31fdc4258782a0df018c25f906d880641ae332866d0ddd41a616382e8a0cf03340698030a0cb07540eb86eea0c7018c25f8400a0c3020c64f905f898211b282ec7070c01416e1738124a0b31c642d3444380ba03ec221806ca0af03cc0cf81bea0ab132406d5053821a1452828c6dd0dd21582827c1a30c054136079904b80ba01aa21ec0f300ba10f403650498b5240ac8165047820e049a0e3c5d1093d070e0e380c30385411602e844500dd410e34d872aa083186425d84f8a07f1c7c5a0503d8d161a14382871aa077017421fc43f00dd40e607c9037871e0ae281ac3ef09ba40ce3f8903190be20222b2c083097e11922afc5650dbe157a817c61d0e5540b664985ad193d184e0d181c10c261caa813c5610abe1c2c211460581060e8c81344238972018c21183a10805180630280d70c0140ae0d18619205312ec303443980ba03dc21c806ca04f11ec25b8464a04b143c28886ed0dae0ba4811c1fb03e600c2810c69b0dca1b5c80fc5d90e554076148823ea037076411d50198dca1b5c34d90178ba21caa80ac44f0b65404e27484ef01b54046284850b00612f1626a84d91789) (ReplayFast.packedGroup 6 0x179451351e781ca038463c90b51955477607f810123b9479638e85310a76182c6ac51e381d202f28f0c8650fa9477e07280e1229e43cc63451dda20e33ba8edc0d706fd476638e8083210611a465d84811bd1475e5b58b6d0d4e2dca3a7c07b0e3a451c67880bd0eee1de43a787530f1a1e040b081370b5a14c43058d78a3ab43d406e80e901ca03846b98c7b195a06841c5805d008201b403e80a523a713ac0e251d1834e43aa8e7c53517e947361238ca8a3971c7c37386db0342442c189837ea393353432f8de4a2c7458c04951c790c21daa8e2c71f0e3a30cc5a2822702b6437e86f82a4a38735448798caaa3830bac49351bf8e3a33bc67e865f210633ea8dec54f0c4146ee38e80e9205635428dccde922fe38128dbccbb22fe331287bc6cf21ee20d2396c72d185d46d635386a1185d46ce07891b1809602828d7c07b235e01640d5917f1af21c7c0ca91b1017a43843bc83810ea60ddc3d482eb042146c60d5917f1af216b40ca807b00b2434405e91af81ba03a40728d7318f610bc8cf50d1848a01ec02c871f0eee1de43a787530f1a20043d48211041a0bac006801121a20dfc0b08455019605e4237808d014e32b28d6c2310f4e21843d95145a28a1ea28d5c059230945fe262917ea3531a8c61451a782b62ce283dcd4d19264614072907aa34b1dd442f8768a34701f402080a0a3431c7c59d86a3166d24ee38f871d184e2ce40ab893aa33f017c021806ca33b00d43ac8069041a1d7c008874b0fe20fc2879c4b721e5466e25784b31bc945663fd875b817a1d6c3bf47598f4a1eb43a587590ebe1fe48ac51998ea6465e3bc80bca32b453c13b871f0e3a45446788d6d1ae631ec25986c7184e2ce40ad9193817a1dd43bc874b0ea61d7c3fa9159a2b201a28c8c0bd07e21de48c7c85b0fe9463612b823ea3171eb441887f8a313016402d8d4898ab01e413b871f0e3a462425486c718aa309c59c8227054a1ef43a587750f4a02f48c2815b19dd462638e8d511bd2461425987ad0eb21fe41f883f5073214c46fc84c10c15461e0e48242a30b073c10650f380fa1c748795183844e2ce28c0c3990a760fda8bfc71d22ed45f60158242a2f7016438f820b124e07246b0828f0485360638f82eb05e20ddc1c58d80a2f306ec30351778ab2182a8bac71d095e12cc8b9cd912106363289fc68d073216b422d50e380fe438a003c0790492038400350d5a10637c265ad0d5224243d414980610e3e44fc65a8d6303420dfc1858cd1028e45c663d916d81e645828b5c71d095212d46b9902b1af145a607f8101220e33c28afccfb210633f265ad15f0162435489f91210526018438f81a106f60dfc1859169196a32948b58247195245b466086c722df288c11389a8a2db03ec0a3904518d145ae02b838104fa01e48b582a7198203ec437896101b61a3425b8cbca08b011482242a781d212a4153516b832243ac65351698492459e4b089670d46258a8b2c08f0546458e3b588610f7d457e05890d5227e0a4c030871f196206841bf82eb0616457c66a80571b0209f403c871d2056365407184a921d633cc8a48101017a1de43a98781026e14c40a586010c2e36628afccd51b0209f403c8d9b096a457c8758cf2a2bf066402b810122be1e043a98779017a037406f8c7f22c3010c035515f8332015c09b853b0a6a051c6c68d9918fe10cc8aec04320e5453604184b701b544fe149910aa1ab0a4c030914d03a244fc0d090d496db2ddc5b886ab16d945563c0914590b61de286ac29301da4534025807d21aa0184058871f06f60dfc06d8381061644448a2824522a90a9e05e86c70efa0a9c3e1c7590f85455638f871d22aa451c8a4915b205613048ae819119ca3384363868d167a056c615515d99fe33f4363868d1445456e8ab8d03033233228abc191032a33a28aad15522ae33528acc00507e1455e6c0806100d6051c63f5155a2a2128400380e901ca455463d90451ae5455607280610e3a01ac638914f096e412464991538d1a27f2003c2770e3a0a8c87087bd000e015c02d874b19a2337c3d8908304621a34670515180ee01e4678514f81d2039464b514d852601f486a872104ce452e0769144a29333cc0c88cd4a28f33c40c88cd0a28b01f40c390daa287018403551418a7604da89fc2ff04351e464258790a27b068406d4d1d9a3a31d42088d20a2771c7c11389ab0d562692893c96112ce1aac4af50d58e3e44ea058c7210e3e02c4893807d21aa447c149911304ce44ee0ec8242a273195c1fb513785fe0dda88fd0d51a6635740e5805901620914390871f223e02ac05b818f2226367c133828f06fe0dec89ac2eb070241e288fd11f2226367a88fd0d51a6635740e5912700fa447c05882450e421c7c38e86e70dca1b6c14d8267051e090c00c80210056441c6828077226a44cc07480e51c12328c0d0910b2056110c1bf80db062612e42ae813ea26b1c7c147912700fa090c010911f0942436406d81af1c2144ce13980590e3e02f4870877907021d4c1bb87a922630bac10550d58342435287fd0ff0f4944be38e90dd21c2382486c80b4a2570a4c18950d5a24e447c89691272222341486a82eb016209746cf912b1946039402a82571afa09c403c807d223e09141c0836d0716443489780db0e9612843d290e1124e06446ae830b19d5)) (q (ReplayFast.packedGroup 6 0x57a92acd610676361289bc71f226d494e0409212a4a31c7c04082510481431e083805f218d493e358876ca49b0cec117524b8a06177c2d852478e3e491a924c0611109491e0d3828906f5491603c822ea4871c8438f826d04d649061428242a4271c7c909523f8cd60a5435c523d99920524680521b80ba486a91dc38f061d48e614380f9057148de40792358fc61dca919c37b01860ae2918c7b90ee320c43b8522f81de0974158522d8e6e2dca915c07d01de09748d85229a22633ca912c04520991d6e3ad880ea42707641468242a40f1ee400988310ead4816674873319d54806143821aa17f47ac6384aa38186033c8b0497980be25e24d9c6bd1a0925e60838889833e04f2443c6bd19d5221614390c8904719c411047d58e6e2a8a369d21318c505ce513920102e61f5467b838b19ea1b4c4438147245905ce38e8a2711161c7c0ce8173037648923eac6d3025e1c7c4d38a270dce1b6c1a8835b132a48bc18846d38e3e269c38e89fd144e221c36986e70db61f544bc882324520ba402789b3110a48141ad899524120c440cf8107217e04fc638814d1a02152c68185e1141206ec2c59046910b26cc3ea89790dce1b4c41182e9009e48a438f89a70e3a27f45138889110e22144459113034248ac8e88107217e33cc09e813f18e20bac1b6830b029a03946778d0104e6487c2a587ad1a0617a441885e7235b1df405e49b38e3e269c51389b306ae481488981a124560ddc1bd91d106160bac062826f051e33cc67781bf19e246b40c38249194d208e3ea89790e3e269c5138823240a0e2c900520599ee438c66d482386ae0d6c4d9832713291f5638f89a705821f54411831905b5480639d89b290471c7c445871d2452208c9038cc890470b5c38e89fd144e1b4c36d90e3063e0c8491989b3144a204438d8865240a208c4f285010b62041c09485e1037628223eac71f134e0b0451386e70db61f3c3e287e710ca206c3ea9201067e26541a89231062248a487192338e3a27f436986db0642289438d8569240a21544f252058e3a27f451385990b1e28243009204a463289c38f89a705821f1443287d5067e0d5c4d99201132a48be1959226a45b45b4638522ba3a23322914ccd921c633d2409c8631025489e39a8a24a44b1ce4504522385820b6a90dc0f522c140fe1218d6495970e0438f8acb243640fa910c6c7167946b602c8cf122a2073c8d68926a43f016438f89270416461c6784acb95960d4c1ad8b7295972bdc1ab8acaa43b1d14630521b86b22ae290cc2350f6a216c3d49217a30a485632b86b6a4271cf463052119b8a12bc6e7520d80fe1c7c906520f834e0dfa906c241047e00ac06a90bca4170724120520980fe1c7438f9207833a439a902c5e11a05438e0d290e2a40701fc38e871f0212060c0ba520185860d6c19f51ff852e459e25e86bc840f081c8b380b0a05b33c43468cfc90d740b46384207a1ea068436d86e7052e1c7c1bf820723fe0c4c871915122d20dec1c0871d12ce253c4ad886b0d7a128426184bd099217a487080e91c0a37e42d68cfe8bd3056c2f48d02a3ff0a5c8fec66b0d7147ee25e80daa2d309c41398d36a283132430350eb80ae35e46b6916903324502824c3990025081e14d8207209243aa8f7d16b06fd477625884ad23b947b607591a2a39b0a5c35e50db8186032486d50f180be06ac87850ef852e073c8779132a2d7035c35e512785ce07f2877c4a10d79081e1039049852e442a103d1eb040d1ec600b90be840f258405780b121ea43bc10391d1228d081e139820700b21c7437186db0d1a449c4b386570cf21a8c841907a815f0a6c057475390be1ec23a7d1ed239a32b2038c04500e11d2e38e8d71210635b2356c05904ee02f43bc87530f521dd43a587bd0e3e073c8c289272266195c175913b06ee289c1c086a7055102be87580af016102ce040828f0e3e08fc1218245039244ca057d1eb21de09dc38f871d0342442c1c580c5019603641478377037e0bac0bc80af0e9e448404f911108d202cc8f780e5229e31ec638904922a502ce64980e523dd02be38e80af016612a425784b5096645ac8f486ad0e961da48fc8df9205637f28fcc71d08d24764237803501211d3e38f838b06ee0bac885828f01b2032c02c82770e3a1d3c841846d23be00b48839151017a1de43a987a923e947de0e7865f042547d602c89270422197c6b6474f8e3e0e2c1bb82eb22160a3c02c82770e9e324c6b880e500f247ce05e91d5a28a249a3a7c1790e3e0e2c1bb82eb22160a3c06c81a121de016413b91f322221d3c34691ef0e3a03948a78c71209227f23a7ccd122d247543a751f380f605e40d0805904ee47c405e87790ea61ea48f98cd122d205fc3a751f380b209dc49351f181ca038463451efa2a2016405e87790ea61ea44938cd122d21d3c6b851ed849a092468651eb80ba45b2358c85b0ec51ab602c82770eea1e9405e91850d5a1ac451351e98e3a324c8418c8ea1d743bc87551e78d1a3532875ccb521d634dc14791caa1d732d48758ccea3cb1c748f451dd9a9a420c6a450eb80f232d48ee80b104ee1c7c38e81a122160e2c06280d101b20ddc17591e723ca43ac8aa91e9895212d46a8902b1ab143ae0c890eb19dd455602b80bd22aa04da8f2c71d0a6247943058d491ab2420c6a6868d13fa) (q (ReplayFast.packedGroup 6 0xa0439685eb01ca037c93a8cd48e5b035c06786db0dca195c32f8cdf0812100c21885608bd743b410642f7800e035c06a8887000e333c13c81a319d249cc0ce8cc90e3a0bdc670839d8b5a0e1e346872c85ef06746648077031e035c06480550e3a420c234846d19be11bc016801b07260e8c32f8cdd007210441f887f10fea217c42d87e90ef20efc05e851701be32940c3812685e70354064871f0392073c1218cd0800f1b9c36d812f23ba0bcc003835105ea0c5c1ce8757070e037c0d182f505ee051c3b842f782020bd413f80d701aa032402a871f05ee0cec2f582110416195c0e481cb0d82090c8818d0d1afa32b4399922b03622b322f5c18f0e3a1eb43d4883110b61e143ef813706c6178c2f28ac5036a2b721c3c2f5073a040403b827f031e01540a381a30ee20e1c0e5820b0f5a1ea4418885b0efa1e143ef80bd026e17ac1b147718e3e36dc6cd838f158a1dc45544757a3ba0bcc00382f5025e1b9c36d8351062e0e7402a80e5254e1d5c0d18e1100ee09fc38f89291af20cec4c04929831e035c06a80c90e3a1c7c121823f005e091423690e1095e37f23abc05504fe0bd407292a7073a01dc0ce818f01aa032417b87570e6612d493f47e5a4fa02f23abc71f225e499c122823e873b09fc0ce818f01ae035406492b1243e1ea442d87df06c61ccc4d9438781aa0bdc19d9103070e0e3c5628acd02ae178449481b3158d0e1e6b192511a290bde38e871f156a2aca003c19d257a33dc8ee812f0dce1b6c18b80d503464aec17992bf05e2368c00382f7254e373a17bc19d19ee01dc81f812f031e035402a871d050212d417b9271070e08343d688310efa1fe405e839d01be371465b85ad24ba2d6c1cfc68d1ac90e1e38e865f1b86420c6e285ad135d0bde140805501ca02f43ba877910be216c3de87a905520834350865723ad001e0ce8cf700ee063c06180d50192015438f81b1071e49c40728273254e373c25a90e1048a08fc6b28007048e32dc8d88d1885e704bc0ce80d52572068c17991cb19ed0bce06a812f25724aec8ee80d70dce1b6c95e8317253640fc0808077031e035c06a80cf00aa1c741798dc901ce129c05e87750eee1de442f886110b61d7c3a6878d10021ea410686570d82373c32f8dc3210637142d6816102f20bdc1c980050663100c205806885ef030c064805500261154019803508de028c65b42f3a57e0bc46d182f705e640fc0808381025e0154198820d0f5a20c43fc839d1b8a12b42d68386873b035c064871d210611b46e183930a7612c41fb433181ae035406786db0dca195c3608dcf0cbe370c21684070ac2187c38c81c320b20484198438780ee063c02a877d0eae1e4c05e816101ca05e4952838700261f941ce839f2583218c429c8530d9d4afe81f810100ee063c02a871d257e082c3d688310efa1e1409b81490a76372c6e190831b8a12b42d680bd15c6039c2f18dc90c3e2b7295fc0d701aa4a6e140929aa57b04bc06a91caa577472c6e652b9a3ba04bc37386db06a20bd418b92b88ee301dc13f80d50192015438f833b02ae35e4121823f24ba07241228cc50416037c01a808f0ee21eb295cc71f13364ade1ab8980a56b073c19d92b3848a08ba958c1a31a054abe42d87a904154ab630f842b09f12ad608080770bba04bc0c786db0e3e1b9455e85e70bc217948aa8ab5156215842c8806715554776097819d01ae0354064871d0dce1b6c38f86e519de472c0d183171a8235648ee92830b5a3534841846d1a92159c017853b048634dc19d8ab106b22c92941c71d0e3e4a0c1a98359165d477606a80d723ba4ab2562c71d0e3e2b145af835b160547760d18d5901aa04bc8e58d410dce1b6c18b819d19de1c7438f86e50e66477469b833b157a2cbc2d68d4d026a420c2b38b24a3bb068c6ac80d5025e472c6a087330506477437386db062e06746778077031e035c06480550e3a1c7c121823f005e09142368d4d0b5a2d7c57182ef1a7e0e3c69d80e521c14ab635e8d5ca0b7013c82d52ab95e61a8c57852a986760d7a953c0d701aa1af23e0c6b10f814a9606180c9006600d401c8cb7254a36fa81fc0d501921c7c0e481cf207d4a9624680a2a54714c43068600a543195c360529f9afa4944699529d84f609c46c2529b8d7a373a94cc0d701aa12ac2578df11c2219d633a86c0a52f1a346fe51dd8e3a477294ac2831af944e66b282ef1ac5347606b80c900aa019438e8d25210611b46908393074614ec68e83ee8447035c06a80cf01921c746e2908308da370c01783930a7644e411152938a762c92864c0d5019e4322869c2eb01aa033c869529188220fc2947c65704394a361b1928b87020ae2944c0d701aa4a1e33586c0a50b12d486c5145a28a0842941c71d0e3e2b8c1ab8ab2a5031ccc1b1527f817a0d8c93ec77b24f7212c3f052798186035415c5277870209141585275a4ba3292939c71d095a12c4670908319bd49c66c282f519a9483e38f8289241d445600980bd222a1d32937c77d045e1ee641887b8a4db444c6b251038e3e34446b080812205499e9338d04a4a3074c928526b850a1af2934c7f507dd499e19d8d7c8fdb216c3f6526583a609a2931c2851a6d498608390f0a4bf1f8c3fd525d80fa1c7c129823ea4b70a2c35e5259a34a02f292bc7770179445e19d80bd222e) (ReplayFast.packedGroup 6 0x337468a51b181ae035438e86bd250a37c494c912ea1af1c7486b513f8e3a370c6e690830b5a371286dc74b0b5a35e2097c19d000e494c8a8818f00aa2b1c8eb812f1a0a33c4962827d017934763468dc485631a8c596412f825e0ac456383e9000e494c38e86db0dca06840d190d31aca373c68e8cdb0ace14ec6e2868d0b5a2fd268acd6504fa373a097c2b123ae2b1c0ce800724a645440c78055025e06ac68a8d651b9e09f405e877710c2200468e913f1b8934760ce800724a645448eb818f00aa0ac45638dcf1aca09f405e80d701aa033c064871d0eaf11b48ee83a31b7d0ac68eb8ac704460674003925322a2063c06a80cf00aa0d4466e80bd0eee1de43bd886110b6212c3c687b30fea20b43ab92c5033e068c65c82b11a3a057c965800d020208bc12292c9229633341258ca49a3b068c0cf800724a6067406b80c900aa1c74933833b243e35cc6688d791ae2105429d846d07260fba65cd1510e3a1c7c65c8b2f02ca04049024cb9a4ce0cec6688d790e6614ec2f942b182f20674003925322a2475c0c78055158e337405e92c502ae033c06a80c3031e001c0ce925322a2088c8eb8ac719ba015405e92c5033e068c96592770eae1de442d87f50eee21843d9835101ae0324391871d0e424b2415892b925664aec68e824521b632e4952849a9a3b0674003925322a208bc11981cd1a6634bc3468d1c8563033c06a800704460d44929819f2592030c390808504d646c40da82b0a363033c06a800704460fa45638351033a494c8a891d7031e33740cf92c90e42021413580c303464b2c93b86e50db6159c3ab91b10816105c20a8e031bae14ac2cf51b1833a001c929915123ae063c02a8ac719ba02f43bd884b0fc21de442d87f50446030c06a80cf03864a4c1c0865706c20fd42f291b0a5971b9436d83e90ace1c7c6be8cd1219235e2964c6e70db62214963d03906214b168eb8ac7000e067406b80d5019e032438e927d08da47741d18cf8a58714ac2d352bf88de11a295ec46f09b94ace6688ca5199a436c0e692b2a577035c06180c90e3a11a40518cbd0b5a331295cc00724a62b1c66e91d7044606748a8818f018603540678051009232b493b8cb8a54b0e8c2364757833a001c929915123ae063c02a8ac719ba02f43bd884b105a1d5c93e92a51afa487c6b852a5958e1d5c93e819d000e494c8a891d7031e015466e80bd0eee21843d9833b257208bc12292a4a5732b1c3ab927d06760674003925322a2475c0c7805519ba02f43bd884b0fc2088c06180d5019e07249298cdd04360bac945835ea54b088c94dc0c3252b035415a529384420ac4175838106bd49de02a80bd0ef6212c3f0877910b61fd43bb88610f6610441ca83f10cae087411081c905d608bc93b835ea523006410e52898dca177436d83e90ace1c7438f8b2f164a16b493fc53b19c149f60039253033a49d60b9902d1a0949ce65e8cc70b5a49c6346845aa43f063c0cf81a319a235e429d87330b5a17ca66ec27b25291d5e8eb8ac7033a001c9299151031e035c06a80cf0192015438e844b08d211b423d87571afa35a414191dd01791d5e01791d7158e0674003925322a2063c06a80cf00aa09ec05e875723ba378c67c87330676067c2ee83e90db61c7c3728567252633728eec77910b61fd41c9802f00aa104494783f08eaf0674003925322a2475c0c7805504f602f43bc885b0fea035406781a3251e1d5a8ebcac7096612c40d18e10a363015438e83f507e214c41cc86010ead464e2368d70a1a7068c0d08dcc8447001c11190d31b0a4a2465a50d3800e494c1118d61033a33cc19d80d701aa1c7438f90d31b1a420c6c886751b3e457e346872f168143b613d833b001e00440b284530469434e0ce822319e6001c9298d6106764a248698d9ea1b300bc10d50d387d21b6c38f86e5033e068c66a85671b36432629d87331649088e003928904450e7602a919284470674003925322a2015438e8cb5156a43240d18cf71b9e35946e6819f19b604041ce8222a19343b40039253196a2ad486990c9095e457a864c1a3000e32d49298ab521da434c0ce9151031e015405e87750ef6217c42587bd0fc2436439992b11af20cec1af82eb219246c469750d9833a001c9299151196a2ad40c78055017a1dec42587e121da0d8c175877510be1ef439090c904ce0a8c8a5874ea1a70674003925322a2063c02a8d7d24ce068c70890d9017a1dd43bd885f10961ef43f0835f21a646c612382a2a1db01540ce8007196a494c55a838521d91d5e06b80c900aa1c746fe908308da37c41c983a30ead457e38e84b522bd466e1238a48a2bf12cc0d18770a25f420c6fe50eda4a6454438e81a319ee373c6b28dcd033e336c08082230d1a16b439d8c2e8447063c49480bd0ef2216c3fa871d1b8a088c84182eb1b86435629d9154a0b3466c6fa84ab1c0134566e681ad19b534363ba80bc959b43cc6e24ac7a512001a55ad29d04ea3592554d15119e226ce0e785ea935f1c7425684b122bd24a638e84ad096237148418dc2910f221c14082831a81221e6ae827f1b9d1dc686a8dfc8eaf4a446ef43318ebe0cc2396c71d1aca35c439985ad18510bde32f929085e71a345954007833e068c003819d031e035406480550e3e33246678ce900ee0bcc93982f719a2090c01792a719d6)))) (q (q (ReplayFast.packedGroup 6 0x496404751938046036a864c01d00ee1c8c38e87212326020c261846908da11bc1c983a3093e021496e826f052e2b34864913ea5bb4b848c952cb848e081a8c9c01d0b5a08a49598dc5052e442c6d6c1471b5900762d6871d0e3e0cec9658021003a008c06880d30486464a114c15d02b6001c38f82290ea2373414b837f061635648b38007052e1c7c1bf82eb00aa381407391f325c237f28f9ce0500ee128c96e91f31af14b7670284a300ee02cc824d1131b351d4603b871f067635e4040921305224b541218d591bfa07240e9827f1a5e00dc3a891671c091d4602a80e7094617ac05e86570eee1b0443084c70e9a41246f8422980be4b2c114913f23fe017c9658229227e0a5c2d6815b00ee1d4497091339bf2129c96f47518452017c96585ad02b644cc86d84a725aa37e2114c05f259616b40ae815702b601dc02a871d09624b7497184cd097a47fc5668dc501be00d4041846908da11bc1c980910eda1dac42d88610ea21ddc009822901794b8e0ad85ad00be4b2c25892dd00ee1c8c38e872125be020c261846908da11bc1c983a3093e0214971826f052e44e456652e380ee056c2d684b125be4b8626186bca5bf001c02a871f1b8a37e414b80e706fe0bac1858d4d23e709e48f952dda26612f491791cd1ac944ce02f80070e461c7439091330106130c23492d508da35941d18297093e4b6e07680daa26701dc38f8d711b8a37e4040828f242608fc07382431a9a09140e4913325b3444c6c852cb8b5a056c03b871f06764b2c86d808124260a4412181c925aa379496984b90d794b5e078826ca5ab1c7c0408291048600bc38e84c308d94b4e02a8de51bf2353426380e7094e09fc36092d18cae17aa965c33b0b5a055c0ad8077000e015438e84b11a3a133407d84bd245e35c486c808308d2037c01a80db08de024413792589a3b12c42d68077000e1c8c38e87210856020c261846908da11bc01783930746127c68e80ed2272036c1488d728857015438f8d711bf20204909829101ce10aa93ec26f0d7948be25e91cf85221af289cc0772193039c20a91189a3b1c7c137827501b6090c0778d608857090c20a8d4d03a609fc692812f817a00dc056c7790d6201a2003c0d501ae067409780df01ce001c6538cff21e61af493e4007825e039c06f80d701aa1c7438f81a1034602b48ec91390d7a001c2158dcd1bfa384419d82f28857001c89c812f01be039c06b80ad23b2068438e871f21922cac597842b0e663472215d1390e3e1c748648b2f01aa035c09780e70d7a067c6758e0908562c8c29a85e31c1e187c593442ba272067c06a80d7025e039c05686bd1c1237d40d1871d0db61c7c37285610856019c58550c9800e035406b812f01ce02b435e913901be47640d181a1033e1c7436d86e50676336c6e78dc50d1a43242b091cf1b9543260d080d7025e039c0568007067637248648dc2800f035406b8007025e039c05686bd2272068c0d0819f24a6033c38e8d651ada33446bc8d7d1ae61ccc9178bfb0a6a35d421592ad8ce2101a917c0d501ae001c09780e7015a1af49298d7d034235940d18d790e66067c6b98d6d22721c7436d86e50ac210ac0338b9aa27304bc06f80e701ae02b48ec81a30342067c003925301aa1b6c38f86e5227e436c89c833b0d7a4a949178dfd0e664ab42b08dfb0a6a2c92956c0ad01ae04bc06f80e723b248bc6fc90c91bc948be05681a3025e037c073819f227216b46f8922f0292382a917c12f01ce068c70280d72193030c9564ac78c3e13e2056c1a30342067c09780e701be001c929871d0db61c7c37283e90ace2b1c0569207245e0cec5958b23165e4a2434687330446432467452899c2214ec675522f8dca1b6c1f485670e3a373466d8dcf1b9232dc29d90f31a3a2fd2903c6e50db60fa42b3871d1aca33446bc8d7d0a761ccc5fd40ad958e1b940d186db033e0fa42b381a1025e039c06f80e5000e494c86c9139159a0cec86482230b5a02b46cd50c9a3624324902ccc521e63812864c71f219146c666390f31c11088e7008dfd0e664a22056c00724a604bc06f80e7034643640d08acd0676067c89c8101158e02b40ce915101aa0e642d68e11198a1a341118d2f245606c49174acd9b9a372465b85ad159944e69598ca521e6339286ccd79195a35cc2d690f31ae1088e02a8037039a481c11a412f800e067406b80d50e3a04bc1118cfb210619d493e4223825e088c0ce800724a645440c780d701aa015486c819f0342068c90291b1017a1ddc3bd886110961e343d988010fc220b496586750e3a4b2c841913925924aec080816506764b3e6e692cd870e3712964cceb2592373a89cc71d1aca33446bc8d7d0e6617bc3a3836316be0e3c89c52cb99be35b46e192c982024b1619d8164a577336c67090ed24e14a5e3999296a5731dfc05e50d9825e0674003925322a2063c06b80d5019e032402a871d0342068c89f920521b646c405e877b0efa212c41887e1109a2b1c86c9083254a0cec8af8dfd0e660d841b282eb0e8a088432b86b4a2bf0cec38f915ea56733a42d68ce0a54b38442d690d6a1b3494c86d833b0e3a37d46f885ad0e6637941b2846d05d6436294ccceb095e338290fd2531ada19d48eb5205a40a09ec13e8dc30cea373a902d2531aca35b433a8cdca3af1d2c2578d7c9a2b) (q (ReplayFast.packedGroup 6 0x1f8497b8daca5b3039496c48cf9ae21c7c19d873311a2233c864c0fb01b5088e00e85ad1c0205646b8827d250a065403b80550e3e088c05e80e51b22444c6e2833b0e6626aa111c01d0b5a38040ac8d7104fa08a4003871f0ef2216c3d482231b8a0dfc175882325ee3532111c77b10961f8425c8de5018e034c700827d032a1b6c372833b0e660d941b0822305d60e040a181c50c3e15723dac0c70571056600e85ad1c024a140ca80770f6a056419847b581ca037c6c8925d197908a600e85ad1c024a140ca8077000e01546fc80e70f6a09bc05e877b10961f848648d71045237141498289243335343568d908453031406885ad1bf2380438f833b0e6608a41439218845316b4700873306761b8c36d871f045219e48e48b3aa1934a1403b81951bf2039c02a826f017a1dd442f87bd1c020a3c1428dc51b221b1c86447b58b5a37e4073801d1c024a140ca8077000e01543da83311ae209f405e87790ef6216c42587a90fc236b403092f31b8a4bde8898cb4a5e737e4700871f06761ccc46880db01f248666c891bd8d8e2d126d6c27d000e1c7c6a68dad1b8a0dfc17588229b5b09f40ca871f06761ccc46888cf06c2036c07c83851b210cc602a871f0102484c1218d4d004200bc0e481d30502349405e80370eea17ac42f8657066247223dac5ad1bf2039c00e8e01250a065403b800700aa1c7c06980c709960fa40ac8d7104fa02f43bc877b10b6212c3d487e10f6a44fc1bf82eb1046353418582ff1b5a4aca411c055124d1ed62d68e0104fa065419d873306ca0bac41182298676065413e873306ca0bac1b083810b5a1c8c6a682f52566050c8de81c482b3034c066801d0b5a3804942819500ee001c02a871f2426090c6a6802b03920a0405e877910b61ea410582eb027a0dfc95982f51b89007603b80550e3a007411481590106420c26192d508da37c46bc83a31bbe00e420892191c0a43cc66280df25c209bc14582951b36356412481cf045e01a435887b4a43301dc02a80e7094a1af413782971b9a064c05641598452007403b80551bfa056425e92f304de0a2c14a82970522366c6ac8dcd1af203940e7819325ee114490c52f7897a4bd602a9132a5e7459c0acc2291bfa01dc02a8e0501ce128c0ac80d904de0a5414b82911ab237346bc81cf032644ca978c7bd219105660ac86bc9a5f128c02a83991a5d4ba602a8d2f882a0fc20acc2291bfa381425180e7000e015438f80cd098e37c41cc841525e237341bf82eb02b235e469780b722ae0c2c6ac91f3924e4b5c3ac4d2f882a08a46fe8399094601549748dfd0946039c03b80550fea216c3bc80bd04e241220acc0070e3e0dfc1758e0501ce01dc02a9213048635640e481d31a5e00dc034875f10be1d24009815923e54bc611484c71be210541cc80cd0946039c03b805503261d446bc827b017a1de442d87f525d30fc496bc6570d711d4602a871f2426090c6ac81d304fe04bc697422980ee1c740ca85ad0452032c06c826f05160a5414b82910ea24b5c6b2913f1b8a3614234847b08da03941c9921525dd4b5e3a884cd04520a4414a828b04de036406585ad032a007403b871d25d2420c23490f308f611b41c992e725da015435b865725de352496b8d8ca5df0154258919925d54bb607280df19614bae02a87f50f520fc420891851a894b9e2d6819500ee015486c874b1ad2037c01a84b125cd4ba61488295051609bc06c80551ae236446a680e525af073c38f86b70cae08342f587a90bce216c5a287b50fbe08bc14f83608ea308a414b826f01b2032c2d6871d0ea244fc6e28dc9136711a4236846f072644e23a8c229052a0a2c13780d9019616b40ca80770e3a1d4496b908308d211b42378393074648544d952e7882202b605680bca5cb202426f49b3832a01dc4d98d951bd2375c07284b125bf10441ce49b3832a01dc02a80e7094e44e44d98d48a5af01546fc8d4d01ce129c0e79133a42a17aa864c38505511d46114829101a216b40ca87508453459c35e8229219216b40ca8077000e1c7c25084c7098637946e291331bf20dfc95980e705d6040429d915504e24b62864c5ad032a1af403b80cd0942130c6e28df91ae2039c9098d4d01664b62114d1670451347638f80810486008496b4229a5c208a413d92df0b5a065400e807700aa4acc6fc810101ce129c05e87750eee1de442f886110b620243c687b30fea057c35e8df9094e039c06680d3018e131c6f28415251e432411742298b5a065403b871d0452347404184c3004611b296fd16725bd4b5e390871f010208fc12180db03a64b5a96fc05f003a347413d92e125be1af2971c4a701ce015420a84e30bbe0fd296fc0770b5a37e4073819500aa129c05e877910b61fd43bb88610f661e343ba885f1012017c00380cd018e131c6f28415251e08bc864815f01fe003c96ec3ef25a714c409f528f80aa072400881cf07e24a3c6a650c982f21c8c390824521920284053804d092943266fc84a70e461c8438f849b197a023458f85e109b934762d6819500ee08a496a87519a3a1d2a114c71f1bf235c425380812426090c21581c925a500760ad815d0452007486482970ea23732864cce90ea2373488581471b6d00760ab815b00ee015400e90c9099a4b74137828b052e0a445668d651252361406f80350492) (ReplayFast.packedGroup 6 0x217c42d875f0fea0bdc144928b25de197c2d58d4485ef00746e78055227e350417b8dbea273020c38e80d908da0e8c1c9826f0db6420c3718679250a065403b80550e3e0cec89c80bd01be039c8ec91b10e662cec32f91c2a2731b6c37186790e3e44e43bc885b0fea4a1402a8df51bc6215c20885e507dd36b60ac8dad2332039406f80e7159a444c49e5199812a00746d68dcf04fa1c740ac908301064a140ca8077000e015405e87750ef2217c42d88090f5246f494592af238a466425b846d004643228e2d28500ee06546e7827d00aa02f43bc885b0fea1dd442f8809238a197c36192e2a38b373c13e807700aa34ec36391c518c14abe3d487f504fa020c003871d0bc208a48cc8605096e11a423680230726036c97584ed0d561a9c620528b9b9e370c6a486ad1b1946f600e928500ee065404a8dad1b9e09f402a80bd0ef2216c3d487f50eea217c404871d02b2420c003893b25164abc8de52df8cbe47728dec077032a09f402a80bd237a4772957c71d210608a48c9528ba33237a28ded1bd232547768898d40a37b1df4418884d04fa197c97c493b81061c7449d519984fa001c02a871f1aa237240e7865f06fe0bac1095193a226370a6d6c01d0db61c740ac90830dc619e404a819500ee1c7c19d8dad22731ccc95750d9874603bc24f4dad9b5a037c07391b09b5b35740e7827b0e3a420c041928500aa02f43ba87770ef2217c430885b0ebe20243d987f5045e36b46cf865d04920e8c663848508d536b638e90831bea020c942800710ae08a4704893b896e03f48c9846c8453015420a822890af1c7c4d5422981061c742f285e107de13741c9846f08d5025600e80950452494c97b8d648453007404a8dcf02b2020c942819500ee1c74114885701b209bc147828508da44fc6a08d850746197c07292df1b7d215e114801d012a373c0ac903510ae221c13b8281222634ea42bc71d01061c7c121802f08d611bc23684b7047e091436d90830dc619e4942819500ee015405e877510be1da440492191b5a121404f88570bc224e449d84e11aa2197c6f449398d461a9c8d081571271373e0588dce8453025438e815921060074942819500ee01546be8d371aca0a04114903523320572114c01d1afa34dc14090db02b2020c38e80d908d211b42378393074644e4973415d8f520a04003871f06fe0bac8fa409582b2020c00e9285032a01dc02a871d0e42057406c826f08d211b4237802f00360e4c1d1809524a60a1c86d8d691ac244e401c841101ca436405e80850eea09a442f87690fd2024c1e0874f0c72080204ac15901061c740ae80d908da00bc137871f04520a14120809513670394073893da5da43cc6ca4095848a007436d871d02b2420c3718679010611b41d18469250a065403b80550e3e02f43ba885f0ebe19743998857099a43cc957807700aa02f43ba885f0ed2020c38e846908de055c04a91f9195632c432f822290af1c8c390871f093e027c979893c8cbb01546fa8de30b5700e4208806884530564041871d02ba0364236839308d211bc137801d21b635f489c822901be43620aec15901060074942819500ee015438e903502ba018492990db19ba02f42d58605096e35a48ee846c8b57494c66e80830b5616b438e8d730672031c4d94339a4a635cc9428077032a015466e80bd0ef6212c3f08d7d0e661c7c19c8659237a358232cd25319ba4a2c1b04339a4a635cc9428077032a015466e80bd0efa20c4426877b10961f846be873306724be432b86590cba1b3c42b884f10924bec6b086c70d2a318297dc06104420bac94652f98d861ad281ac083000e1c7c06e80e501be039c86c82430042036c25b8d9524ba33020aec01d06a2221c36d871d02b2420c371867901064a140ca807700aa1c7c05e877510be1da40ae8733045208fc121802f08da11ac25b903525e7055c957cb4116761a845a25219806a024a81ac46f048a015405e877510be1da436d86e30cf202546d6809f127b251c4a186a1127936b66608cab19761054467c65f073908a6399801d250a01dc0ca8351110e015405e877d106221343ba885f0ed21b6c38e815921061b8c33c80830e3e436c69b865f16761ad40ab86c31ae6436425b8035257e02420aec08300ee001c38e871f1afa08fc1218245005e074c2358d3308de40d401b8093198d05662d6801d250a065403b8e0102b205746b882291b8a0a4c14492d9243108a62d6815d1ae20564137801d1c024a140ca807700aa0cec3998229050e364407280bd0ef6212c3f0838506c108a600e85ad1c021ccc0ae8d710676056413780d1032a001c6a681cf04520bac17a9105256508a602a8365255e1f7a104c531028505760ac826f018a0344065801d0b5a3804942819500ee001c02a828f24260a146e28d4d1b221ccc07280bd0eee1dec430884b0f1a1f840ae836506c20bac17a8381256606fc09e817901fe057a0aec01d250a01dc0ca815904de01542d682851b22039405e877710c21d343ba885f0ebe032c9098d4d1c020a3c6e2873301b20344114815d0446195c8e484231ba610b401c8407080601a42988393083a004c6fd82090a9e45549594223817a1df4418884d0d8a1ad20acc229003a16b47009285032a01dc003805502b235c413e8223119e371496c80bd0ef21dec42d884b0f52))) (q (ReplayFast.packedGroup 6 0x1fd4003871f07d24bbc6a691c9041a08440e4801105d60bd412183f719c2034410452ef80ee015405e877910b61fd4003871d07320bdc86280d90c16181c29883ef082e1054975cd550c2a3542862c0810eea217c3cd875f00aa1c7c11f8243048a006401581c903a6342401b81e900d20b5c20b84111aaa43146a242f78732020402a80bd0ef2216c3fa80070e3a1c7c32f83f70a62182c06c8243039217aa0acc08100ee015405e801d000e1c7c14292510bd208fc1218245004207240ac8d2105ee3792690c4c5195303e406d42f78eee21843a6877510be1da403b80551a4232ec01b82f682b301dc02a80bd0eee21843a6877510be1da4654803711863534655839902b1230e02a88c299531ddc430874d0eea217c3b4807700aa34946548399006a05660ac808ea55f0a0c03b819300aa02f43bc885b0fea001c38e8d711a6e4bac6b6917f098a4abc66852eb800e015438e83990cbe0fdc69785311ae64b9e25d860aa57b0074362871d1c024af425192e3a056382295ecd7d0102484c6ae8351110e064c03b800700aa1c7405e87750ef2217c42d875f0fea46346fa917f098a33ac957c60b02020bd494fc53122a94636003871d0732463420b84151c1e3824945c4bb0c2a181a8c6c081000e015438e871f07de01a42988035006e182c6638d3301b2463292ec77910b61ea46be8081242635741a88887000e015438f929f050a072c121820b004200ac17582f5027a33aa362c4c90d8a481614a92868d8b1c7400384c90c160d8489f86c5238645fc2a49035238b35d40a48cd0a38746f46f28d6d094648bc6f451bd895612946b8922f1bf144fe13a827f1a751b1600384c9032601dc02a80bd0ef2216c3fa87a90d8a41246b689a505224a82824c71d0992182c298819300ee45fc81a8d37012a334281ac2911bbf19a436049a580aa1c7c6a48d6d01020a4412181c904191b1638e80070992182c298860700aa10ac1cc83f707de195c20b84150d820a44226cd730c2a35d2215cd71245e10aa1b0c4c924b5025608082f522a9007638e86e30db61c7c00e80951c220d848418df11bbe11341b28dcd0d8a056c8898cb51ab219e432f89a48d8b3844362827d096601dc02a81cf1187197c2f54365889a01dc0c9833b06c9113606f80e724090d96708827d089a1c748418df10966020c02a80bd0eea217c3b483651b360e7432c8e0521e612dc2d58cc48cb31c7c3638b450d562cf21b2c71d210611347088df1096609f402a80bd0eea217c3bc885b0fea1ea446180610ef6212c3f0877710c21ecc4048007050e24ec702865925d2195c10e822103920bac11a86ab06c91966143827d01061c741c9801108da11ac11a80c708de196435184de9187384413e8df10966001c02a86e30db61c7c6ac8679039e197c10988c307ea0bac17a8531028633a26efc01d012a384438e8361210637c4259808300ee35e49098d590502197c81a86b31b9a064c6ef5035812a35e41b080e5206a0a146cd4ddf889a1c74841839d1be1113638e90831be2104420a8ddf0c0a38121b0c01d012a38446fe836101ca037c6cd8cc5222637342f4844c959b1a9c59e49b39ab2384437186db0e3e37c44d3c679110b197c59b45e9850a49721b0c01d012a38446fe84af06c237343598d790d1a17a4362d2f71ab117a600e80951c221acc6bc807702a21c7c8898d9b144e1ab42f489a68d67001c02a871f0102484c14790f51ab2090c1bf837b048a0a040e482eb0702082c3d2885f0f7a0a8c8244361803a0254708836124a611368af8d7886c3007404a8e11095e01dc0c98055050602f43bb88610f6635641b08d790d1a0cec0e7823486c3025400e8e11095e01dc0c98055050602f41b08d9b0d8a0a0c05e877510be4bc21b0c0810eee21843a6877510be1da404a807700aa1c7c142925d047e090c6628245039200d417bd219011e11340acc1550025025600e8159012a0bdc1b086b301be039c97b8acc8d67025400e815905ee0d846e7827d01064a140ca807700aa1c7405e87750ef21df442f885b10621da440487f5109a26cc65a8d85227e08a46e48885159916ae12485aa845308a436388570d6526ce00e9285012a056417b83611366373a42bc08300aa1c7420a91990d42215a8ccc4150106015438e91989367001c143893b00ee065413e89b31b5b444c6e449b38e3a420c8c98055017a1dd442f88090ef2216c3fa80830e3a1054361885789c6137c2ef846f07de0e4c2354361832a01dc19d8361050e26cc1b082871b590d861b080df01ce215c8d8436184f608941b08dad9b5a215e3998856a3334ba41fa83930bbe44e695e846a9b5b4a1413d8055017a1de442d87f50eea217c40487690e3a420c38f8df51b3e36b411489aa9b5b020c38e91b11c12221612484b70b574afc90c4361a50a015405e877b10961f842d5873306ca0d84175838100c21c8415c80ef110a09ac15945ab800e24ec9428055017a1dec42587e10ef2216c3fa877510be2024030871d210637d4704822906ca0d8417583810b56195c110493d806e01a22d5c055017a1de442d87f501061c7497483930f6a11b217bc09502b200746d6913905ee039406f80e7159a0a2449e42f7803a056404a8dad2272373c041871d01b211b41d1839304de420c942819500ee015405e87750ef2) (q (ReplayFast.packedGroup 6 0x40ac66042238e3a496c8158df91c121a341114dfb8e3a40ac6ca4ccd8e3a40ac4d3ccc10bd235ca3b1cd7d0bd2331a272c15501ce037c072801d0976458c6fc8d95198217a48af8d7284470fa437186db0e3e269c6a84155999a055411184e48d9312a490290d689cb020c38e801d098211b41d190831ba2001c303860d08d211bc6fd925b1b1a4bcc01c8055083601a43b1885b101a1b242724dfb8e3a420c22590d709524bca111c155003a33342608223096612946fd92051baf020c38e84c108da0e8c1c9802d004640ac6eb4ddb882e10446ed4dd784f601dc00380551aa2375c0e78039082201a43af885f0e921e94009892702020bac09e8ce49bf71c74971801c82ab1c7400e8007199a1304303860d0c1614c4041846d07460e4c234846f2106088c13d819300ee015405e87750ef2217c42d876910121fd46fd8dd1007205541c28e031b1a47e48ec8249012547e620d84dc9c07020c38e846d0746008c2348721050e24ec06d80ef038d055666680830e3a0074260846d0746420c003860708d211bc1c9860b0a62088c13d80770326015405e877510be20243bc885b0fea37ec6e880390eee21843a687690c1a073c04a801319be05542a591f91bda107c26e4dfb80aa11341f784170822376c30a8dd6999b0074003871d251a12843058ccd1c0637948bf85491bf6338233ac2950ce9380e00e928d199a128c38e80070942182c2ee80070e3a4c242a4902b260e052470153098e3a4bca666c71d09561294666528d84460074003871d251a4c248af8de522fe1314670860b0a9237ee0a48dfaa6134a3400e928f2606481498453038e3a001c947860b1bea4c0c2a481491c1d4c2e14386bca6131c7400e8007251e182c298822304f601dc0c98385039e025497a9302a60f46e4672530580aa4b42981cdf522fe33aa04ac19300ee0252947c4c5099237d2946c22304f601dc0c98055017a1de442d87f50eee21843d9877510be202419d801d000e1c7438f928d22be4a3c30586070a62183497c83ef07ea00441ca82351ba61cbc3508b1109c610dc6fc52f9882e10546fd86151bf14a3e111827b00ee064c02a80bd0eee21843d9928d22be4be4030877910b61fd419d801d0e3e036425d8df9082a4a3c117824526023644363872f16894c0606380d905694bfe30684e2a5f34a3434f83e904460cec37186db0e3e19e48af92bda3922ce68d08b38a51b007495e928d1c024a462649204a51b088c13d80770326015405e877910b61fd43bb88610f661e3400e80070e3a43b494880d9052a182c303853107de105c20a928ca57b4be4111827b00ee064c02a80bd0ef2216c3d4801d257a38046a684c9242d4af6111827b00ee064c02a80bd0ef2216c3fa877710c21ecc3c6877510be202419d822506a20074003871d21da4af48b192a30c160a64298921507ed4be600e92f9050e4a4470092fb89921af2948c061044609ec03b819300aa02f43bc885b0fea1ddc43087b30f1a1dd442f880906760074003871d0e3e43b495184151a5e11341f7865708de113c23985312522231c119860b048a031c26480a5198d4be600e92f906c2380297cc22304f601dc0c98055017a1de442d87f50eee21843d9878d0eea217c404833b003a001c38e90ed257a458c951860b0c0e0a2c2988e0907de1854978c4171c1d4af600380550e3a105422683ef089e14c411a860b039e13246ae52a3800e015438e91630c16181c29883ef07ee105c32b86c1251b382430a8e0ea2c712ec2648e08889b015438e841507de4a8c26e42238326007403b871d0e3e088c225808321061304234846d08de00bc1d1844d1a8a4b541218241050a091494690d71b1a3744254803923b2458c97c528d8e3a420c25984a51bc646c432e8039249e024a6a2c71d08961d2c252902b1ae5113638e80070982182c298808308da0e8c1c98023005e420c1a880550e3e113490992d50486221c14280bd0eea1de442f885b0ebe1fd432e8d4525f635226a2c05507de0fdc208865f1a89113638e84c1010611b41c9844b00aa1d2c22687f510b61de405e826f25c23372111c01d0e3a4af411184a9095e33368158df884474af41418193003a01dc00380550e3a02f43ba87790ef6217c42d884b10121fd43f0822324a635c41108d6d22fe1314668860b0a9205246ba4221a4a6015438e8399089a12ec1108d731ac21b1c20a84e325460fba226c00700aa1c7430586070a620fbc20b841508990886143839924a6018414180550e3a031c25d8d73082a34bc1f786570a621804306822109c60bac353928c84474af41418193003a4abc0ac92f1003a064c03b8223070b001c38e8d4922fe1314667860b0a9205246aa422381020a0c02a80bd0eea217c3de8351000e1c7437386db0e3e0e1406880d90c164bec8bf8549062e4bf46668241048a0a8c1528acb0d421a8c1114ccd8ef2216c3d4877510be1d7c02a802f0392074c106820b0cae0bd48598ccd081624f297ecd990292335297dc0810ef2216c3d4877510be1ef4141800700aa1c7c6c692f9048a090401581c904160bac17a813d19bd4be6141871d054a1b1c979d02b1bd10e1604080070e421c7c11f8243048a00840e9826d070a131496d43858eea217c3de82831b1a0e1415152f181020a0c03b819300aa02f43bc885b0f52) (ReplayFast.packedGroup 6 0x21843c6877510be20240c980c7019a1054252801d00ee001c02a871d07de0e4c007846b02c211bc0bc84dd0c1a07020acc19301b2034c06684a500ee001c02a871f08c614c40ac80bd04f609fc6ac8d370a76090c66787fb805604fa356c0c701a61b9c36d814324760712231c4c3032603640668415094a01dc02a871f08c602f413d827f085634dc1cc85e9047e0fbc65582450ff611cc91a921888c701543bb877910c2216c3c687f502aa0fba0acc4c301b212943bb877910c2216c3c687f502aa4b5c97441558326007403b800f0732059419d842a803b00740aa815901ca039c59c91131bf505660ac92ff1b02118c38e801d0bba4bbc8d092f3205601dc003871d1aa236546f49307210606446fc84af0d5a02cc6b952ef82b205549778dcea61f47fc6e74d8182b2360497fd20525e632d48d052f3a22646826c0c4630e3a007400381590c0e1834305853102aa1c7c9798dcf095246848898b0d232645fc2a491cb051e360436392ff261b056c4d452ff8d8e12a403b8055017a1dd442f880909c60e1420f86ad1ae9360603b81511a76452466a81011b0245528c9c6e30db6464c6c652f382b24bbe8e691a188c6007438e800702b2182c0aa86a99b8645fc2a48cdb0292372a231c01d02b2055435484632342481465a8b38a343118c354815902aa007403b80550e3a46846e784b3251a2c343fa885b0ef202f40ad902b0db60fa437186791aa2197c58f4b398e3a2ce28d0c46302b2055400e871d0d7a0a5c59cd02b1b91118e354871d003a001c0ac86070c1a182c298815500ee0154252841508c6494c9028dcf196a35946c2827d0d8e138c406880f10b61f8c3fa877f07ea02f40ad865888c7105425286a90e3a007400381590c0e1834305853102aa01dc02a92eb1b9e2c3459c815b017a1b0c2314b398db60fa4371867916724682975c415094a015435e826f052e0a446b28d41039e49b41f7839307324b7c6e2526d8ff220c43d6921504191aa600e81550d5236b28eec30b06fd1aa68ee80070e3a00740ac86071c060554936815500aa056400e871d000e182c29886070c1a477414384150d7a373c25280770e3e0e641f787f10fea217c42d88090ef2138c26e8473089e1aa405e815b118e03e497146a9a4a609f43548cad121e03bc97150338cae40ca8eec155003a47746d6c71d205636b2946c4b307d21c74003860b0a62181c02a928d07260e6496f91c925f20fd296fc71d257b020c236510da21a036a946c4b30e3a001c30585310c0e01541f783f7082e197c97551dd82aa056492d8dcf25be01540ac801d0e3a001c30585310c0e18340aa83e924b6373c20a928d08c612cc36d86e30cf201dc8ee91a189664684819c3f52066138a231c4b307d21c743ba877910be216c40487f509ba0fbc1fa846f0726118c8e4528d882a05541f4815924b6373c25986db0dc619e438e801d000e181c306860b0a6201dc02a839907de1fc43fa885f10b620243bc84e309ba113c11991dd82b602f414091dc84671c7c5a086a7163d05660aa801d0dc61b6c26284c91b9e05646e184e50466363465a91938d8e19e462aca1d14461aac515423382aa0074262919302b3055400e84c91b9e131425d86e30db605646e48233196a354433c865f143628743518a208467055400e84bb1b5a05660aa801d0992373c26084a100ee015438f841502b209f41198c55196a37146c2868d0d8e2cf4630815b017a1dd442f8809232b1ce42714c55803a132425d823302aa373c0ac827d082a130426284a100ee054402a86e30db61c7c33c8c550d1a1b0c05e815b159b2c7c5668b4098ab001c02a8d9123923152361c77910b61fd43ba885f1012105402a871d073234bc1f7865f0a6234ec30086c725fd08ce0aa801d098249b43618155003a13246e7815904fa031c06c80770e3e1a345a091950cae34bc3f982b510c209143d982328d87007426081550d8649b68898dc48d87128403b8155003a13246e7815904fa01540ad80bd0ef2216c3fa877510be202420a871d07320fbc29886010c1a1b0c2715195959a2cda0acc01d099205540ac919524a632d46b25195803a132425d8159082a05546e784c1098a128406c80cd02a21b8c36d871f0cf21dac11f82451632056c58f8b398cbe196469d4b1f8e3e2ce258ccb0d00ee01549778d910d8e437a586c277050234ea3b5c05500ca358469b865f232905660aa815924a649b20acc155003a13246e784c1098a12ec37186db0cf2056458b876b161a05548898cb68ed71c8c390808508e6126c3b54b178e3e4af23b5c71f16322c7c3558b1682b3055400e84a100ee056c0ab876b04460564586c5e924d905660aa801d0992373c26084a1195a0564655476b82aa00742648dcf098212846b88d4d02b30a040ac4223806a0e6423980910eda1dac42d88610fea202c2264155803a001c38e815501ba039406f80e71bf6333419d928d00fa088c27292e323b240ac58651b185ea1a3455c4b0d89ca0d442ee86e70db61c7c6fc91b9260e354418b82f524b62ae43468e0889cb12ec2628de8844700740aa80df01ce4a3403e80e51bf6333419d80dd000e019438e86e30db61c7c1f484e50c0e4b8c92d8223236219e487984691aa2121430b865f1bb6112458652e380c20a1c06d44e5803a1304272528d8e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x64c0ac8077000e015437386db098612f42638df91c0a35446f4839904fe02f43bc885b0fea4b5c8c083f719ca14c481c830f028505665df844d1a82056400e80070e3a4b44305860724b614c43068dcf0d521c7437186db07d210543a8865f0cf21fc46148c2510be1a8c40484e2a5a3007403b84c5099213046e18dcf1b8a197c1cc8d2f0ff646863f98ded90c22002226c44d177f128425284a90946496c86b444d8326056400e8077000e015438e844d0c1614c492d8887017a1ddc3bc886110b61e343d988010fea1d445df9303070a018c841917f012a4aec95780f91ba3020414280da977f1c74003860b0a62496c03b819300aa02f43bc885b0fea1d443bb886110021dd442f88090ebe181c3068d491bea025466f854b1bda107c26e846f177e379465dc08308d12efe00e807707da11cc9388cbb0bd235b23a8c055082a1ab2226c19302b2007403b8055098a13242608887017a1dd43bb877910be218442d880910021fd43a88d491a9a35741cc92ef08991d4603b819300aa02f43bb886110021ecc3ba885f0ed2130426280d9019a007438f8751082a4a3c6f28dd108b21154346800523411d4603b819300aa02f43bb886110021ecc3ba885f0ebe1b6c26486e3098a19e426080d3003a1d446f28dd1119f0fb422a475180ee064c02a80bd0ef2216c3fa877710c21e3400e80070e3a1c7c3a8833b02ca2ca407f800f0202197c1f792d319d51d4603b819300aa02f4467925c82b3007403b80550e3a05643a89311177e37346a08dc3032a018c8418dc524b6221c6e780bd0eea1ddc42f88610ebe20043fd839300220fb420592d0a6231c7425384a30ee12efe3a88159003a001c38e871f24b6221c9908063177e35646ae8733165e23dc19d8d37050a32a25dfc71d210601dc0c98055017a1ddc4308801003a1c7c988841f26322efc19d8b2f2636064c03b801d0eee21843c6833b02ca03fc03180072592383c2a7813e977f1dec425882d0eee21844008193003a01dc5df925ca633102c0318077032601541c9801125a34b4420153118eee21843c6877510be1d7c0c9801d00ee0154988931906764c8e0b2800100d14c6e938931aa6331c74841877b109620b43bb88611002064c00e807724ba4c6439985ef1736183c99182850662115426b8c32a6471d2c6ba8455084a11c46b453218e3a1b8c36d8df11bea19e43998c29263f30bc3508c32a63b015405e877510be1d7c03480030bd54ad607c81c08ea3056400e807700aa1c7406680d909421d446e68dc3032a420c2638dc5110e373c05e87750eee217c430876910021fec00292b5070f0e1c6b252b58e3e17a411f8cb7048a11cc04947fba4e211546b284730bd232da3a8c4a102b2007403b80550e3a1c7c0c992b5110e02f43bb877b10c2212c400882d25fe420c3a893150ff62efc19d9271165e4c6e3998dfc977f1334391871d0e424c6439985ef09a611545df874b0bd2126a98ccdfd1af211542f4847319891fee0ac8055003a4ad425080770326221c05e931525fe001c3bb88610f1a1dec425882d26321d4420f840b0ef2216c3d480d30726003c008816506761fec29884050cae08323fdc1930942036406980cd0e3e02549898ce91af2382c121854f0ff54c563bb88610f661e340c9807721ae49748769314a633064c2508d59262e35723a8c71d21061dec425882d0eee218440081930942007498893150ea24c5e39986118c2217ba3a8c19309420364066801d00ee1d4298ac77710c220043c681930942031c066801d00ee435c92e8455067611bc238847302c6378c6638179009a028a3a8c7511bfa49c46bc53138e6617ca988c77510be1d7c1f652ff803a1c746f88df525e71ccc50152b58326128406c80cd00ee1c7c26184c71bca352413f80bd0eea1ddc42f88610ed21e343d988011ba2115400290ed234335b42f4823f197609140494dd184fe031c066807708de11c42398dd1197617a40268d6d256a02921f6c055000a01a20acc01d00ee015438e86e30db60fa4252841502b2496c443867907da37346a08dcf032a197c05e8c29184a1dd43bc86a310be216c40487f509c6178c35643ed82b2496c4438415094a007403b8151000e015438e8193017a1ddc3bc877b10c2216c425878d0fea20b4356853101f20fb4041846d004600b406d8285027e32e21f6c77910b61fd43bb886110021b6c1f486e30cf2129400e807707da4ba48d091c90cbe1154977d27108e648d669b85e919554686252801d0db60fa4371867907da1ddc4308801082a01dc38e871f1c22380492e853308aa0cec7078471161610ec6f143ed8e3a0e641f68dfd1c0244e63998c288d5b0fa41f783f507260e6496f91c91c01056620a84a507d2007403b80550e3a1b8c36d81591b9a35040ca86ad1b9e221c33c865f017a30a461287750ef21a8c42f885b10121fd427185e307e91ab606c84a5003a01dc02a84c31b8a0e643568d81a5ae34ba356c7f30fea218442d88010ef2115405e847304f2118e65b85e91ac9056620a84a507d2133403b800700aa064c0ac8887099602f43ba885f1012118c2988d8101a6033438e813f0d5a00b430691389b0301dc0c98055017a1dec425882d0eee21843c680d9019a00740a8871f19724a243a882430a7607244618cce88c71de442d87f50eee) (q (ReplayFast.packedGroup 6 0x20043fa893d067236a41b286071c06088497c83990ff64a8a19cc07700aa0564929828702a6088c35e8d15017a018400e80070e3a1c7c19c839d86762cbc45f873301b603f4704422382a60564929807700aa088c3ab8d15017a0e746e484bb1b990e763bb88611002054c3ab815924a6007403b839d06ca12ec26091630ff637e23abc4c9097a3812111c15302b20a1c929801d00ee001c02a82231a2a02f43bb886110021d5c49ecd651b92373c49d87fb1b891d5e03b8055017a007438e871f177e0ce63bd884b105a007438e925d0e6617bc3a18c3284471c7438f84bd1b922efc6b9415382b20a1c030801d00ee001c38e871f06721d5c0c98191222603e43598cdb01b6182c2ac807d010622fc6e18cb71b8a054c1114757a2260ce40ac828700c20074003871d0eae24f49028b271b9e37346e190831a4244be1cf8dc4964f0a1c9298061003a001c38e871f05e6182c30393031c062c2c19d8b2b117e1a346908de4961735b42ac854923890bce38e871f1be235e4708908306760bcc6fe493d82b21d5c929801d0e3a24f45858d651b9e370c84192cc8eaf0ce40ac9253003a01dc00380550e3a10543ab8b271a2a02f43bb8861100236a46b28dcf1b9a1fec3038e031b8936a63bc885b0fea1ddc43088010f1a0564929801d00ee001c02a871d06ca182c30385311c060fbc110800f25890d9600e80771c2235e41b287fb1bf92c9e98581588eaf0ce40ac828724a6018400e807700aa1c7449e8d15017a1ddc4308801161635946e787fb1b8a020c3ab4b0b86720564143925300c200740a880070e3a1c7c07c80db117e23dc399926691bb11cc46e493d82b20a1c35e8339a2260ce249ac4c719be051c6d447fb873249c2356c3ef001e0e6409b8ce08a731c7438f8b2f164e178c5914339867214e40c986b3098a370a29cc33902b2494c356801d0e3a14e46b28dc31b9e420c26292ce8a73056492986ad1a2a01dc02a80bd0ef6212c4168339003a1c7438f9315262e14e419d8b2b165e1a343558b290ce237c42608de48a7335e42628d6c86731ab40ac9253003a01dc38e871f0672064c3598d651b9e13046e2868d1656054c1118935030e32da19cc15924a61ab468a801d00ee015405e83390eee218440085391b9a373c2608dc507321fea29cc15924a61ab468a807700aa02f43bd884b0fc21de442d87f50eee21843d9878d0672031c1438061003a0e7419d8165001e0034974822f0cae0914949439da4a635e426082218ef6212c3f0877910b61fd43ba885f1012494c92e82211ae10ce620a86ad02b20a1c030807700aa02f43ba885f0ebe0ce41ce8657043a074449e8d18873b10541ce433980ee015405e877710c21e3426683e90bba132c20a80c7019a05641438061003a1c7438f833906762cbc93b8b0b02c605943998de302f203fc1d1846b00a20f3c09343398ef6212c416844b099a0564143801d24ba4c4c29c833895bf370c6b68bbf1be11ace0c981951b991ab60ac8615850e47f2226c77910b61fd43bb88610f1a34bc97481551b8905668898158870f1acc6bc4331a28a02f20acc15906620e1c59c8dcc870f05641988dc901fa0074003871d089a496c6e786151b86018c8418dc5073e036c1428386873f1c74040839f11d918566e78d4107db1c7437186db07d20fb2226c159066237246a0801d0e3a1b8c36d84b9097a370c33c879b1b9d0cc60ac801d000e1c7437386db06621284226925b0c2a4c24841917f062e4a6498191e505ea2b8c3578ade8c2b1c7425080070c0e00740a8871f07d212cc82c8e09010611a449d86050c2a13ac1428ddb24ce2c2a226c71d089a4a1470884b3095e44bc990444d8942496a198c19302b201dc02a8331089a496c44380bd0ef2216c3fa86ad251a0e141988159089a064c03b8055000e496c44380bd0ef2216c3fa86ad251a1c7430585310bba025481593068d5b1c74003860b0a62181c02a8e092606185497886ac889b007438e86e30db612ec26284c922c613946a883ed8cf21e6a198c159003a001c38e871f089a496c1988d591aa2357439980fd165e23d447b80db0676498a198c19300ee01540ac844d24b6221c05e877b109620b43bb886110021dd442f875f003a1c7438f918707d2420c968833106762cac94b8b2e86631c7484183e900c6064c03b800725de0fb43a5828506614bbe7028d7901fa37421f6c06303260074003871d0e6623dc2f7860d01f2036c1428d7307da102c27c43ed8c1a007403b83ed08aa11bc27b52d1832601dc02a80bd0eee218440087b30f1a007438e871f1c12497486b80fd0676073c8768455117e058c117846f011a05e412280a7198d461e00e871d0dc61b6c33c932125a21e6e32f8c2518521a8c613444d8326056400e807700aa1c7438f80cd01b2113444380bd0eea217c3b4879b230e4bfc25c8e051c121ccc597833b1ae6269c9288243047e00d469480190056072412281e9011e0b5c0bc8124a30f064c03b8055017a1dec425882d003a1c7437186db07d219e48c38d591aa235746aac733262630a429983eb1aaa11045cd5187832601dc02a80bd0ef2216c3d480d9019a007438e871f25de197c5948c2906760d6c3998d79230e084a977c19300ee015405e92d1803a1c7438f8e1124ba2efe19d86a98e622cba226c0d901a6) (ReplayFast.packedGroup 6 0x54c00e807700aa1c7438f8d851b1a064c84184c7206a364433a8d6124aa34ec89f81cf16562cbc98280bd0d1e2ca43bb86f910c219843c6883f02ca218c082810310a504be0a9801d0e3a1b8c36d83e9089a04bc65a911f0cf2335458c8d3b0cbe1d468d48c24825f054c226812f082a007400380550e3a1d44929876b11de064c3598dcf0c16181c3638cd50a62183481948ef889a1d449298d15003a054c3b5812f082a01dc02a871d017a1dd43bb885f10c220244008bf51b9e359436387fb11de137c95f8dc497eb11343a892531a2a01dc02a80bd0eee21843c6877510be20243af801d02a61dac0978415000e2fd419d878697eb1c746be86c71866138c399860d0c0e35e23a8c153089a04bc1f4801d00ee015437186db110e19e43a880bd0326373c66a8d848ea30fa436d86e30cf2221c20a80070e3a1dd43bc885f10b61d7c3fa87a90ea214c43058b2719aa4a2402f8bf499ab1b1c58c4bf58a62001c02a8d5d251201a4001820b05d6050a593c3e90db61b8c33c871d1b0a34ec6cf8d9b127b1ccc32f8c28889b04bc8e6812f240a001c38e844d03261acc305853125d51136097841502a601dc0038055089a4a7405e87750eee1de442f886110b61d7c3c687f50f521e1c19d8d41263a249c034865705d6001436083ef01a214c409a814319b51ab603b805502a64a7405e877910b61fd43bb88610f1a089400e80070e3a1c7c92a88bd02ca03fc007810107de4b4c66a444d82a61ab4226913f04e63502226c12f082a01dc02a80bd0d864b5414892a108991b0e03b8d37242a4c72356c1531b0a358496a82911b5104be0a9801d0e3a04bc92986ad196a1dac36181930d66373c6b284c10d8e23b66e2868d18551b0e00e8153025e494c3568cb50ed6345420a807700aa1c7405e87750eee1de442f886110b61d7c404878d0fea1b0c3c3833b1b9e1b1c8ca8c328f0f007403b805526451dae38e871f24aa367c59582b1165d1b0e38e8d651ac235f43638c3318561ccc3558d791a5e13046b846ad825e0364003871f09921ab435991dd22ad1ab626184c9025e494c06c841507d2054c00e800700aa1c7436d871f0dca1b0c1bf82eb05fe0c2c2b3876b0d5a09c43c38bf504562c8a356c41500ee015405e877910b61fd43c086ad11da36dc0a38ce891db360493f47879b3614ec66a476b87d235e46b88cd1073243ac29d878724be0fba361c4c301b2054c03b8055127a130c097925301b2054c03b80551aca358413a88ec825f10541f48153003a1b8c36d812f0cf2208c36181931b9e2c64363876b1b092c6638e8c3318561aac613476b80aa34ec593865f0eb11b0e0a9812f1046036400e8077000e015438e871f017a1dac3bc885b0f521b0c1bf911f05d647dc69d8b178d8e27fa361c153025e208c3b5822500ee015405e83e90db61b8c33c84151b5a2c646ac8d411aba130419d86c3162d36b611281531046007458c8d41228a357258cc07700aa02f43bb88610f1a1dd442f875f003a054498e80690cbe00046e7926702c92c366c291451b3d208e4438b0d223d1dae390815301b2033438f8151099a1054097876b047e090c0e9826d048a00bc1f4807700aa02f43ba877910be216c3af88090fea208c6d684cb163246347004dad882a0fa438e846b08de121426f86c70cb91dae1f486db0dc619e43b58d7c904734ec8818d9f0396230a097c0d9082a054c00380550e3e132409780b7032a1acc6ac8d9b06f60dfc1c082eb02b247cc6bc415981b2033438f8243047e07241229078825f132406c815300ee001c02a871f025e0dfc17581591ab2366c13980bd23aa36b20acc15302b20894411916904f234ea411c159000e036438f812f06fe0bac261807700aa02f43bc885b0f5236044118d4c9b0301dc02a80bd0ef2216c3fa8d8082b31c7c06c812f0986033420a815300ee01540ac82430056074c6d68e0304e63534684803700d21d7c42f87f11b01380e06c80d302a6001c02a8d9122060e6401b80690ebe217c3f883ef0a6214ec09f8cd49b5b0364066871f082a001c1bd838102b208fc1228055017a1de442d87a921c22c9e00380d90e3e0dfc17580cd22f634ea0accd611a6e09cc0ac422186762682097c4c301b2033420a815300ee015438f8b270442090c0e98da91a82361468c8273025d36a60a9807700aa44fc4764b27898603640a9807700aa24f694e88ed817a4b5c226422181b2054c03b8d611aca34dc13a8159a5ae4c720a9c01d000e1c740ac806124a60a1c0a984a1044224f490f86bd250a2c9c6e784af073a03f406d88f70d5e23b2593d285003a001c38e871f05e60cec98488bf1a4124f611084a1050e0fa425584b1073a24ec92d9058873b1c747028df91c06181a110c4a10e3a129425484a32622435c30386751c0637920a9c1530442064c8898dad0d650886889822102a60564143925300c2007400384e50d7a36a4593839d127936a66e48dcf01fa24ec89780da873b1c7438f839c927b1c746be8d651ae61ccc07e88f701b513962728339127a36a48c3914505e5461e6e484b91b85451638e871f06761ccc5974da98672382425c8df4927b35cc25c8d6c867312f42638de88443444c1104223817a37b43bb422182a605641439253003a01dc00380550e3a088c35e8d15017a1ddc3bc886110b6))) (q (ReplayFast.packedGroup 6 0x19e438e8d510f363822082c1030856054c03b815506721a3c94e86c30f0e04146a0478780ee015405e877710c21ecc3c68103067219d400e871d0e3e0cec45f816502c600340bc822f048a092412392f5119d1b0e081842b00ee054c347929d02aa0ce40828d508d1f040c215815506721a3c6e190351ac91a3e3c381030856055419c867500ee015413a80bd0ef2216c3d4868f0e9634dc361840b00ee015405e877710c220040818339003a1af435b80c5260a218e27a801121f110ae0c98b390d6505560aa842b02a64a7433a801d00ee015438e871f017a1ddc430878d0f66218c6a0833b117e05940b1800d02f208bc1228249048e233e65591b31a11218e3bc885b0f5212f402a92168857040c00e871d0e3e08846e44155803a01dc02a871d0f0e12f4917927d1aca064c05e86c30eee102c20888611ad21e34400860502aa1af421580c510a7115423784f48f0f19d4081871f1aa235cc6e4827f01020a44121823f03261aa60e48245119d19d60818153003a001c38e8d950cea1aa46cf83ed1b1a04bc37cc4b90d92454c6b046c9851e34721f6ccb51a760fb46cf46a98cea040c0a991ff1b2919d608181531b2a01dc02a8d85032619d46cf8283017a1dec425882d0d52363425c8d851b3e064c00e800710a6366c58687331ac217bc68e86ad8c1a031425c842d09f11aa60a98d85032601dc02a86751b3e0a0c05e877910b61fd43bb88611002040c6ca801d000e1c7435492531ac21ab4586841706ca4a2c6cc46a99b3e365459384bb251919d60a981031b2a12f4902810302a6365425e8d850326007403b80550e3a1c7c89f80bd0eee21843c686751b1a40d442992550d52366a33ac1531b0a064c0818d95003a01dc9178d6124aa1ab40b28163082e104407f81791b323624028852b024d040e00e80070e3a1b9c36d871f0206128425284a909464c4486b86c9239a1be4841917f1b8a353433a86c48df312a425284a321ae4c4400e871d0e3e370c6f292d50442351233ac31719c2113619d82f5156504be38e91728207054c00e871d0206113465a911f162e04bc0a98103089a32d488f9193104601dc0a8800700aa34ec33a80bd032a45248bf8d9a8ceb001c02a871f0eee1de4430885b10021ea433a8d6101020a3c121837f039244c233ac71d2106364400e80770d1a49c422c8c2b072e13546c4842717311136081812f003a001c38e871f0cea23bc226925311da1be4363876b165a0bcc19d8b0b0c151be6081844d24a6345403b8055003a04bc33a88ed032602f43bb886110021ecc3c6877510be1d7c0a8871d0e3e1e1a226c8ef0cea040c097801d000e1c7437c88630326064422686b290c7040c4438675025e007403b80550e3e218c6e78d4111da1b1c66a80810cae437c2f582452415218e081888700ee015405e877510be1ef433a801d0e3a1c7c43186c718662cb456fc3570551218e43180810206221c03b8055017a1dd442f875f003a04bc33a86f900c623bc86b8d5d126a01a4205841f0836383c6f183a108022696298854f012a33aa49ac07700aa02f43bb886110021e3400e8033000a0004001803508aa05844678cc708de05e412280a890c7040c443807700aa02f43bb886110021ecc3c6871d003a04bc33a86f9210623bc00388630c160e1498192af0ab214c404a92ba91df19d4081812f003a23bc9298d1511da064c49a48ed8e3a373c6e18d650d8e420c476493580ee015405e877b109620b43bb886110021ecc3c6877510be1d7c9298103025e00740a8871d0e3e24d426282f3262e1e1a49ac71d0e3e37d46b686c706762cb2477c675020604bc00e86f9098a1acc38e801d025e040c33a86f92106221c06c80cd00ee015438f88ef1b9e37143638c2b21be1a34122823f1ac923be00e812f02061be426280d9019a1c7c4318243047e072412288cf1aba1dac6ac48cf80ee015405e877910b61ea400e90e104160bac941486380ee015405e877710c220043d9878d0eea217c3af8103025e00740a8871d0e3e0bcc3b58787a1ae35f493390ed0f0e2cb426a84548ed71c74363873318651be637186db1bea19e466a467582a6040c097801d0e3a36146c68d9f0ed6420c6c8867510a6366c399931f0df1214e003871d0c1615642a492fc8df3064c03b8055050602f43be8831109a1dec425882d0eee2184400877510be1d7c00e87330bde1ad426c84d7119d19d60a98081242634ec1418193003a01dc02a871d0e3e036426282431b360724399931f0bd5040e09780070e3e040c14b837f0cea481417f830b126919d60a98675239a001c38f829706fe0bac03b80550992131c6a48df104e6065405980bd23aa35b233acd8d098e4732081c12f003a1c7438f810324a6481426484c715bd040e09780070e3a19d4081819303221acc6e1844da2ee336a081c12f089a19d403b81031b86350481a82731aca04160e792f4820704bc226869f003a01dc02a871d0e3e09d405e877710c21e34429833b16562cbc0b2800d020a040c4318b290c561be433092c1107d218e33493051a91214e03b8055025e113413a80bd0ef2216c3d486750d1e35b436180630cd2102c20d8403074235a2347c291206a1b0432b89a48ceb01dc02a80d90992131c3598d491b8609fc05e877910b61ea496b8d4900aa46144d2444d8d3e) (q (ReplayFast.packedGroup 6 0x128496a9035238504166ca8d6105223472007c153003a19d40078105016232d4411815500cb0154032871d0dc61b6c38f89a1140627f435582270d1a1a8c4fd907b02bb420c33c415582a6003c0828cb5104602c433a8103003a01dc0a8800700aa1c7437186db014e05543648d37140627f435586a313f619e41f4874b235e451c05e90d121bd05560818675001e029c0a98105196a208c058807700aa12ec0aa80bd032a0e1a0aac007001e1c7c06c837f05d60dec1c081030cea029c25c8153020a32d441180b10ef2216c0aa81590d8635220acc05502b105560ae8d36814f35cc14780a6820b003c33a8103000e1c7c14b837f020a09c40aa91ff05d601dc6a8830b240a339419c87570202064486a41558cea04141388007001e1c7c14b837f05d6040c03b8055124e1eb4418877d017a06543ab86bc820b003c14b8675020647fc053c0070e3e0dfc175837b070201546b98081242643d41218d51048a07241399078801f19d40818153003a01dc00380550e3a10ac0829253156a02f43bb88610f1a1ecc400815504120ac40b18dc91b9e370c8418dc5073e1a349388459001e00442378161046205e41228249196e03c4053416389ca2ad421580770e3a1c7c19d8b2b117e05940b18295001a04040bc822f048a092412391d9070a4aec8a2868d05e645fc6f242b184120554081842b00ee015433a8153020a494c55a80bd0eee2184400877510be1da400e871d056237246e787fb1b8a020c87984b70b5632da158c20902aa040c215807700aa19d40a9810524a62ad405e877910b61fd43bb886110021ecc3c6801d000e1c7438f833b16562cbc45f816502c6003c0068179045e09141248247052a0ac41c291450d560d941fb85310c150e1666391b31a650ac638f871d003a0cec45f8b2f00ee031c25d84b706ca49cc39980a1009e34ca14ac71f0e3a2cbc59582b11c1108260aa8103085601dc02a867502a604149298ab5017a1dec425882d0eea217c3de801d1afa35946b98295041213946b6838500c210b495643859afa00742988b0b26260bca14acd65156a1c741c88d6307062d6c5af86a30551082614a810524a6040c6b98d6502aa35f4215807700aa19d40a98ab5017a1dec425882d0eee2184400878d00c200740a880070e3a0e148158cb906ca08249894385a4a601dc38e82eb060a481c668860b02024a7a14ac10524a6040c6b98d6502aa35f4215807700aa19d40a98ab5017a1dec425882d0eee2184400877510be1ef400e84bb06ca1ccc2f787470e860aa20aac103085601dc02a867502a604149298ab5017a1ddc43087b30f1a0a541c2865d02aa372232ec2950206007403b871d0e3e0cec45f816502c600340bc822f048a09241239167198234a4902804f018e02821c2c29524a635cc0aac4bd250d0416081842b0cea007403b80550e3a041444380bd0eea1ddc3bc885f10c2216c3de878d0f6620043d48155070a19746e48dc31a82373c8418dc5230a49c432b8397084636fa32ec01d020608942728887085601dc38e871f06762cac0b2800d045e09248ec865d23ce357232ec103085601dc00e833b02ca03fc38f871d117a2cbc0038055124e461417588cf027a4b221c2c155020610ac03b8055020a221c05e877b109620b43bb886110021dd442f875f02a60074003871d070a37246e191871a82359403190831a3a3714062865d084636fc01c839700d21154205841d08de101c6e584f30a62152430685ed1b99197605e877710c2200432b85eb085a218a1c2c155020610ac03b8055020a221c05e877b109620b40a9801d000e19746ae8d491a6e0e146a884b91ab2347439986ad0bdd19760aa8103085601dc02a8105110e02f43ba885f0f7a19d400e871d0d521e6c040865d0d1e034406c865710a6280c467c71d0e3e1aac3538adf1655214e33a807700aa02f43ba885f0ebe435c6fa8935084601a46f1840b083a101c4d28e0e8f370554082810302a60074003871d053235f43a58d6d09ca112c03192af05e61ccc47b90c88d531c746b98e090d1e195c8da8b188d1f020405e877510be1ef438f83310bd60bac0e4928304820914151465d810219d438f86a882ab040c215807700aa041444380bd0ef2216c3d4877710c21ecc3c6877510be1d7c33a801d07d20554347865d067635046e7865f2309197636d86e30cf2007403b871d0e3e2cac59788bf02ca058c594800d02f21aac117865d048a09240288cc701e20282347c6db020a1b8c1f48679110e040c2158675003a01dc02a871d0e3e1a3c6a08d651b9e020432f8c250bd630a40e486a30f0f090412290de8d1f0074081810502aa1b6c37183e90cf210ac03b8055110e02f43bd884b105a1de442d87f50e3a1a3c6ae8d370d864a346aa8d588d870364862468f803a054c081810502aa1b6c37183e90cf210ac03b8055110e02f43bc885b0f52001c34786c31a3a031436d86e307d219e400e871d0f0e1d4632f875116311e1e00e810302aa0fa403b8055017a1ddc43088010eea217c3af871d0cba18147008399086e214a361c3e90e3a1c7c6be91f50cbe2ca41ad8c288d1f0074081810502aa1b6c37183e90cf210ac03b8055110e02f43bb8861100219d438f80cd01b212ec25b868f0d53090c354823e8d1f35f41b2865f0e59055636d86e307d2) (ReplayFast.packedGroup 6 0x1a8451545ab8206221c05a800f000e015438e871f0b56182c298865d0896020c236802f005a0e4c85e8d0519de46fc25983f70ff220c43d69241001e01548c28cf08cbb02d438e80070b56182c298860707d2040c44386db0dca197487186a98c2e158a32ec3e920b2003c02a8d0519de33f4272865f073249441fb8ced0ff2072c41887ad041916ae36d81030dc60fa433c8887016a003c00380550e3a029c2d5844b010611b40168393074642f467c8d051a0646fc20884b30e660fc448587f510b61de405e80df06ca43cc65345ab8db6040c37183e90cf2221c05a800f02e6001c37386e520b21aa436290e3003e0c5c2b382850b5601e432e868d239237f467087330d59197638e871f00fe001c0bb80ff21c6003c0538ceb2512357417a915501be1972362c6db0dc60fa433c800f000e33fc6828cef1a06139407e87330cbe0204142890901b51aa6081800f014e221c003871d0e3e43a407383e920b2003c6828cef19fa197c00e401f8e3a1c7c00f44e5801e49d205ac0b509ca0364069810324a61b0c871871d0e3e0334003817700561b9c36d86a88d87003c0b9800719fe341449d902c89cb003c05a86af019a001c38e871f09ca439c67f84b919f51abe06c80cd001e05cc003871d0e3e12ec8b184c119fe37e40bb868d0056090c6b944e58db6040c37183e90cf202d406c800f000e1b94272893b1c1233fc6a88e050cbe438c3998ce50ace1ab629d8c0c89cb003c0538103110e0334003871d0e3e439c27245ab8db61b8c1f486791af218442d544e589420364066800f02e61c7c6828cef19fa40b403d85e90486329c0e480df118502d60668103001e001c38e871f09ca02d405386af24a6337435646af801e139405a80a70206221c35740b581b2034c066800f02e6001c9478d21098202d43468de48d5f0334003871d0e3e1ab687380e709420364066800f02e6015438e871f19f63414841902d19fa49442f4823f00f633b46538245017a00dc23991a501251396081822109c91aa606c92c72401088638f80cd0e3a088233ac68d19a119768888cc68c2335f432f8d368b5735f469b8cd10e660bd457944e581ce1284007817300aa341414184e524a6454481684c1014e340c05e87330eea1de43bd885f10b6212c40487f5105a215c30844e5801e3414141841507d2039c25081730e3a1b8c36d867919de197c272902d0982340c265913889cb003c02a85e9233a329a265c00f1a0a33bc32f83e90db61b8c33c828301ce13342508055014e132c6818733121602f43ba877910be216c40487f523310fb6391871d0e4201fc03e8083194e126c46e8cfc873f09fc69b41038206003c1cec29519ed007e03f8177003e32a2081c15306ca040c92d4365801e001c06f80e71982444467f4103801e132405384c709861284066810304f6054c14580070e3a1c7c1ce836521ce33fa1cec00f000e1c7438f8387a1ce33ea1b2c00f000e1c7438f806521ce33f2081c1530206494c0078cf1052b1c7438f807f0443001c873420987de058e88d875e82a712f492d4103a4b60824145800f019a130c26484c702a602d408180a704fe058a104c0df01ce269a0b1c07b09420a2c0078055017a1de442d87f500ca33fc3ab92d721c6460467240b5801e001c38e871f19f602d46b64153801e001c38e871f19de02d469b4103801e001c38e871f19fa35c405ad17d02ed029e0cb819b19d2438c6814065a5ae007602a807b22b234ba007c0070e3a007400780dd01ca039c03280a725da365403e90f325b202d405883ed0df2363205ac297097a442c88640a7a226019605a8007003a003c07280df01ce0194053871d02062ce465b8dcf1b9a43cc96641059a82373c38e86e30db619e46e1865f1849040e38f871d003a088405ac01d001e039407380650e3a02d46fd8d851b3e4bcc6cd40b5803a003c06f80e700ca1c743b18ccd08c602d492992f31af102d600780df246a039c66680650ec6001c00e871d016a040c990806325e64bba081c71d0dc61b6c1f4865f0cf223a4614873325dd02d6003801d001e039406f80e700ca029c38e86e30db612e433c875125fd029e38e86e30db61c7c6ca8dc91c12269c19d914516562cbc702868d0d5637e4594908309820e7433c406580ca12f492d800f01ca001c38f871d003a039c08282211b09019600780e701be039400e871d0e3e36546e48221134d003e00e800702a6003c25080bb016a029c0588cb504120a5425986c900ca475a053c0b523fe054c081800f016a029c25080b9003a01dc38e871f1b2a48146a890ef1342089c4fe40a78d3e0d442508007020a4c3c05340b5801e007438e871f02c60d949428295070e0cec5958b2f0d5e02d21c3c00f06ca4a14081871d2422373c6e6908309664c221b2c365001e1c741c38929205637321c3c16306761c7c00e871d13410e161248a4286cb058c00784a102060074003871d0dce1b6c38f8dc9240a0cec6a883651bd2420c6fc84ad260e46e417a831715650d9600784a1240a040c25584b11bf2375c70242b1a5062b120b1c00f0e3a058c9428295056212cc257902b06731c743b842b18e3a02d214ac00f250a040c38e8e091c0a12cc2579309210637e2104d1751b3d058e00781551aca058c3a5844b095a1b146bc4163896246f46a28d7882ab)))) (q (q (ReplayFast.packedGroup 6 0xa2c02f80070e3a1b9c36d871f190e325c647833b07322cbc0e485ed0a62050c81b830e8393178c0e441778b5a131c250815300be200410481771b92370c1cc845508e6019465b42098b5a001c38e871f177e321a0e4c4db07dd05de2d6871d0e3e2efa0acc00718f604be02f916c816735c46be84af1a6e016438e87790ef6216c42587f5105a04bc0598d78825f001c63d8d711afa12bc6788d650e6616b405c85ef0be615d46ba8433233d02e66be86e30db635b433c86110e5902ce8bf860b1ada14c41cc861107ed01960209108803f007c13d82791a81007e1cf8d64801f0a2c15c400b845e00340e781651a9a16b46ac40078016444c003800f0412002a003c00b23a2002c00780070e3e0a4c1bf830b24a601948ad929109c9003e00580070e3a1c7c0598083001e438c0bb802d08da03648e5400f8166020c00f8065015602dc005800f000e1c7438f8cef19e602e4678828f06f60dfc121838105d600bc0ac846c8173007c0078cef0e3a02cc8418cfb0896019405c80ab016e002c0b980550dc61b6c09780b10cf246fc89d895f230a44843ac90f3082a33fa097c00b052e4b82059c295003e019405580b70016003c00380550e3e33bc67980b3010243d41478243048a0dec1bf81c9226902ce0078cfd00ca002c003871f09ca33c414b837f05d629b43d686bd0d7220c425e84c70cae1fe467f8d2f19f501960058065025e02cc00f8209820632d2097c00b0412444c2d540b380ca020c003871d0e3e02cc0bb802d08da036409740b380ca007c38e90830016003c02a86e30db633bc67d8cf304e60bdc05886790966197c55488810165019600591d100160194003871f05260dfc18582ff001e33d40a38cc880cb002c37386db00ca082487185ab248e483c1c4831284130394005800f24510196005806504de082487191ca8413002c0078cef04e648a2032c29500c904be87191cb0015019600f800b06a2003c6798cfd19de019425784a3261e33fa032c00f19fa01ec005800700aa1c7c05e80b30ef21394678885b052e1ea48e0837e803f444c005c00f073a007c007800700aa1c7403280832106002c0309253016a040c09780ab0172029c260860b0c0e4b7c234865d0a620e4c1d1846f21c6152c6798cfb1a0a376c30c83ef19fe1fc48188330825f1c7484180830896003c00380550db61c7c372820921ae04bc67d874b01ca438c0bb8079005a11b423584a1096e130423780bd1bd20ce42b387750d8e1dac399885f182a20242ef84e084131c7404180070e3e0884873820886631054114c6c709bd0826007800700aa1c746798cc922a2341407284b3017a1dd43bc877d10be216c41888090fea213410492df07260e8c67c841107de14c429d860b1a050886007800700aa438c67991511a0a039425980bd0eea1de43be885f10b620c440487f5109a082496f802d07260e8c67c841125b908260078d05096633cc07284b7098233fc68182290ed5040e261920480171c740329083001e001c02a800b015602e405384c10c164b7c32e853107260e8c871854b19f233ec6ed8039041201a2005c71d00ca420c041800f000e1c7c1c3801f00ca1c7404180070e3e002c0bb802d044211b2005d13f05ee112c00780551a0a33cc67791bf09660394554810325be0e8c67c8411263a1d64005820c8207003c68284b3089646fc677871d21061b6c3718679096e13040818cff099623aa17bc71d2106003c003805509864b5496f802d074642f467c8cf319f633bc678803908220394034875f10be1e9490b406580ca1ab417b8065003e001c38e871f110e43a400780071a0a13946798cfd19f633bc03d84af0662065c053917f19910cc60728081001e05cc02a871f017a1dd43bc877b10be216c425875f0f5220b42f88cc905ea0cc410586a103921e1a2f8c0e5001e001c8bf8d030e66041c007800722fe340c0318055027a04fc17585310a9e082c2f88d010006161403442f780ca0bdc356d253052a139233ac67519d50d766c88d610d1a367a17bc01f00ca221c14a83e90db61b8c33c9059001e1c7468284e519e633f4677865f05ee029c8158cff163e1b1c1ae8c5a85ef197c03d800f19e6039417b8d030e662882081c081001e015438f80d9048607242f5820d014e1d6420a86ae80cb0194902810300ca007c003871d0e3e43a489f800f000e1c7467e8cfb19de1ab430585590a9248f2356c00f19f640d467881cf00f633cc07280a71a0626bc97a4103852a040a32ec00f000e1c7436d86e5014e182c35486068b57001c88892ec820701940078cfd240a0e64255801f001e33cc13a80070e3a33bc35e829119e2073c08186070b56185c68045ab8e3a001c305853100aa105c1b2d26d07dd040e0078cef0d7a0a4467881cf095601ec13a80e500aa029c8994065803e001c38e871f019a439c03240b5a53a2ad46b04065801e132405384bd06ca131c25080d919e633f467f8cfb04ea019200fc00f000e1c7438f801f21d233da00fc103000e1c8c38e8721016a16ac9298287003e1b0c27284cd010611a423690d925c516ae05a800f000e1c7438f85ab0cba020c841846d19f600b40bb465d8b56040c4438295001e05cc003805519f634146778cfd09ca018c03d84af010249442f482851a4233b465380a71a06072c06f87330bd6) (q (ReplayFast.packedGroup 6 0x290458a82490b5a366a082c72104d21c746b08cad1af235cc2d6847314b6033e912874e810f44fc0c98077000e31e464b8c7b18fe016407484a30676073c05e877710c21ecc11782450492452c634401f800e1b9c36d871f0dca007c06480d5031e021c67b8cfd18e233bc03d805904fe4a9c93a8d0524a217a411f8243095e33b46538245003200ec067815901c633fc95885dd0e66067c2218317199234042b082f50a6a2b6a067c00718e211d42398cf9087233fa043c087003e001c5518c86817301148454087819e007c06a80c9000e1b9c36d871f020a05dc6498d4d01720c5c67082f5052a35c40438242852b380438f833b157a2ae43518aba82ef007c0d186e70db602e418b8105019e0fa400f80d501921c7c0bb8243010e0886003871d18f231b4651886b193e0bd419c417784420cec14a8176844335f469b8cd105ea0e220bbc71d0e3e2ae4559868d25490416953801e819f01dc00f80d72312496c82c80cf1b8a35046e78dc3207e0e6432f819f19b60404082868d1aca118c9288d190076004c3a688610fe64604869410581ae496c08285ad03463732067c6db003e035c92d86e30cf21b9c0bb801f034602e400f80d724b6030c06a80cf01921c7c1108387014e0bcc12141779a9a38048e4819f062e338417a92ab15dd02e60cf801e814f02e46bc401f803e001c17b8c70803f007c00382f7190d007e03b80a70e3e007c04082850486008411f82450bd249440c98361073a0bdc0bb408781ea008400c808682ef001c0bb8c92873b03f425c80da85ef007c040871f050a0bdc1214177800e328c2578c7900b205da1b0c0770326029c82c91890e3e007c04082850486008411f82450bd249441ce843305ee0d82219c0fd073f12ec06d439d814e1c7c00f8081050a090c1c382f781ea0bda1c3c6db0dc619e4003871d18f2328c647886b127a327a053c71f003e02041428243000e49ac06380a705ee31c2053c01f24d6131c063871f01020a141218007014e0bdc64340a780ee029c0a9801f01020a1438f823f048a17a492882252312470c1b0925b018e1c7c040828505ee090a1b0c00702ee324a17bc02105e700640354177800e31e464b8c7518d209fc01d847301c6056692c8092803f1b8c36d871f003e029c93a819303221acc6e28d411aca373c66d917f0d1a19e46e181050cbe056c59b40a782b233dc1b080a682b30d84359401fa2a2001c0ac817724ea0bdc1ce801f190e03d40038c8700c6010c043c43500dd007e37386db062e007c38e871f0676021c6a68ce11c0201640e7810105ea2af455c87330d5637f410984c50c161eb429888310f0a04da043c6e70db60c5c00f83e906760e1c07a8087073e0bd48af8cea852b0fb417982b1228a0e3c14a43ed8b5a4acc17a8d58810f0cec38e871f115622b45598ab908a216b433a868d08a604046ae8e11251e073c3058531012a04dc3c187811096216c3aa87b70f1e004c117815f0066021c12281790142331a1cec007073a486c643439d8db605dc371867905ee49d43738159062e1c7c19d839d1a9a338470091c905ea2ada1cec2f702ee49d419d86e70db6056418b8221070e0fb425d839c87db03d402e871d0db61b94303860b0ac61644039439d86760e1c38e871f07da0e7455943ed8db61b8c33c871f07da3574667868d05de2b2c69f838f160d0fb638f82f519be33ac33a8884873f457c6ae439d818e034c39187210e3e2ae42278aad09361254020843e870f001c38f8c7918da46c4651422186761b9c36d83170dca159c1c385ad0442384217bc17724ea1b9c36d8159062e007c38e8d651ae234dc6688d7d05ea12bc17b83e9071213143058531012a40ac0038c7b01ea017439187211ae6038c6568041073a1254214806e873b010403e80f5030e028a1c4c71d1af2436c19cc73315c50bde6be86e30db635b433c86110e5e2bca0bbc6e70db6056418b80070e461c84145815302ee05cc67b8cfd18e233bc6648cff00ba03d417a8339098e036c03e82f707d90ce66778cc905ea1b6c372836119f6159c681853b0e622b6a0bbc28b02b205dc19c84c71bbd0ce614586e70db60c5c38e86e506c2159c19883391b8a35046e18dcd19b614ec2d68ad905e240e46d143398dca1b6c1b0856702a61c7c19d838725660ce46a68de51bfa0bd429d8ab0870f1c7438f82b115662c8c1c78135199e0bb466c43398dca1b6c2b387230e421c7c95985ad1ab237c417a8ab91562113c29b8aad1c16126c24a804108790cc637386db062e001c38e871f18f231b4643886b089905de0a9828b0dce1b6c18b80070e461c743908c7b1aca35c469b8cd100ba03d417a8177098e036c03e88b311620bde24d844f115d05de668871d0db61b941b08d6d0ace35e429d85ad15b105660ac817724ea04bc0e442959aba0bb46dd42218d1a26ca0e4c0070e3a1b8c36d871f18f2321c6498ca306761a34595886b22fe19e44428c8e82ef496c07c805f000e1b9c36d86e50992131c0bb81c918e105de26384c901f2017c00386e70db61b9411081770392327a110c0f900be001c37386db0dca324c0e4c2210aba07241c7830f0f6204f20e4c1c50b22467a0bbc4c7231212840ac805f003e45440bb88610eee1fcc41580bd22da0722110c05f0f6204fa0e4c5ad098e462425080f902a6) (ReplayFast.packedGroup 6 0x40ac64b8059095e068c8bf8c8f038a0e6432f83f10c2e104c64d422f800e325c39187210e3e31a424d847316360d5c5e7422180d60882082c01f010e002c082871d2056029c8f581c8814f44fc0c980771b3e35747048059094603a405e877710c21ecc053800700d6328a068c06d0816138a053c0771afa499c0e7822f048a09248a58cc680cb1c74815913f032601dc1c080a7095e0344067822100ba019491280f300ba0204390871f05e508860038c79229e325c02c8209817a1b1c3ba885f0f7a0aa2068c077032644fc05387210e3a40ac38f80d10392489413382091a6e34246a8833b048e1b1c52342098e3a40ac0e4922500ba12bc1c0819300ee019402c874f054e33041b18d288393001c38f8c7b192e0cec346922081a30a640d180070dc61b6c38f8c7f06ba495402e80f3118e2cf406d82330167131433c40a787021c7481581a3000e328c6cf8d5d1c1203cc91284a301d234cc1c282f7198e091412391a31afa06ec10486068017021c00f80070016324c7008dfd0e6601ac0038c93244a0342005c0b3010e007c00382210662002c0538c9f00d703cc02e80810e3e48940e4806a814f12bc89f81930e3a1b9c36d85ad0e660ac447a8317033e45b403b80a7052b03b489640a78e3a23cc0aa91f1018a02f40e2877b0c1a212c41685ee8017007c04383310166088438e86e70db61c7c1c380a71af20ce419d868d052a0a745958acb0712002a053c01f010e02cc11086e70db616b48a282b11a6e029c1c4c19f062d0e1e0038c7b10d6451464f4331819e0cc2110d13f032601dc00386e70db6328c6ae8e1100ba03cc02c92850b5a0ac491282eb062e34cc0cf9057039607140bc820b0c1a1eb44188793105e05842f680ff25a502ce043801f227e064c03b8007070202cc6498d4d1b2237f402e922500b24a14692836300ca32f2068cd251b221c8438f8d7104ce0cec8cd40b3803e0e0404380070e3a02cc1c3822118f2356402e85ad0e6623cc03280d084430e1c1c0805901a205dc003886b193e1ccc38e8a0281a312bc0678081227e064c03b87210e3e055406880c501aa088491282f384da0bcc1204363849a03848704221800e21ac64f91f10e6602f43bd884b0fc220b41b1931305d614c40a18220870f033c1c0913f032601dc0038ca31c2201749129285070a019466343859a66038412682f6819f0204003871f18fe03cc91280cf0393006402092430481033e003904b18fd02ce00f8087000e0cc41c280b3014e31e469b8d5906720a5400591448167007c04386e70db61c84061819f03620c5c0678221244a099c8d140a7803e021c1988385095e1b9c36d80b3014e0c5c0bb8220814f12bc05980ed00fa021c00f82990e3a1c7c02f80db014e072419d868d0672002c59540a7800e31ec05384b9067102ce02c801f0662021c89f819300ee001c0678295195a31ec05380e101e60ce425c80b301790e16003871d0e421c7c6518d7d24ce384491285ad04ce34cc1238a428663001c63f8d6107120ce217bcd5d00b2438214ec71d0e3e2c0c58385ad0d1a3842104c05901021c7c06c9163047e091486e415581021c8438f911d047d04166b0915f1b3d021e0828087052245aa082c721003e021c04082910e3e08fc12181d304da03b40108019044a44fc0c9807702aa036c25e84c9098e462408291090522001c63c886b229e4b5c3474105800e442463f4087a54e021a067c01f019e0a5419883890209033e39082690dce1b6c18b80070e3a31ec6b08d371af233442d682f5019e28d2043c01f227e064c03b8007010e324c6a68d7100b2073c19d81771ae236440038c930e461c74390871f04d232f412480e1148608bc52487b310c21ddc05e85e71bfa40ac6fc849b094a29046f284cf08ee28fc2148dd2810f007c38e808720560e1c1c4829502ee0822005c04107120cec38e902b227e064c03b87210e3e16b46ac8059001621843bb87a70fba0bdc05e8385073a0a74493922506b2099c524439d80ba0cec07d871f160e113c57e91d300d90e16221805d01f61c74815913f03261b6c372838125520bac87d83ec85ef1c7481584ab1be210bc8ae400b80ee1e343d982f70015082638e902b000e082464f42958676007c89f819300ee1c74390871f04d20e1414a824901c2290c44e8a450b5a11446ac80bd039e49ba1c2c0070e3a1c7c435838518d10e2619d871d2056001c390871f18fe366c2d6922504ce3444521824b229632c21c3c00723d631ea04ac77b0179021e00f8087012a34dc19d81771a7634dc6a887230e421c7c134849b195611cc1248a40812b007c043833902ee02521b0c4a323c50256264871d0c1614c430386170c1a177402c913f0e461c8438f826909360e1c19d80951b2a33041248a451486113c520409580b2064c03b84a3071232c466180e9017a02543bc8ca510b60d848db438989460cec079805900ba064c03b871f01c611cc05e8a410eea0924125885f1a22202402284dd081601b21c3c4c90e3a182c298913f032601dc6b08cad1ae635d407084a3017a41243bc8d6d10b60d861cc841324d10ce60bb810485ef09148a541778082017488441058e461c74390871f04d2126c082833b052a05dc6ca8e05049216b452142958e4209a438e871f196233142d680cf148505de38e871f08e6))) (q (ReplayFast.packedGroup 6 0x9ec88b48398f520f7a41bc4b9028920ce41285ae90630b14174482f81fa0ae2416c427028920ae012813c90531d0c48848238c320712410c02b0249207e0d6813c900b0dec402837c90330a2c15a480f81aa06fa117c2ed045d20061c680f91001201e07c84f4900b0b341a7480185120ae23ffc36b01b51fae0d787ea8ff7049c096810b05d11fd62c68505215d1fc61ca83ee8fdf1ea41f147eb852e41523d5c5f30f551f9e23b80908fc712e4200433181da0cc23f0c02f07c11f7e83282008fbb1bc439547d38e924b923e7c2970d7d1ef635880688f77179c3e247b7872a0fc23d9c3a1084e0f8a3d8c80909b91b3e36785e88f5b0e841f1418b83161caa3d4c3a7074a1bba249c4930e551e96131872a8f4309cc3cec0e1007609343c3479b81f613ca3ccc315027d0116022904a8f1b041c82d433189f20cc427a43158e1e0c3a186c30d0dc20c523c5c07722311e1e03a916482b301d40ac45eb80b217aa3c2c06320d90076255801c8eb3016c3ac4783875241ba3c0c07924991dfe07391f88efb016c8fb477b895a46023bcc06321651dde2ec90888eeb175c8434771809e41f23b5c71f21191d8e25292e88eaf01d490c4755809e449a3a8c71d20c101a602a806882bf01dc0af420b80b2082a049c075012508c603c823082c301dc0b0416580ee05921f9c05b07e50fc602d83f0811f01d4047445780f6115a1f7c05b07dd0fde02d83f687eb016c1fa420f80b2083a109c0590425083602c820c84230164108413780ae04da22ac07b08a9116603d8458812301d4048423580f208d222dc07b08b51d3e42e88288e9b217440f474b90ba20da3a4c85f1a19004e42f80128e5f217c3ff472d8fce1f3a38dc7e70f751be63f3878a8d9f20cc41046c990662062362c8330f311b0e42788488d67213c42046af909e201a356c84f1071179e43285e68d1f219442146758fc6203a32ec7e30fdd1956418884c8c2b20c43d04611909620b22f9c84b0fa517c643087ea8bdf21843ce45e990b21b3a2f3c8510d9d004e3a4801286bf0cec0c9827b06bd171603092008b871c1c85644fb810213ea2e0c081212916fe02790848b7b03ec820446581061192054c07d0151029603e80a48437018410d44678106119a235c08308d5087e030821e843b018410e42438102090a11dc081047508f6040823c847f020411f45ab8102406a120c08104810d2e38f834a8a6b1c742df452f8e3a1702272c71d0b85100e38e85bc828b018c201413d80be04f20a1c05f028501ce02f814480bb017403940a380fa028a050c07d0141050602f8140827f017c09f44db8de61952267c6f50a5d01be02e806e85d31bdc17444cb8de21c6a1a6c71f06990d2638f834882e301fc0b8416f80fe05ba0bac07f02e911b638e85c4880b018c202440780c6101a200c063080111a62258204817b020405e4463894a4c42229c00723d1114637b9068889b0ea4831444381ee411221ec047087910fe0038ca28873001c64f4433800e326a217c007192d10a60038c928813001c64743ed800e322a1cec00719050e260038c7e870f001c63d4385800e31e21b2c00718e90d8e0038c6c86c3001c634435d800e31c219cc007190d0cc6247902e85ef017c88242f380be2222158c69b04cd0aa634d8494854f068c30b81c0853b018c20442338c0e182428685c2845f09fc02c81932552249c3d4885b0fbd08861108eed05de3daa110c2f505da3c02102d113001507262f18a6481a31c74068820502ae0722102c71f159907264a18939127d03466178b190d4e3092067c7e3100902f638f92408017482400540a7821200c2035c05700b2333a005c00b24a601ac91f927480d701ac0058007190e03cc053406b80d603cc00580a780c24582035c0a7067601ac00592530e3a1c7c05e89a1000e4a4443540bd800e31fc649871d19460e1c81581c8814f002c0309253000e45c2035c00b24a6018439080f9019e029c06880bd00d6041607c8287056903460038c9322be328a053c00b24a6001c63d8043014d033e30a800a817b018410240a781f2450a043c1d1040101b61fd856280d742d4135400b8016001c85f401f81024072005c01f00ee002c6e28d411b0a021c6e7921100da068c59c80e90d8e01ac6e78d410dc61b6c0c88cdb22fe19e46e18cd50cbe056c58f406b800e321c9128d1904e6016486f824700d63592043cd411b0a001c643805d0e3a01b40d184c91672181c30b8dcb010e081468c40878e3a13243058531094609cc02c80770396021c0c88cdb22fe370c1cc841306c9021e0e580e9094609cc02c913280db37342d68007190e48940358d851a321c743908d6504ce091c4ad406580ba0114037400b80ee007c003871d032644fc043800b034640ac0328c931a9a36447008df900b212a407486c7017a1dd442f87bd101201b4079805d038a010c30680d080db36441c082a880cb007c043800b03461c748158065014e041406784af227e064c03b80070e3e08841178c792376354402e80f30d8e0714021860d00da102c271880f0fc61dfc1b088c906ae244a117c0770326007c89f80870e3a002c8158065014e12bc08280cf044247ac02c84af0e3a40ac00386e70db61c7c8a78c97017a1b1c3bc885b0fea08bc0768233062e31b417a8abb06ae2be2119c0070e3a) (q (ReplayFast.packedGroup 6 0xe5420783ee994f04ac09285d7099d02ee1f880bb04191ef626e87bd101901060208ca69973419c0a244c7898e05123c9c0d7018e07120afc3a308c9056e13b80e1232d0036855821a80030cec124879302be0004006815a8f271e4c3c887b90ede1e04001808e82cb16b40b2415b84e2056a09bc191020204da65bc38b069132c62878cad87621bba655c10b00320b2409240c1818202fc1d18051006132a62e5845f1101329e075806e994b0c7c4be45918b22188456c9012904f1b0c4134ca3827e0c5a64fc05f027e009406d4c9b80c2087401380da992f1c7c3954c938a0a320e38786ee8c7f166c85742dd8776147c40b881b0d5a1cb431f86cb05b9291e1dd893f8c4e18ea472c1a11599238605882970d7122ce387855c915b1a84315869090e71a6c04f82688d8322b43eb882b019a032c064889110e6220c470837f0d822264459835b0d4e3f141788f1091c31f5c46684cb10e6220c6458891019a032c05f807d0052005404088e510fe1a6446086810d76222c135887100de051443b86a10ca20c6c47048e58c721a142ce874310f923867e88e7b08223f62459c0cd01961aec3eb88ad119a2244013821b1056032401480810e0e0a741bf871511c222cc47286a11ec123867758f7b1eea3de4350853711c1239603f835b0676291c4728ed90a6e3cc2466c8cd112123467af8f6b0d1a3dca466c73d1125232e313863d118b24fc41e48c180fa020434c81f704d522b6465873d119a22b43a188c091773be47b182f51f4522b60128015037622b42cc8126915b1f5c63d88bb190622b441580cd019603242658705118a1b041bf88d1118e1aac09a8f111e120bb47784c8f8b2a1a12645c7d70196032405f837f190f0ad41c845958b2a2cb247bc8f71d6211c475648f788e611d478b48e7990e239c2f188f6990f177c2f28900926b0ed449a4c83819631fe013821a98f7164c5964c798bd231d6364851891bf176424d47d791be1f5c638c73d0e6a245a636c597099d31a631e8c2b8d5a1f2a35ac2bf05b501b6385806c8cab1ad432a91ac984b092c1238ec491e33adc1248f4891c7032c064808306fe002a46fc8df037621f43a188909143020c03f85c91141237e0128015065a049245ac0c9017e070217cc70305f121a627f85710a351f5e06480bf119a1f5c612886902ae23c445a85c7038122d646687d7184a21a40ab88f1116a020c03f8b370a5e139447185dd09fa141c46f8703026a15c429f909f0a3530960dd8828981b189c113844f0d292fd6280857f0a36246616d89038e5a206a450c50709c91f5e040807f0fae2284486822707163cca450c90311691f5e45a82c311421f5c481c35b12311f5e03e8081067e1f5c3a5838f04d2099434c81e512062efc486482b819220aa47ec8af04d51f6636187d8905320a447e490f8d5a18ea459c8b306b6243a5dfc6270c792dd606580bf05692d6e0138200967b1bdc3954b3989f2126a59bc08300fe2cbe28684e4965b1c1c2654b2b851a076410e49cd850e116a1dcc9e3139a0ee44de41df83be07843774b298dde07841a74b2780f209c48d6445b83a208721fbc4ab07320fdc8d0845a9647185c304482d874220b258dc467257a172c4d94b19839607a258bc0f9162b068c06d4b0d9f9a106c7f04b0b898e101a583c02d157a40440934b0395fa2c0c39b873b16e92c0e632874516f12bf639e87350e822dda56cc05f15b12446286891095d7189c31f4ae380a61fba56fc6250c562baa56cc0630abd22f62528415117a0fd2477c03508e60242257c5ad08a9056e124815a88b3107c20d8f18846b013c095415b811e48c49224009895e1a3413e80e308e602443b487530e5e115c22c8009002223bc0ad8234959b020414780da959738cc3468e2c958b014c0184abd8c662ae638686ee956b136c34b869901512ace13881cd048e08c2556c54f1553069408780729547131420343e7897e0f9a15dc7090652132a159c2bb018a0aca536c1890e5529961b382cd0691291e7b782ef1ddd2916312863c948713fc2b5851a947f173c3954a358b9e133a4d9c50d0a6904b6084816e825304b400b8128935f141c85749a7851e0df24d2c507099d0f9e1d4814487bb0f7400d83e6934303c4052493f8e5a0b62485c6eb09b5241e4858737120d24f6163834e92771c3c2b349398e1e0c4249ac8150a3124a61ea84da924f20543eb49138b9a24460b58534921317c4405489d8c6218bc018488583a608f2110c89d044222147bb48f58c4e1a52479c5010b6523be03d84af0e9123b603e92da91d7005c0fe48e98b96139246ec3a1084a1002467c04d0145071e65d92bd0746071a464c2e7009e080a461d1c70fe522fe1f888bd82c601a21cfc1a301f60e7a458c0570a761dec8388136915f1bdc379820291570104051489d84423c32444c10f05e5221617a82f11f7d22062fe850d080521ae34d849c8d7b031c06286bc90cb0454163816e90c703d4430c0472075217e084819d02fe05ba42ec0e3007a11dc049485b856a036427a485981f221248964857833e0e340e248539092452c0c3804904c209740e187fb0dea40ba428c0fd0569213e01b8068909b110427c484b8c6e1bba424c38f01f2452c0c3804904c2097405187fb1087175437a872a875b175c39543ab875a0eac377484180f2) (ReplayFast.packedGroup 6 0x31d61dd8a4718ea20ea818c1e712a1025e2ec809698771cfc61d502d877a0eec5bd4a898c622a2280ec71f203d406e1de893f927e205c28c500781b200bc11e4fdf827a159a47ac22511e90b762c082dc8a3f147c41d4fc5859a29941b38709065613ec1874fbf877a18ea380c2bf0e02179a7d1c2bf05b13e7661582e09e67172c799816b0a6a1ba4376876b09b60f640954f9b8e1a0c4a7c9c50d11651b3617082df06321b3426585690a36380431e4919923221a26e2c81b0df2053a49fc6ad127d36fe2e68dbe995b0ebc6564dc39b8637140954c3998a61ce461c4f7b859a0d9c1a54f79898619e26e1c02b005a370a7bbc04b01453d8661582de9e9303c40514f338a2605b429a4f31875212fc2334d999b32157a616c15718593c4638286789e1b031c95e4f018e1619e277cc0832022133c1d18ef1823200c2776d2bd096e127a3edc0d706f9029e04184cf0746029a1a0c7db06813bae77587370e722f7a775cbf10e862f8a76cce2d1d8b3ab439b8eb78e6a311a756ce2d18921cf46254e2d8e721d0c39f8c649aa3035c09e4b7996ca35425b3c73718892d9639c874318c12a9e5538a9f953e1cdc5504aa78e721d0c553474196ca1cfc3a0873516cd2d965b2873b0e8e312a5b2cb790e722d92708c2850485383e0168e0b803604aa069c01b0405008e01180d29c13143c01840d381a64af2702c7070ab9380e28e8e018d9220ea6fec4c30522090c01792bc9bf70c446fcc1a5021e05c26fac0fb09f137c62f283eb200d2ea635186ab175137a635186ab18792f9e35186ab17cd379601882d51abb144437748f38a0223cc5f4d0a30a311f4e07487d2961b2c3473b4b4f97d22d4c39b8b4e97d31cec3a28bf096ef1a845f4466187d619825b1cb630e8a1d1c6ae4b6396ee1ce439b8b6296ef2ddc3a18b669513074c26d4a87950e1d143a38a9e950f2a1c3a18a889bc719e433f840096e32dc439d921c974f2e9c5d64b71a45a2dc26efc4eb0b3a18826edc72d05b5375e1ec8dd383f2136a3e4c7c905b51b4e91386d29517374c39b87451515374e553873b1511373e0ce80da9b4730ec39b8c369abb312439d8b629aa3311439b8c409a8b076414682429a0b10b433c8682915b1b0c45647bd81ce1ef2000c275000121060c988408f0f03843c34c258962354247ec72511f923c661288f082b701d40ad48bd81ce22f2458c19911610076073801c90af03e442b44938076124a0b2c19502c932961918ca499271bd46494b19806e2c623f3c0e30fcd2c8e0d18b228f0309ec3c0477d84fa1df23bdc05b0ef531b62e78c6c912f173444b4cfd8b92368a67dc4a31ab933a60d48ce899e306a46a24ce18bb23382677c19f027d33060878cc092231734488475781be1d5a3a8c0070ea1241e03b871d00f633f48418cfb00f233c49298cef25aa341437186db120d373638e871f02ea00b488780d7257a069c0054dcb858e0d223d3c6670f4d017e2c7805e8b570a342d548e38e3e238a6e4cf9d1f3610447314dc58032006c6e1c23d01b2119a001c65f0005225e0b5852e911f225c4474dbf82d614d4376834e9b6f132414880da920f197c33c89069b5b13142a488dc9b53165c3104da382d635c244bc737112d367e166830e9b371ca426786df09951d2e3a5863c9b3322cc4bc4d958b1a133a6c8c02b002e080a6c6c1d1043d362607280029b0b1bb41894d81858e0d2a3acc39507e5000e00187589afb0ef45754d798e1e1c342024bab974e2eac3508bb0974f1a9c3518ba69aeb0ef41dd89ba9157154c85c420b839609fc10540eb81d622aa6b9c1d3040135c628385349adb06a40964d6981c612a40ac4d658dde1ea46b1c635006135861d087e29abb0e5c23884549ab30d3c1bf44c78cd2131a27dc1d909f5330e0798cc2852b067c14a4ce9898233a2484c01b074632c41628ca68d73041c17e813c8d6f1adc06c86b88f4f1b7436a86e30dd242ac143821c8be3072c10581ed0bde1e9a1dfc41908ee00f407184a5072a242465e87f3231e17c440683bf0afe1372484c41908ee00f407185710aea0efc48484dc9aab15c42ba857917c1354603b805b0a6606548ac8cbc81eb03d46614d4d881a3a7a6a4c5010a31120e06980230906119a436c86d041935162dd8170964f49143dc8b269a8316643454d3b9fd63f7c3468f929a6f193c345475b881a38ba249c24d01251246248849289c31d6c2704d3388161a2a694cd291ce210747e34d29882e103c7374d2588223f32690c4151fc1347620f8fd29a33073c2f54d1583ce0b8461586409a2309e48d547bf8bde1efa686c24d21bd342696583869a071bdc37a812a9a0311a42144cff9d3211d470f4cf98d2e1a2a67bc6f319eb1a5c80f4cf38dd21b742b14ced8dee407a675c68b0d1218b426d4ce98b76181a672c4111f95338634d809f093d22fe1cc84548023337473840038022000c45f4cdf8c4a18ea66ec41508363f1a099c5cb167904c609981312229336e3af911b07dd3366461809099a319d426e874309bd333e34c872a8a3f1b2428f405f8e0e017a666c7bb05b123164628a4480bf018c02f85050ac5225638484ca911b225439b888c999317343954cc78d3207dc485c90b05d114f637f86cf0a79331627f8a43213e4262661c44700b91d663ac820c998306942a7813e997b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409c3a587430e722a9c5f88af917ea30ca3a5cb63204e1d0c39c871f02d617343088911166e32a40db85ff04662a9c5b2891514fa112c31380db03ce1d2c1b4884711f130665b18fc517b61d0c39c8aa716ca30545f88af9057e189c38184ff0bce20445214bdba04e2d8a3a7c5e50e9d2b767008aea8c231bc401185cd0bdb1a7464b4095812a18442f642dd95322b7416e81e7057e0c6c462867f18310b7654c8add172e2f6c0f3831b05b920ce1dd8581127d1d3e3a7883282d300ac0b44be397c621a46014c79877631e26f4cde920ba3122837cfc50de2008c2eb805f192e41bc34e4ae1857e0c6c16d4a6b94d623cc570474f857e1c0c3a7506f8bb21bc438387f50a0a163c29e811f07921a1408c9003019225e480a502782fe41b2554caa9028200ac16a90488d9f1b3c84c4fa38bae14f23e3c7070bb21bc4282853d00be047c3e38b289e4f17842f18bf6839317840e44ddb8c4e1a4a594c71f16524122230c461151123a60b588e91226117c0538608995b36040d089a68f8f0f2454447898f8e1e223a6c1350e06140c2ef924b0e9a14fa413c4c3195a4af2348c8270d2136fe017851497eb0afc18d8bf491eb1a7439548f38636079c7d146c3889e0ef46a488f3102e054436188f5069d14663d483e083071c7c824834f005600bc28a81de80473c9c76280231dd614640b581510d023c9c0c18b79184236fc2808825102a146c28e8581204e1cdc5ce45199e4e2d8c7e2906d154e008c0c186811dd614646108501210a41bc82486ed057a1b8416a8ddb05b61f340d886c9027a146c2b49014a10b0c6c4c750158ac2158c26286069bb71b8415e85fd0b3e146c265881b0632376a6dfcc211b7e405439b8bc2a0df0064015812a9843308439b8c1ca0db0b1c196906ea0c701240954f2780463bac79381830a323b6434087430e722f3c6198b6508f22ed2793c7430e7e1ce4632906d16c5382e2c28575170117f62c08571171914660b585cd0046146405385fd20c6269c37682d509ca130470545fd8046146476c816b1e4e1734379871f210a1c1c28685fd0dde139416a8e0aa10b17340b580a70046182406680d909824274272838b0dbe132c340859ea0fb16145c3507b8a1e408a83cc4c1197541c628786eea0df1dac174506d8e3e0b1c19682e90ed6193c0c28b3c9c17382c23350698a06177c84c506382d63b640118f27059a418c81d49a7869e269c1a550638a26412400c812aa0bb1a8461f4dbf978e405461046af8982119a28cc16b0b9a36fc29744798a02113c2bd83b709a6146423c86af102d40562809014a06f006401783de95731bcc3168ab8a04f2f1c1db8ba0a017420c2ae409b8bb21a5c00d809b07b22402803c57f0b022e7a799c979204d3c9e37586312091029e06480a6967301f404180bf019a2ce277cc02103c608e406d4cc58bc63312776c07f004e4122702ce05093d3ade09f830c9d5b18ac3508692804704840118aa6952f3ab454d85df152d3ab62f185e11521381622e84f89be30d2c1a680811511370e03f80810699354609a8f2499d302fc06481c498b72a24018816982d2412261ec5790b122e32301c0c70c052a2616982d50061245e8418cbb1aa2159a480ceed093923fe18d8ae491f70cbc26548f98d2a08941a640238bae008c28388a119fa05ac27284c1014e182447d853d1d5a008c28385d702d6139467e84c111f6228405386090a7a23e247dc3d5115b0e8c2334023804622b47568023115a23e639b87391d6d22b630085d70a7a0f6c1e686010a0a41744468119115a00c483380c90c0d22b6379871f05a618c437740238046060c5bc8b6311f23ab47e28a8907a613c447d8743122e24546198bcf176a22b422784d3182a177c80548fb87a6240447f88ad11f52a2675685d70a7a1a0427888fb0e8630cc5e78c15176a113c2ef8a8891f72f1c6108ae91806113c18d8ba10aee31245e38ba109e213547ed8719201123e6379871f0bae1cac0c187370e721cd460e8c471786113c3268fc515ce23ec47c85d70a7a2ffc2f281351e4e050c0a080d50186035c01582d5206d2a26269900a915b0f6c1e983cd0de61c7c2828e0502322134383803105a61bba426c6310c5a32e227ec4fd099d14f6282858f099d008e0418023098233a430380a781aa06bc84e40238046420c22585d716f22d8c0c180a7197611ac261802f00363be42b4884d1c5a1ce43a18e050cf6166c6198af9182a316c29e8bb4909b21346248ae91d5a0afc18d867b05b630fc45687ca909b1cdc39a8c1d188e381433d859b17fe37a461e8df11739060e37986972039029e53280a71976401c23540a787aa1a5c01185d71ef629940b48a89018a036411c92bd00360ebc053884d0305328e38482cd06920d2c27d816702d2328a6dfcdbf1b861a5c79950038e3e00c41698d649dcf07fc7734fff874611aa702c5051c091d363a688249d3f3ffc80184111d3d14f62ef85030c560afc29e4e058b1e3812830c02d0036049282cc70d0c6a1bba82bc04901de028282ac5e50bc23002822c6e90dbe41120c1c5d50106047c01883a30306127a824c34f06960a3c11e5045842e19e2820c05107c140fe38586ee9f3b3e74575503b8de21c7c16687090ddd2a26544823ca06f036c11e836b0691278e0f389e2a06b140463a503389fe) (ReplayFast.packedGroup 6 0x1c6c3968ddb049e292c53586fd0b61292e14f86a30d422dba48bc5810ae22e3a489cbd50aee2e12488cb4f0b0215c4481cb9111f71cdc5ca48ab97ae15dc5c34847858e24d240fc8851b95017e01181bb00bd1d7678b8e29082a3c4a3a5c7030a06113c2f2875d056d14762b1881f0ab9118608f816b08c113ee1e784eb215e14242e98621030e417c24b41e18e221a2a0dcc16b09c9017e02f8b0282cf05ac67e80a7134d017e423874b00be1b8416688fa80bf211c3a58167126a00860ff80230ba61c7c3ee869d00be328c1b8837300421c2426582ff0dea06e40f0860b0992147437489030d0a22ac78841e18046174c310817f09ce078202fc0230ba61c7c3ee869d0dea141402f87f5023e13ec3424903879e377c27588ab23d6112247fc5b111d123e606280c306f9118637688a108c21392423c1670046166458144fb9dda1c7c27d4815902a008a3eacf411ea61a347a747c7874210123a5c12102cd0ade2f282b682cf008c0dd81668dfb140427f8bf68d8704d4782416795fa059a15ec50109fe2d5215bc503212d059e0b389030046174c38f87dd0d3a008c15b82bd03762dc2330c7d515490af601182cd12220b1c0dd86e1057a164c5a78a8b0dfa14043a542b7804606ec5b880230376008c16682c70dc20af45a786c3056e14042c986610e971d2c52588f90e7629f23a5c50103ce245c1dd88f9176a1cec5a545938b3a23ea15bc593056e1bf637e88e914951bf63a583bb0df91d2e5cd873b16910ade15b88468b272a6c15b85928d870b3416386e10dda244c30b88fa8cc314043138661152a2a3c541870318f119863a28c751509164e3138a9115022a3427f870321ee291a16ec6a10cc1059e2c987c70da6008c0b385930f8e24443a582dd11fe1b0c39b8bcc8e97164c3e3802303761d2a488c5f51221164e0b385931205293647f8c34922f2b746a44593804606ec49a802318f60ca40ff8593122e29a2525ca4d206a292a48bc0230c32245a534c0230ba618840dc81b30bf205fc0f0ceed069641241a782ff03c23be249fc32f18f524d601181b302fe269a48bc0230366164c2e98eed0c422b64276837102fe0d2a0b3c02302ce1f1c48ac1bb16050b7661a86c317a1059e16e8902814f059c053490391e62c0a47fc737186123ce0dd8022856f0adc35586a30cfe309a15bc5d31bbe068c30584c50992130425084eb0b3a102c237860d056e4034807900501d20e6426e84551bda202a15bc5d30b3a377c0d181b90c16036426482b71f71211e6198a6f16be0a7c2e9859d1bbe068c0dc860b01b2132415b8fb90d4219fc614482582d6211c1a5837106e6008216ec02303762dc44798023169e140416e8709104a23e447f873b18ea2d2a16ecb4f0a0216a401186f1030605440b382dd11f223fc39d8b57169617941dd8be90b6123fe63a8bb491f31d1439b8c751699209628085a90ba613ac6ef85dd0346269c3058151030213042d88497126a209216ec5d309d6377c305818109820b7449f48f3804606ec47948f5818e182a479c8f319460dc41b98021112d23ce4238897912e23a639d87451865225e5af845f8e6e2d72010ceed004605ac82481b90042036c22f85f7112d211e011816b102b06cc4d347c98dee23d23e3c0230ba61c7c34e87dc8e9f1c6477e474b96a21d145f744ed89da139c06d46fd83ce3d8457546cfa0f2245a34ac70b0dde18463198d628bff416401844fd876a13f22f6c05307c217a601782008a3b05fc59444fb957a416462d402380463b140118e2c869b0ef428f8d7c85bf143c55e42dd876a125a16cc72f0ed108ce1388b26830b03a4363827721bd008e0c280231b46061401187390e8631420c2cb63030a08cc837816b0c2222843e3423396c6061409086cf1f8a008c48a8aa90c0208cc5388bfd153a2b9460d8c4503ce04d42f28ee68467061448a8b631f8a04843678627154e308416c81e705ba140c1198ae90e6e2b9a119c2bf063608cc66642dd8e96300a16cca770e6e29ca119c6fd0e06300a0c2c6cf16c63f1481381850c2208cc5388bdd17822a7457288ff1836079c28083bd057e0b64481851c84672d8c81381850c221b3c7e282dd1dd62a9c280834d0e6e2f0c5398ae7077a079c18d8f9c830b2de45b18185204e1b3c7e2862704660b747758aa70a020d3439b8a7315ce079c37e82bf0f760b7a1a6ca7715d220cc0f3831b057e2e84462867f187d0b7616e8a6884671c7c2ec8b63204e1c1c378816b1222143459b8ca9036e2ca455385ff04660af4446844b01b60da41a68225050a1a541c8884706321f220c2cb631f8a1b3c27d81850c222a7c5bc8eeb1842189c28085e90e6e2f0c5ff8ae7089e1d3a2f4c627180629dc5748bc70e06079c15f90f71af9061627d8b630de2008c83681850bd913ee3678b631f8a2de4775862709f630842808bdb154e23e440d86c90e5a17a439b8a7311e62b9a2f4cc0315d21c0c15f85e889f72de43678b6302d623a40db86df0dd21bb4776834b0ed60d3c824836b044a13ec77c845f112e131426486791bd2376c423881511f33bac5f188690e971cdc5ff46cf96c623e4367874b20dd1b3e5b188f902423f1448a86ce95f3079c4b346cf8e861ce45538b65182a2be461986270e06177c28182bf0d9d2456308850711d123e65b18fc51832)) (q (ReplayFast.packedGroup 6 0xeb23a0c3270e810c1e33c8ebf060e1bba0edc2932196086c0ed82e89d7f0a4c00645b7875e16dc95e4ebb8dea0c3c18981ab14de324c09f4d6d9ada100a734c35106791f8600c87e09c5301240544e0b809200c408c80a89c030b241744de981e607025c3c41b1f612dae2ea83d5099d229e4538030961313245c34b0583522c22527ca4f16d6089c58247bf80aa1efa6efc72104ce2bf23dfc05700b638aa0f4c0e504e2073401b824705461efc0f44ddb8dea1c742e4872a9baf171c2e981709b471ca41344c218bae30826cacaa90746002a6c4c5cf0b1635f602884ce9ae313248e642bd82120af25b7c5051b29146e04082910a35205636f881495932dbc582835b1591000e25980029ac7037c0344d5d8522090a6a4c4b9080d342607d862099fb006c0374cf1835a32ec23385f5005a01ca4beca1712fa079c4b24ccd8e7a265a63fcc7f01b51dc61738770997b00a41f04ca9a0ca2322652c10102c108ee0ef823a82bf13040af47c18f820a8a651cdcd06b9320e1cc84ab07e131e606180d709e9316e00b8c5a867f0b0c19f495f93a602344af420984ee082262dc02d07c13146254824d0309311603c8271048e4382498c9311ed20bd47de493185e20bbc7ba492d8cba1dca495c931125a17844954c3f835a40a20ecc1d9051a086a0d2c10f034930f625f83a9053930c60278086985314142b047a78f4e273426d497387461aba3d5c1070281050e0d5814282cf059c6e58dd107210bb637b897284170bb410587ab0649309e2ea849e984340442674c1f8a22158a60dc327106104ce38e81329833417c8054bfd84e636225fcc39f097215725fbc19d02dd2fd634d82b2845303a411440ad80aa02b25f4d0ab043d21be040807d04ca21ba5f1c4b119792f86255839907dd2f760878cf0902717246b847fd90261ff25edc0e500d12f5629086ee97a317446ef4483813e120a5e3c69b1bad24a634b8928892703842494b518b8e2d424d2c5c913492f0e0838cee960f420c0054909805e2c1a24cc3af121104c602b8130892f1264394849684170bb41054bc1855e0ab406d479780a2423c09343df80a20f7a28dc0fb23f51406280851b0f2e42a25c3c28b162d2de6136826b055a090a5b9c07d0106127252bc1390ac62a3c2b048d582720c4a453c93f14ad173646a831f114d0006070800088c3173423048818dd61b74188446188c2139444081a901b52d96892800a96bf067485d4b5d80a204aa5abc2d12175245e82a8917183d2d5628783b295371c3c83846cd8d9a329454d4973858a2af24b7c973089e25ba127c227049d2d462fa89b2840f0e241038360969f1c2c6ae4b4b834229a40e24b4980fe02041a74b379f763f3c3998fd0965323c47c38ebf049a3d0a56cc08315b12c9e7aa8fab049a3b4a584c1af06952bfe57f8f891d8e092c7a64aff95fe091c1268ec295ff3aec1248f46945f0d641ab8a2e95fb0e240058aab06c914be597852f09761822575c50d19052b9e142823a95cb011c83941a5834a04fa103d0f5040e09241c347e7807a1f9a56ec1d304812b0639a8ac091d700ac4754ad9874600c2560c32112fd2ac6147824295570a846844aa9a5be002a552c313061e06ac09f4a9f8de62a2c3798a5720f523d606188f4953b0a4c10e4a9b864225aa54ac5a708652a461f386af0ab92a3e2628144951b0b143cc4a8b858a320a3ccc79906192a167348faf08223eca541c6af09c92a0608b902294fb1c3449f86ee94ef0d5c5554a738742292a4c1cb09044e2dca49dc93b256e260a538c587187929be1898a6b82261bba534c0c501860dea47fc8ff1fc5295e3878d5c94a7045c0184a4b85920b2c018493f859e24fa4cec5510a8e1bba49fc2d1006124ee1ac835b133924d62c185871705245e2f18bf89227401c83e8be092233f847ee8f6f1f863f5473b8fe91e760a0432f8193003923fe7f287331f8122ae387851105a21bba423c09f11bd2096459870f102b1bb418747ff86ae0d64558472d863e25fa37ec57f1c151b3665289b68b632bfc1ad8ac08af704ec49d44fb8e1213ea28ac5d30fb9144e085810d0ddd13ee168830e8907176443544618b9a100a1e2c7191f9506062698180857b144c29a41838bf604ec2b34181876e15ec7fe416786d21ffa0a8c5d30e55029e0a88581014d05465ec85771711029e2b88b948043008c0dd802080bf295c39b8a528043054402f8569014e0b340b380211605059e090815196e2059c02f80a708c2189c0a8870f169e2c0c54581e7177e20f439686cc82a32c0c02f8151122105a648b891282a3017c05382cd0046174c38f88250de21c240c18ca306e605a42758ddf0302177430584c1092e0ed41e285150dde188c31d883521421bc40c18151169e0af437e88ff0ae22d5a15ec745112e0af42d844618ad20b5615d8b02837322ac2c085711725029e0538b02836711fc39540a7814e059e8728a7d0e8a2942053c023108e017c0d9893f0ad2008c2e9871f0fba059c49a86ed05a60b5408f84cf0792122c8338621014e182a0b3c0230ba6141c0b384610372120c2674225935e13ea0d9c847036624fc01141b3908e017c5b88b4f1222008c2e984eb0b26377c37087050366177440a882502a2060430580d909820df424b8349076a089454581e715d620d441e90a10d1e) (q (ReplayFast.packedGroup 6 0x3e560d18fba9e67085c0f14edf820e04fa749c3fb0e1614142ae4c658d36325a631c4bd02c1317e7998a3498bb3a4c8004c598e3a141c02787de98af342427a86209867075c32388c8928f30cc0ab894697a73e5476882491f512e0e5c18c590d56317a5c1c6a30d4e315a5c0cc5d18ca1a84631413d8f3204f237ec5890af2160c5c045fd8dfa17f45c1857717a53aa62ea84ce811701440454ea79dbe3a9c7544f339e66188284ac62d207d423607c81c4a117158c083851ca11304d43c4508786220c4c1498f52a10b0ca4418507d8c9a1a1283dc32d20e30ba437084caa0df1b9429187dc835b1414267805107c200b41d383a3074215742b181ad21e204f435c800b19252a7e1628a9ea0db1cd4515505d8e7a3c5639b8a2c9de71c4476c4d55888213c231bd0610c6e426c00c812494e713046aa406380c629ca0d4c16f02ea06a42014d759d1211cc74349d191ee3c521dccd750772274276fc0851d4e3b7c1268ef299b3038c01a8cd91a5d415601a803b007a3902827c3ab0801271600c802b024d203e062880e87730ee46ba83b71389411608e81170c2140d602887eea0630b9c11a4d759aea0ee2756c49f0b964af424b4b4d86a60d6c5a64e09896e1192257c4ad095d336e7b084a519b51f661138eac8d27043470445ff8972157a19ec6930fb20cf2176c2c505da17fa6b6cd6d165d40a644e81f71f3905c608481709e9301247a45027821206740b8501f81da028e02480a28f130c6c0a787890d6940361d58404a017173c76c50078dee292c55486ee95871ffc5614fa7922e312a7d2c6d10db6410a733ce671f4e106c7d24ffd8056005c10043b1876211aa1e2c3c51ff940160278c1a9f8b1a6c1364105858a0c9c1c88105061d35561d192bc97af35545eb85830b0e2f4a7e1c4b7090232ea58ac08309822c525ebcd55180235542bf8bd69f83177c60a4fbd983a3c9c6194b57859a2d5a7ddd0770c113ee636f86ed0621333e3798cce9f67035410e4fb184ee1e72749c93508363a4a7d7c07504e2092486f4f878d3613d2030c0611f0d2cd613c8b349f5714145b54f9d8d32136a423c1af0c111e5607880a08f231a6c423476f8dd61b74187418d85d2042c024818d014617540934485894e066c3a44161852e44f2067c4851ffd001625380e308e616b40b087950f22033c3b78455000a02427c4c4970d36420c2e5849e9f0f07445624b0b8cae0fd2559c3a108011d4e3348b0a8d4b12dc7c3435580f2015401b8247039a01a43af87650ea61f0c5599245054a0a8c1aa86a50e910a9613882a49f0f10dc7bac47b09e93d8620a8be49eab0a1415c46158c721a120f5c1cb006e2f940f586150ec9083e1078c23806e308a7a9d0ab04390a9612382a48f6f129420687b6958f03ec25e8ac695930e845644f4389ea174427c4b2389922c8a775c4c11e853b8695e84670b9614d233bc6730cee1bba760c2cf208a41623f8c40d0fe13aae0ef82429d3b19c410e4ac788822b1a745c0e7015901ce0d580729a33128c1cb84568427152459141378426440409b47d38d8e1f4a535c11114d5308e87f8068842343fc1084ac58f522b125f2c0e700d12cee023904c8b6f13042db4b3580f23462354c6a90acd2bce33e869919d52b2621384c6926b24d474584151ff924d620684111d39244e489858912692ade1748a49809e049a49bc93717ca2cd42808c22947b2b2459d835315e528ee564835906ae2ada518c54d0a8a1bba517ca2f146228f41ad8a50945f28bc51d835314913a9e753824b048e3aaa753cea704923b8275ac93f127139b609d8e5d8e1e15822d7c5030b5d396e621857f17d93936644804d192132ce37986f703a2080a4f0c05307c915ce37886f70ae51b3637886f7066e1b346594573866e1b346d2404d809a1bcc37a83a31dd515ae378856b13c215bc506456b8de21bd42b5857313d138fe37886f7066e1b346404e25869e069c1a44b59822a05ba5a9c21d062d2c9607b805c94ef0d6453b4b2195ae2c841a98b5295b72c9456d835316b125ae4b590311361385e282903e845b0d5c1164e158d2e3852463c227010601f4040807f011a3b0475a844f02ae231a70ac5d507aa2dca594c3d316dd2b2e39f887c91630c8419188a48d23005401382028b5f113c34885ae8fe71a6c80f4787806a1e1a380c5030e011dee34b8b3907a22dca1fbce1507ee384c1238e1687ef09241258e3e845b01f40408b288457171c272416595963892098ce4d0d1a396a045c52b07c502260c88101073212ac29d85ad11621dec1fb87f3224637b40b2816108aa08ac1168089011604c249ec08100fe24f243ac88b10de089c43a4e159c2a38f41268e5c9c47388c736824d1c953d3e1f388370935374e34c83db1ba53d3613580ef81de028a032c0f300c93d1e37986f10d152d260bc8ed291fb1b640138081002a01f45a488fd19153d0e2dd904e9e83039c0728d92841f072c10749e393c61bd44ab49e38de61bd44f14f179b5e0efc6d349e18dea2782789d0f70c751646393859101b52f663788ed890db1cdc5ec47f98ff2072c139886c9df30a041398d9c9ddb072c139820c8fd3446c3f44eeb890a0f92773c48d119d3b4e0718be108e63362763c6f30dea1eb22c8c5f90b21082607482089d8b1c3418b4ec39e020fec34543ad8dea) (ReplayFast.packedGroup 6 0xc8438d50f58186031c30350ef8dea1c7428386eea1db340410350eb9afa00c21b9c6f5108a29f21b8c37106e6036a484c01b1211438609190e0a1d3099c0258268a1cf1ba43398566a1cb12e482750e3821205d26fdc2cd06ce37ec7bd4c53956e271409c8c529f2717d47c950e1823600c2866c275090940fe08383129f4b29bc5524e6d8d2640fa62fc50f0d292e360848126969b068486681c0957f14142e78abe95f7162c7d24abf8b16317a2f0cb8b0bc217945c64a778ba243421a9c353157e0d4c5a68afa86a739b41a98a77159d012e0258202a1bf077c12050dd9bf20c5a2d9c3ab0f090d06227850302ae0d042d9476b82e21daa86dcea702920fda3a6c1570e99436618e8984a1af141434a4ecb8dda28d2764c66b0cc63aea45fc5ad117d387647b8cff028e35d686b84719aea11cc2388ec89aeb3f2423b8eca99ff35d467f847108ee387286bcecd1fb611d47e550c195fe430452a50d5938e1cf44e450d38572099284fc6e90dda427a61dc24d12a522364468c3a96b322345ac4a93911a2a4a629c88d18a5229e44688a69cd722347354eb5911a3ad284bc88d212d318e4468c62a05322348144b15911a2c52349c88d0d25184644686108d2b223434a5045911a4112803c88d200d0bb644682eca04b22348a64ac5911a2b120b0c88d02c11646446859094fb223453e489d911a22726f2c88d1bc9382e4468e0a98432234610451b911a146a63fc88d18fd2f064468bc097f322345fc4167911a059a584c88d16111186446846095b3223456c4a81911a2a0254fc88d153d3bc64468ef09497223452544ed911a13b249fc88d127d2a264468a889be322346f85003911a400a6b2c88d1ac9239644688e49ba322346e84909911a242258bc88d162d2b364468acc91db2234476439f911a0e7a3f5c88d0fd5408e4469022a027223481240db911a036a808c88d202500c64468030908b2234808483f908a20fa868c69b167900866328020867b089c19e49278e862e3242ac69b0fb90cfe0ab8855124e0cfa127c24f177d20f634d809f04d5093e127883c9b7f1cf45d74b93805636fa538ca71172543260ce817f037d431617f81d8a17f0f2475450bb9a0a061c0928129021a42ba3c0c03b0496073404792310f0142e629d87f094a7223408e8a529eab03e47aa50b581fa4b8a535ca6b027d35d66ba8e18a16710447bf42dd8c560b72856c1f704d942ae34b90a98ba22cf2852c59d214d05f641d808d0d8a05f2851c1bb0249409e1fb8aff02923a9a232c5a908c93f1634c83ac9e97027c7e24f458d0a3c8e38284ca9b53173c6d44eb98b9e188211dc6ef068e08ea147c28f1d11373e06c837e98771bd428985251cd52a662398756952f1cd461d4a9380fe373a38dca9715262a62104c4a9041101be05f806e849f1c6c12747e988ee00f420683950f6e1fa41e04b578b762d5c1a490ba9d5f032449e837a87eb12cc1fa4d198d1a3462629c70f0ac633cc37286ed114d2a6e251847309ba48dc04949b7872a26da453ca9b114d313e6298737189d27463508a26936f016c259919092cb11b42ed48f791ee274475784771e450a7e5148965053e26da6dbc1a30c41312e29581288463073c13c82308b5716ac150830e9187130c23347f18fe2230c42e4b59810236da1a2c1a7068a2d62600c41517f92fce06180d709f12a867a28eb904923d2a549caa10bca2a4a5cac5e10bbe2e5257cd02720a1252657c897e928b252439b89448fa712a43e9457f97e615fc6254b8381fa13e2538c53114e215d45cf48c583ce23125c0cb83170122fe45f91a117c12e4e5388b930b0a3002849c02d25bd1ff604f869b120110862b690930ffa1082850c0c701ae06fa84fd04f0cf1142e2858124a13b2dac37489289f57163c7d5509b865e170a736ca77162132f600a8cbc8bf717ec7365099852e0dea82cc12915fa0492813ca8f19e5407e7dc829312693ad6065893f1d693fde02986510f65025603b85ad095a025275ac70f22563ad27d2c5051469342668481be9eeb19944164ee78dd6421a5f7cc470afe2fba18fc2fd0ac50566070815884ff26d418f897a84f709fc13d8f5e9d131b8436c86e70dda3aaa742c11100e5239e45088e6835306a42724c35922e30d2631c0fb18c536160cd8d849c2f1bd470b4ddf8e3e377a411c1a3104508a62548228804318e401042258b2e0892000c193000122fe25588be9a3311c468c4de38ba23e923f8c4a50fe1362634d8132842713141094207a242081a6b1c0351ac52f8e2998be29a0b061c80f4b9b82fe409a57ec5051b1103c60788ee6921300a44844aeb9a0a1a2a24cc70f09311186286846094df0b4453741858952061237dc7051bc50ade37d82b695571c7c57e4a8b8dee2a2a458c71d15d51bf638f8aaa8b9b22c42e641838e1e060a0dcc6fd03712136317884c972f0b3c82c4b8b97162e6c2f18b969ac311346b0849a919f03b44674e6b809e4292724c125025201444d24e21896e3dd2686c0e11a193616141928098bb39647248e210f4239aa148c291110924d636f8d848cab066c39986548833106449a84170826103c744441998ba3a1420e84191d213a167fb841f1d09317662e8ff8802300447e95097823e0464308501d8b1e06b42e1500180461a6c80e4fbb8bae2dba7d4c59b135d)))) (q (q (ReplayFast.packedGroup 6 0x53e0a78135132d0346068832d14520cb43a18a0c81a32e9c76c85fd0b3e132c83887050d6e03445d58fe8974f3b642fe859f099641c438286b701a23fa45d1cba917692dc62698bcc967f107420b8fd10f8e3f623d9c0530f652bde5ff8c490bca3ef257acf271f823ef2577ccdd081a39ba504c7391769279606c91da8d8735c4183417393ce285481989f082cf2dc40b381728ce70ba402790468c5319cc189416782ce1b4a2f5c5e31f2a3faa0b3ca23065a19fc2ca86290ad241ec34084cb0dbe1b6c02790a70d8642bc08d85eb0aea28242e78a35167a0f1c21b869d1b6e07bc0de915b20ce059c36046c393ca15c42f54629865a165433f86290d86429c3d586b71e0a3fa457786a715ee04d46094aef95de04d46044629865a16542cd859d00e218a46208af5181e2fac6628c608c53167431449419cee10447ea490d9b9e13e20b9cb71167e2e8c4868941175e16042bb858517da30446218ba705c605cc39086950d112e9e4868afb0d1619448be4ba38ad20cb4853907b165a132c0b487ab0db61c1421086850996048c38286df165a193c32881f716d601946ed84f101522dee83b84071976106470e8b7a967f2dc403d86d282e7173c37b8c971bb62cf459f8c2d02e52e3e327864d1d960ba23a7c9430d1501ee3a7807a8d870cb48538b2d0f562bd43618c0e96cf193c342407b80f6310439c8c60968341dc6fa4b0d8ca22dac03284f11619250e2958cc690cb1bdc38f82c708a2191c5ea474f80f618a231dccc703ee45ba314c74316cd01ee1968c7b00f641ec6d984cb0e0a1adc7f4842101a218565d38bb088430cb426587050dbe173c51a907d167903460278127005a10147ea915d0d0a39dc3288d2480f7288c2cc89e500f60cb463d80d10b321854210861b0c2e330c0da839d199e2cf45c6864f025a0ba437689428bd71cdc6094421979230145d18c4d09aa0edc21040d1865a17443428697167a1adc0b980d11b7501ee2cc89e50cf6284c196867b0b3221941ee8c7b00e21eac816874f205a19ec2cc83dd18f6187c30b8cc3078a3f3c73784a701ce01ec5dc84d5171d01ee0cc8657212214ec40b8fc70d5a113433886690c763f247b38fd10c5201ec14085ea90cb1744196867b0b32185c66181b5073a434452486ed058e21944a1c5350e6e250c5a08501185d01c619686f718360b143848ab700e227140868107073a43ec18986ef233f199c54e519d8b9e167428287070a7a109c8454cc98e3a33228cdc89d127e324a541c50715060e8c2724a7d957a184453e5199810201f413551958b922ca2664c6990de633228c9c71d199130f6020886304d913f661e844885a7189c31d84fd0bcd08de169823723230d3c7128170a31b1a5c6754a838a0e2a0c40951878b9e2ca28a9ce15213a454c5b5518587a644228c0ca4b05d145fe3168e16a2fb44e4174517b87fa45de2d3851ca2eb169c8a24f559e963d5441e4e1184d638441364b8d938a0b1c228904903f62e328b9c11f02322272897cce115b21e42626cc4d07d62e8a896c9291c2a44b2884c11b024640a25fcc0d917f1439e316910898731b7487340218bb2008254bca971871208e292912e868703ec411428f86860a3a742c3091d0945c60c48529025102f6390826d017a09aa6f2c71f1bc912660168498a03b1c1c80e4faf81c23eba176c6f705d92ade1628ab686ab09c41aa47d384ee1f4a044c07b01112fe60668bf882cf24f40b34c598dea316266dc41519b533662398cd89adb14346b64005832a0012705c07d1c1533c62608cf080070a040015029918240a216ec6ff05b92a065409142a2df01443fd516d8dbe427a8b0c70b0dd64584525516b8dd61b8437683b325c219e28b4c7a900a20f928b3c4bd09e9146637b81230a310f7e37787a90a4a0f7a8b2d15b18d91a5637b850515fa046c34a4d0d80ea34328b1c93d058e046c86b4eaf81963aba84cd0990cf145861fe8678a2bf1bdc0318694a0071bdc49e900294e7420c5398566a28f00b41fe9146a2b70f1c8705159899e455628490e09fbf4a9c97d8fdea2a7046c284902282d705ac4d3431d863a265a749c58d1d2545460848e48a29b058c6414a3d879e127a51dca3b147945262b084250acd247e48f8961011a27523b5c451058e1daa0d3c1a702592946282908a9307260c52851478a1e14728a2c6ed059614728a1c2e9023a292a32ac4b50ca929261748ffd149144fe06a823d06d6372a55fc5f5157d44368868266a27b01941ce513b81da09a21a0c2c306812d1634d8842928f251c5a25139879a0b2487050d78dea435a099c6970265207e06a836b103d44d61038d94a2671cec5b45123858a07cc0fd9122a24f2cac893511d8a26049a79ac51114ad2f7e1e6911c8b0f089c0ab8f348b07160c2c38bdea26345bc4b1512f821a2d72836c73d20d942b634c90aca25b18bc31890e0a257153c49c5127843a0a1c1335123908a2ae288fce1d1375447631683db06e54466103800aa22f03ec27b45fb8a0a162c2fd5111a1da002a887cc3d092d295e3878a56a21b3ddc134510ba04618bc54f51098c5e2be2882c13f0621440e1e38ef0a203171c39549b1864626c287fc02f003608026cccbc30619108e2c6850516de108c6cc50fb858a0c9c18841a98352042427250f9986243de76f83128e37) (q (ReplayFast.packedGroup 6 0x3a5c0448e9a938f106c4cfc1470eb9262e75081471e55262635189da92b31bdc8658667196a144c55b494780e20c640a187050996167c4a3828b01f2186c97088191a02097c59e494786321c14265859f0cf60e3430d8937167a097c4a0c2e5149124de38286e30dce002c339844d21f6492478844dd89ba1cdc3a18ba0829739442068e52828701c418c86f70d0a19440fb864f03f6050c915838d01f2206415a80d501b2070420384d10576132c3d586db205e052a268c61f0c361cac38e81c70015050e18c8b8d0dee0e4426881430142132c36d86b7169a2794817840702971064484814b029a051c796414b9d46052c71940a18b3e06f430d80a1040e1caa498c931083610547be4931a1663e0a495ce191c3e103470d4927938e1cdc4e5490997562e8a098c1311ca923fe7308e8f0d1a3a1a177c14711f61d72117c319045e0bbc20689311c550bbe3ae82ef1cf908be6e48e371cae08bc74048fb8836104478f48e7840e0e4245dcb4d072121b67508e990d1a398a419c5cf0d160f543268b3d1bb63ffc419485b864e24f43eb42dd94ce0b7451c484381fa216a41fc07100ce17aa419c38b00150de61bc904e903f10bc1f6840d081100460088aef19ca39d2403cfe51fb61a347c746f98df239d42098e708df3105c68e45eb9e2a28a2210c3d509e1053e34b884280cf0cb40338569057641ec26587ab0dbe1b6c38284210d6e457406885eb1756053a068d15d0d0a19445b584f1083241dc2034067865a034403386f909961c1435b8fe9175617aa37cc0d109ba1d3437c89268e9b1af495381c08df30344196880722ba0e74382876b0dee1be41c890771f2a03e40e080c901aa067c0ce83bb21f6204c40d909f1e223aac2268d3b0bc22e2c4958ba1159e1d3458846f9865a1be4403c32d0d6e17ac5d58927065a201c1c890771f2a03e42038feb03823f640cf853b1e11201e26888068bd72e745da8b91175217aa403c32d0f563c2483b8f951fd6101c29d8fd889bb28245ce40d1865a16646d9842080cf0cb437b806720f6132c36f8b0d2079019e19680d109ba1c148ae839d00ce201c1c890771f2a03e45c181c101920354953819f07760ad487d881b1e22113446e85291092434470e8bb71776136447f4067865a1374382915d073a1dac37b8807072241dc7ca80f91706070406480d5254e067c0ce83bb056a43ec40d909f1e223aac22688dd1a76019c09a85291092434470e8ad30bc62b4240dd2490b8a32ac1744807865a137437cc70522ba0e743b5867b0d421be45a6476b8dee1daa37cc6f718364014162836f12123b7c18981ef0a42046c76490670802199c18346b38e862ba226ec32d09ba0e4407c81c101aa147c15a44dd865a1374227c4d11699034635980d1089d1ace196839120ee3e5407c8b8303820174953819d1b02204c3598f3d1cf23f8c4a3841508363f5c46e8b3681a30cb437b80d10e0a45741ce86f90ed724f416383bb17a91be6382832d0cf61a8437b8b4d18364014162836d06de24240f7811b1d92419c87082430c12020c4738d3a8d672bd457b46a1865a1a845a68451103e31643b546a198360b141b790f881a30cb4068851f92861a12068c4d1065a034426ec71f08a214a45b387dc89a30cb460d82c50e120db41b7845b21ed113e5ff87391829034615087ab13ca101c06843bb8c6618d487040d1877604d477a8eff07d603421ddcabb15e228dc1f582271f1903468c18a7880e301c42b481b905760cb43d584cb0e0a029c35b915d01a22ea40a7cf09029239ea068c0d1167e39ea068c6a317ce1aac2b68c0a80e30344038905d029d0d3e55b870d0a250b7609a8f2513b2113c50042c392823f320a7c0d1145201c6161814f11f60cb40a782c3069e19ec8ae83bb073a13fc03882c709ba2922038c071029e0b0c16e832d00e21eac0a782c3069e19ec382915d077613fc1ce81351c4e134426eca770e6e2dfc80d8ba489a3015419684cb00e2183437b8a490dda0b2c0de81b50c36187c30b90df17ee1f747818f071dea3b7434e84a701ce065403c846f09ba20243a4826f04e20dfc15a800d11750eee39b8b88869f0b0c0a7832d00e21eac35b8bab1e120b7409a88fa85bb1cdc56742c3865a0b0c382867b099645741ce82dd058e1144524804f024e04241a7833d84b2186c59e42dd865a01c40a7851f05861c1433d84cb0f560b7439b83bb180d0b768ae839d09fe0b7453b86a1026a20cc37c42dd89fe292437682cb0c36185c5fb853510661cdc49b40678cae389c77a8edd1e063c1c03384d1082a065459a8eff0ce23ba2161c14f0a3e0cb403886b70d0a18ec5c681bd00ba0e7485582dd13160b0c1a88391056a036440389f50d460d6c7f284d516250b7619e813505b9147e19680710f56147c382867b099645741ce881b14ee292416386b290371a844c4813513b91ace3d58a490dda0b2c30d861717ee14d44ee86b3026a1cdc56b46b39e0e27ac2f289de8a3f1a14359863b171a147c43646f98e6e2bb228fc1350a3d1ace35b8ba716ee3c2219ecdc510d10b0e4cf82c313de0cf44ac42dd90d2205c35982dd13251a861ee83b91df9147e56a8aaf14660b7441f87d8867b18ac350833c829f053c4f843bb8776147c523414f80e2279c434881b0df2053a038c071214d2e9e35b8be71e11) (ReplayFast.packedGroup 6 0x5a606c80c713ca321a0a1c0710da6050c03d807102d210cc37b832d09961c1481e804f024e07dc3278651171a00b459e902f080a171c20c82bc828701c40a1807b01421a2c32881fb024e00b416e414380f601c437b832d0996214436f8705207a013c09381090c76193c328802d20ee2d047ca914b1dc23ab42368b7a814336fc5d6407b80e2168c2cf832d10a202848b782e908a21bb437387fb0036012403d8685028605cc485407b867a02842d1832d0ff6006c17486eb1836167c03d8391037a206c1b5433d8b460cb405087fb0092006c17486e70dda11448b789c510a201c42cf8a7716f205ce39486170c3e217c29a846b0c1501ee05085a3065a1fec00d82e90dc21bac37386ed08a2306c2b4807100f61bdc3a58172857b2e644978b850a022c3a050c2bd0b460cb42cf86f7067a07ec32780a1072206f491582b501b21342050c6f7071a028219ec5a3065a214415e8715067a07842cf8a490d0a1bac164820100360da41c881bd06d70ad440c80d90df50da616386eb0dce1bb42d186f70bc205ca19ec32d200a0b141898311138a080433d8a9c857b07d42d1832d0c76167c37b87150d0a17a40f0833d057a0f741f187b30ba231941d385e10cf10cf62d1832d0b3e1bdc1c8861b2456097c39584d1126e130c10242bd8b460cb431d87150d0a17a40fa859f057a1c7c163836b06d2049c084833d1ab10af62cf861f0c2e186c2d1832d00e218ec38a86850bd207840fa88510dee049c15e802d0bc2279437d92bd0dc629dc3d2860b9c3a27522f4c851058a0224188866b071a25621a0c5e907c508be24f8cba83c34924865839080e3457403841b9805a006c093407180e2078438885a3037210cc1a090ab0c1608bc34489c512220b1c3cb8af320920424093801b037a32dc11e80d909ea1004272491180e21c440dc822f03c2168c21983412156182c344862d138a244412087110372168c1c78e2915fe42da488cf9d0d32233c5bc460b85ce08ba272c41921a90d3e336904e86833bcc038422f80e2078438886890c5a27142d181b908661bdc31d834f171a090411782e90ff6251c37686e10596006c028804919d6463439483411b6e06f45fb86210d5e1394305839113ca10043614341938e2bfc16e8952845f01c40f0863b171a1c44344862d0b4606e4219834f0c9e08bc8558b3d0b8e0d02117c22f12220e424ddc0c51375244603881e10c762e3438886890c5a168c0dc8433069e2d32117c07103c207ec32786510c762e3438886890c5a168c0dc8433069e1bdc40d822f138e42ac59e85c7071a03e40da82b5103204b406c8cbb122219b488e49118832436448849bb81aa07021a0cccd0e7a44c44f889ff124226a41a089d690a31eac162867286df12e45c142dda0ee2d04200841881130b14386830f06de0b1438690f680e34574044868b0d1201c418c86f710a20ba441884510dda1b9c37082cb128e1fec2d181b90c761eac00d80510092437c485918d0e5226ec3108bf71b6e1abc0de822b0c162bfc16e460b856a036430549bb8ff6012402881b90b4626ec4e3c0f913834a540e049bb95fe29545318a750302297a4a3c2e90dc21b9c376862d0dee1fec31d8015003601443f1918d10860e44631830690a30224344868b0c5a01c418c86f70ca207dc32781fb128e168c0dc8b8d08660d3c4dd839113ca21424ddd02f1681267e336898b8756419c827494781121a2c0fb81fb0ca208bc76c86f7037a0ad406c88518b4606e421986890d1618b4093802d0a26435483a8418869f1bdc1a7422f8d1607dc428884301b22e0c85585a3037210ca044d15d0111050e85586848113022411786850d6e050a492ca4114b624942808a58828718e41c0807106320ba41648831043e41ec2b486e10dce1bb422886f705ae262c1c8884910be2f0c07c863b0b3e1fec15382b521be42ac30f861b0036014429a80d9080a4af40a1894710da04c467f88ff041626ec2068e7e82870c6433189c71c3a051c6e4814312aa092c758498b80e20c64174883120f61b9c37684511d0a0d14147863b0b3e1fec855801b00a2012448587290c3e0e3430b853513ca4af44c483f719fe25524c4c3191c3a051c7538954928f390c7258e131c76391c720865f0fd125067228e4b0d1a38f21d8ce431c8e1034720422f811241ec2b4838100e20c6417482c90dda1144418867b0b3e1eac3fd805100920ec433586691aba1d2c1c8861f0c36185c42f828b25c214d424b8663092e250467f822f130d052e0a58e5692830ee44cf474b8632114441885e1852e47ba1d8c07106321fec0248051003620c483d859f05d20b2437586e10dce1bb422886f702e60e4430f86170b8a19e437d844d01b23a241d885e08cc726144e589bf13821d2c4dd45e1892e0ee447f43b186321fec0288049092e20c43d583b91c3a051c4ed8f1b1e161ccc78e41739d7e05ca12cc5e117162e545d04143828e3b8a044c07106321bdc0a187050cf6251c1c8894103ea0224331866b052e2f0c09391cb0a2502260388143128e07d418c870507222564265859f0c2e186c30f85690cf60b945e18127062600b4044871f0dc605ce4f286fa811307d4093802d07c60af40848bc30cae1bdc59e851314ee1e9412c86650762249c0b983191c3a26244c589c7125639947198e391d4a))) (q (ReplayFast.packedGroup 6 0x135c327851f83121f7226bc47f065a3d1222ccf2908b238c20a8c6f702a23b62268ce771fc23d447c88ecf1ede092c0f5447f80ce06ec76c4463a09e262c06c823f03c51176278845d1be90f0e5d98b7d09ae2e7a10dc9bb04350dfe1639049227e05c2192c1e316b219e20bac32d1065019e836806682cb39fc2068e8080cf019c18c883e80cf457403340ef834a0c32038c6f90e9501ae07c881880cf01ac60d807101de034417481652272019c2e786e7167a0b2487083c90d3905960358c1b00ce05940da839108a201c417486ed146a185c077859906fe09bc345912d10be204c4f28cbb0bc218e48a582c90482187c19287ab05ae05d4836883e82eb04c418e8a2882cb03bc033806b183611440de82b501b201c417486ed146a185c42f88130b321a2c8968cbb0dce212430f87ab02ca28a439a8e1d179d0596077806700d6306c22881bd056a036403882e90dda28d430b885f10261664345912d197618e4145826f0dce2124192861f059209043d582d702621cf441f41318c1605d44a088ff02ca04c401f82f10be105d639e8174864b01ac17486ed0dce1b8460d86f710363afc1c841ed89a2393a0bac14711ee24cc58e8a5f177a089c0ab8eda82e743644e441678eba23ec0b340a98ca217b2035c0ef00e201ac05480d10a3e01c4035852b0dee40f2054c06b0ca201c4035852b05761a2a035c07100ce01ac05440d1927a322a054ca350dbe132c2e786e51a6e2cf2044d0c3139a0e42035c07100ce166407785cf2296046c37b861f01121eac6a081f30c9e078464b8b3d1bb62b746458175120e0d741f6842f06c20d8c0358385070e438430b9157007a038c231810104f2073c1c9911481131a2c31c864f0d122cf432b808907da10bc1b087e90ce21022050ce1d130d019e03880a105d20b240778c1b08a2322c87086e700ce44e429683c90f91019e05082e90dda01c4033907b099e1ca4675406781420ba437686eb00e20b2409180ef1836114464590e10b4a1bdc37385290e5603440338711072609043d5851707020b5c83b81730d3a02a431c867b080e087c0f6805f138e3a9c0a383f683db01ec17783b11256072c82a81ed0f3e1e8c2f9865d064a0bc43ae8e2f08ee0f0a0b9c0a105d21bb43758071059203bc60d84511916438437b86e70a521cac0688173089f11341d9d14b092d05ce05080710b4a44b434282e90592306c37686eb0dee1b9c370874d0f65059e3ad8e2a81a313c46fa847f09720eca050c0d101421a22068c167014201c426586df01a2249a0b3c0710a56059c050807101de169483b84071bea05ca0c6c93d0d8105ce0fd81f320ee1c54327864710ca376c0b9844f072105ce9158b7521c221141d98c271975059e34280a182ce0284328889e8143059c077818d113e07cc03881230cc602a4172811b134a3c8c37b8b4102e60224050844d2232267a331cea91c2a21120b9c62d134a1bdc338866f083229c421986ef108a24f470a8172831b059c79180ef00e22dd40c6868b0a3f07cc176c3cd21c106360b3807101de3c8c9158123031a2694421868b03e60b9408d86f705da022428f80a1883229c433180a08a3f1134680899e85db07cc92482871d3a0ad420c80bf14e210cc891418d934a1754754850919f224020b3c0ef00e21694382867b02ce1a841c84167938e03be03882ed01de147c83d868881df01c417682e90dce03bc2e78ccf0e9e059a077c07105da0ba40c686990d36059c07783911a0a0a3c1324167a0f61a2a077c2ed05d20b2460d80710b8a0ab429580ef010611348b590e081df0bb4038852b031a048c34d80ef183613c43d5886680cf1c44038806702cd219e70e89cf0e72276a0c6c2e905921b8437386ed08a21bdc5bc818d04ce26ec755418d85d2048c37586e7055e03bc0c689290ed7215434542ed85da07dc342461592121852176c07105da1dac0fa81ef010643841d18845146a1d3e2cc874e8ed70bb403881ef010643841d1876b2456219a3b5c07103de07d404190e10746211445b876b0e420e440d0872911b122de4d28ea920ee32ea433c2af04be07bc04181f70dee438443384f1207a112c2d285290fba376c22983ed085e41e420682590871219e2ea8e0485db07dc03882ed1a82227a176c1f7113e219c46388b70d3601c439081f503ee316c0f78cbd108a0bb40f083e107420eec2d2874d1e2122de0f780710dee22dc51f8391224a01f446783c921c1231e43381f700e2231c39087290722068446c88db1b361a2a46dcd4100e123660fa81ef0dee070405f83bb108a0b9426786ef0e0a1692463c86703de01c437b88c70b9e28fc1c88c970dca44940768ab1146a443430f8494918f219c45bc1ef0ed607dc44fcf230d151dae03885a50e0a0e444dd9077034223b413491250ed62ac2433c07104be07dc34587050996340429487dc907f20fc0b3414d829a3dbc0a48ee8829b05340a38eee90a33a2c05680df1d991ece78883070b8a0e423a5cfd51a4239da2f4d06d0bd513467b484151ed90dae7468d4d1d290da6028911c868301441f1433da0ee2a4c756846712c90b765c38fb68297052c72c42bd809e41943778e6b0c5e08020b9c8db11ae22dc44f8867118e23620a5cf8108363e120a1c651068101c68ae807080f724c40a5407180e201ec0a1907b0da5) (q (ReplayFast.packedGroup 6 0xc9c59c417382e6306c23f806702e6401460d806b02661c3c16286f7067a0b2c33982f322390cf637b85050236419415e8e1504010c9e04180bf019a3d0c24b42cb858a29220fdc0ed092d05ce344806b02e60b2c040807d127a322c6d181fa8597019c165806b067a013c172868b064b1bdc272417380d605cc165836f09a60c941f383272456013c268849689a7005403e8083127a322c24b88c10f5913461d087ad028a07dc98043278266019c17486ed0dc20c9a192c2cb02e601ac09980670dee1c2c1ff8b83067a48ac02782e5064a07dc3f78f88864b0b94385832514910cf609982e900c64634345432585ca1bdc80982bd0dde041c179c5a721cd0bc69808b8285970bc4165868885e324f464588c10d150b2e033817302660bc4174804f138a0b2a178c0670e1645d2165c70b0d26169c84541fb927a07ec645417380d61a24033855f02e507ee34d8b3882e744b4345406b8266019c37b806b18364014162870f02e6170c88e86730626199c044417380ce01ac38782c5200a04cc37b8173075607ec1658a8f0b4e447433990508597019c099806b200a05cc0fd870f04370b1437b911d0ce618a20fdc2c51926046c426868a82e71a24033806b200a04cc0b982c509a905ce0938025064901ae09980670dee05cc38385c300d6086c165868503f6191c88e42cb80ce2cb42a485450b8613c437b867b0b7a0ff41ee82c713762d341c8922b138e03e412f833d0fb9086e03381330b8611443fd801b20ee051433d86711176019c09985c322de2cb42b4838105ae0e3449381678e2213c41dc82f51fde0f147ac820b1efd01ae0b980670266170c278821b03c201ac1c89077137606844bc88ed009e1e5c093802d08ce447c050c01100f6059c17880a080d7078403387070b861bdc035863b055a0abc12f81f507ba1a143ee85db0a1a0b2c3098566859720ac339916b149501ae03387070b861bdc5ba806b0d0a07ec80986470c9e194437787dd0596292c2ed8b550b6a0bcc2b3406b83c21c1c2e1867b14921bac0358678843704cc0b980670b8613c41c082d708a227143fd916f0036012410d84d10d0a331c83b824108ce134c4bc911f03d3004403d816703d20bc44a644d38266019c2e1916f0d0a331c4e344d185d21bac37685c3138a114438386f70f6622ec17482cb0dda1c1c1458fde867f0bdc2b343278b4e1fec00d8a8f028a134c2b041738d120c9c03386f70d1618b40b9804f05ca07cc0fb8b751cd905ce37b80670e160c9c09982e90dda0034345833f0592114431c84f10b4e244c3fd863b228a006c024930115ce131c233865d02e6134232ec2f5201e3b5c7cf90090d1a247a19fc33f0d1117fe0359160867f0c9c033812322c60cfc2afc2e509ab45fc345433f82661a2c17482c900ce0cfc1fe90e11182322a19fc2e90dd6046c033870b1036141428e8679128601aa193c68900ce1c2c19381330dee169c48987970d16331c31680d10a264474809804f00921474377845119d63cc43948391051e35b41a88aff067d0c9e83b88b5064e0b2408d813300ce1bdc87086890dd61b8428283fd0a3a14ac5aa839119761b0c1a28812864f04cc174832708ff07dc34543278236048c03380d121ae1a22192c2c50dee169c629414b8e16184433c406380a2018a099c1330376052c099832d05ba04842d342dd8242244c219414b829604cc67b847e82970e3c0a54181897613d20a5c14b08fe04cc42d832d00ce048481b908f0dee0474171889d0301052e099847f0242216c196832700ce1bdc08b811d05ce0b8c44e90290d1213540dd868902f20e042d3891309e206c40db82f3030e0c9433890d518ba052c17a82dd1dae1e847ae43258d121c2c20c855f064a07648604133871e04ca2f9c6cf005a11aa2f6c52b0f2d0036143800c8b7b199451845a58e16049c349911d020e19942b345538e1641fc84541658aa60594208841b1fe5154e7f78e7d082a3fb2272c1f309ab18b4736413385ce04ca0c0ce6d0d1105d625884a71d2104ce03386f7030211fc0ba85d121561a5c8968133192e1b9436d86e3138a136c1ec8127020e29cc005837f9562377a14cc3ff053105d623f832d030205d4344862d00ce1c2c2c589c507021bdc16b82e30f2e136c57987210dde4474518850d00920dfc120861f21aa29fc0f4c3f709aa106c20a8fad1f3207a47ab44d587ee2a146e481e915410cfe4ad89571236253419f894e82eb0604033832708fe05d419686890c5a1c2c37b82e30f2e136c39087290dde06f44bc84d50c42154c272417580ce05d457d44d58b7a17fc27a42998532036a0c0c85b065a019c0c0847f225a169c48989c508661bdc8c683cb07b2292c018810721ce2d3c34444d381ae0bda23fc32d0d150bd617a84d309b2275a17aca0b09aa273a0c0c85b065a019c17181810b4e4b0c08d81230d1233ac39090d6830341dc3cd8d05064e25e44dd838b065a11fc48989c50f2e086c17a90ad047a2bfc4ab895d12aa06044a942f587723fc478c8f8105ea263c39f899888ff216c03385050236048c23f889d09ae193483b838b00ce141423f811b10b6048c44e84d71b2a14b459e44d7899e1ca426d447f8246046c03382e310b60cb4343870b21ae1c8c0d6406780ce06ec033847f0242167a23fc06708fe0cb483d84cb0db6) (ReplayFast.packedGroup 6 0x2fc42be8c4881433acc77d82491ded01ee48b8fa7186a177c60b40678dc21bb42b084310acd00368ae800c80c70eac2b1400d80c606ec0068c1b00ce018c0998121014201ec05281170e1e0b1480281050cf602241c6830e820b1a14082824503de0974098906722262aa2098c36107fa04c41d1820482631024371853107da2d543f8845d085d041638e930121fe4af468040a5830e239a050c00d18360794033870f00c604cc09082c5200a1bdc05081f70fde029404184830d162cb42b4887910fe222c1a6887a814b0034162806700c604cc37b8c1b014207dc03582df0d090286031800d18361bdc050864f14d90286006900518362d6c0069005058a019c387806302661bdc08b8c1b057a021c3748313133a429c345400d80c606ec099800d0dce0ba405281f701410296033813300c6003437382e911c6028403581e10d0a1c7437186db0dca0ff478092a722820cfa050c0670266018c00687230e3a1b6c39086e512f2061c88888e714e617cc178849e80f7169c16e400d80c604cc033800d00f604840fb81170d32331c460901305d2450c1d086e10a3e45da03dc00d00c604cc03386f70d16048459687f309e20f7403d808100fa020c05f80c90196033449e86c1105631fc06880a504ca028417285bc814b04cc033868b00c6003437b87f309e204841ee807b1056034405f80c9019a032c63f8b2d07020b5c1c680a504be29b2068c08300fa387446b40a587ba15a40b3407b80c6019c3458121001a1bdc3f983dd02661c1c035802f005a006c28786850c220ff43d98b55098606c40db816117820e42035d14303de294a006c00d01a2018c0998a810c5e006c016806720261bdc03582c718be1bbc383868880d703440318133001a2a0400d810519ee01ec0db80a5005e0e442e0806712f213c437b867b20261c1c5f4862f0dde0e0416b82e503121f7432689e50f9e04c40a181e91e6201ac17a8807131221b2035c73900d5050e30a805f1c463a9c0a38bd2826313c44e181e91e62050a03dc00d020a03440318133150233dc2788067165a1bdc33d90130e0e2fa431786ef0e2204841c082d705ca06c44bc8859071a06240bf8a6d0c9a01ec2a48f311366447c27881430c161d0c09841439c3a273a03dc4f109ba004403d816505de082c1d8413193fe279c23c89d6820b03440318133001a2a04033901302421a24016870b22f501ae70e8bca801b018c0118063026601ac08e8121022e0ba400680d100ce1bdc3458707165a0e443f781b1036e06240c3890d0fba0414735868503c215142f0814a820b32c424b869c80d70b1c00680d100c604cc0338685072206dc0ed89e502c204748b0400d81a2003492480630266019c37b8105022e047410081d70d162cb4518868500d6052a082c2e5001901ae0db8818801b04cc03182e90dc21bb408e80d100ce1bdc00685ff0d09018e099806700d631ec03186e705d211fc09980630dce0ba4027871d00d6019c63d914b11ce1a2c0f98b75028604148418d00820b1b6c37290470d51018e035813300ce018c60d9005020a1c3c16286f714ee07dc0988ab70ce61444354821b210d04c628c8afa820b01ac09981050722019c031870f058a401460d86f702620c4c0e881a7153a18b470b911c834f018c60d80670e1e04cc162806b026230c4189413180ce306c38782c5200a1bdc339850515f6324c832864b0401041603380630e1e0b1460d806b02660e340da8131020a2bec53b81f70a3104c638782c5200a306c37b8ab7223a19cc0128313139a18b461c82cb0bf22f02031c06b0266019c63d806308fe04c20a1c2ed15f504c6031804f05ca0344035813300ce04c41928c7b0d11018e03181330286333c31d852d2211050e035813300ce04c663d868a80c704cc17486e10dda1144035806718f603440988391034e25e48a581bd16a21aa4031868b215615944f284f5028601ac0338afb02660e440d38b5118f6134439a85ea82630e34099905708a20ba41648ae70dee1b84376800d26020344375806b00ce31ec4bc885f01f21aa45a882b500c609bc1458afb2106447400d8033028a3b0c85588430262050e2f58589223d04c631c813305d201ac033845110be2d4437086ed12f21aa484180d100c62bec63d82d7028617ac86a813111a2201c3ea8471124a07ec7c5841b1cbd04c6098831c83f709e42f8822104961a3476841438266019c0358c7b0da501ae099806700d61b6c373814303f6170c4e2867312720c4c54e866b071a32d20fdc13300d61b9c174868b03ee452c83b8df502e6444c10341738e461c74390800b1b2a08ba0a1c13300d61b9c174804f0e3e019c45d8d010286170c83b9093024d050e099806b0dce0ba423f806b02661c7c193406b8266019c37b81730e0e170c0359005058a271488e86731102467c189406b8266019c0b985c305e618ec0358051028645ba035c13302e60bcc03385c30c7607ec0c6901300d61a5c38386f71216191c19e86ee85e71a140fdc13300ce05cc38385c3165a01ac37b867b06de1a6c6c483e705d240d44e281f505e639b42d2863320be2d040fd82a687cf01ac0b9806702660dbc34d82c705920f9c0fa809d16f113464f589ab1406140449143e780ce1c1c37585c30dee44721b7c67b0b86292419ec2c7064f271c45d42f380fa))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2043c55f010e161c33d8b028b0f052c2af81a7834e28622afc08704fe003433e827f010e116e006867f02961eca043d06d010d05460dd8bd6810f09fc04383191062157c327831910620b1408b845b0e121b6c0a8455f863220c4162811708b61c243cb4087a0da021c3ea42ef943e2894315879a810f1d1c18c827f010e1f6432787cf03e61bdc76c8143011236642af90e30b822e0435b8a7b128a0bbc369858714991f6e1f5808d1da91f6613f831910611f563a38b028f9f07dc4184747810e09fc18c8709058a1d1c0f988308f67286439a8a16810f09fc3d9814b0632021c3dcc9b1142d021e1628709010e046c22d88308f6709fc3d9800d214a1a0a3d9c31904fe306c3d981ef02961cb454b47b3801a0b140a5831914921e8c54b47ad8dba16223d3c31904b208d23d1c59b214d087634c8b2b043a1e9c062910c86d70dac74f47119c5a1c42374c6f30dd21b8c31785b48e370e3438d45b58e1e24fc2da80308f431a640fc83db19d50dae1b5841508363fea3cfc6990c6207c426d47118e22283238dd13b22191a4e38d807a8bd7407c34942598e1e096226bc3d509ad09fe56085eb04fd1e6e4f98a2d13b228042d78a248bd717ac0fa81bb03ea179409447978296313a388c32112e9147e04481ff0c9e23ac85386f10b1e147c677836d23961c42331c66306c916964b385a514550f661e583d9127d1dbe31c86828abf0d9c2af870d1bf50c8e95a839082970c8c0a585ea8ebb1b3c3adca2b0e7626d2191c1f506321c24265859d0b3231ec3a789270eb61cdc4fa8323144d1d6e4f8832314451d3e3a589e6810f0b14043874703de20c2367c7370e8a26e213fc27f0e6e1b3a3a5c73713d51cb61628709001a165433f874687ef0fdc50546cf8e5a26e20fac6cf03e9021e16280870e95116e55290c308b60c4406a813e810f0b14418811d022e021c552474d8dda0b3c1688d7d0cde04923a5c9c50e8f1d1c54e903f15491d1e188830f1f663b7a39fc7390e6e282a38ac66103ce2582389c9210e6e248a388c5290e55147e28f84fa8df31d0c39c8a2a8d9f1d0c1fbc737141d0bbe5a387371685096616888d483930c6412c82ef1c3a0fdc53081c914b91b0e134826d03a61392360c58d023e19ba27dc4fb1d6d1af63718d0121064b8478045e58b32429a2b6c7090de21ba43768fa4864713fc2b68c74840311346b0849c82cb05946238b711765076e0ef81da82971c4c191814b0c722b041628ef3063208040dd8a48840318e40a583231de62b0435e8c1b200a08040eb8d7314ca30c40f28319244a0034162859708663aec36f8a35215e0ed432088350d1e1cd42f289da8d7b306c802820103ae30c418c82c50dee1c4438e88b11f4a1c343414673810201f413441f58caa28aa0a5cac1063220c47798323001a07bc0fa87110c721a0c0dd814b0e1a0c6416286f70ce62adc7cd83110cd6199c97b85128d5f0b1401280c91d5e4412354c70d058a1bdc55b8673021a3e6c18882190cd619c433383070e3e48cc65a46a19d5e199c3b7469386f63ee2343c3671b3d19be8818c208a17142c85745a5944216944d546638dfa0e222dbc0d31cd503de21d844119c1025e07b809681a700bc06942318f7208c21d9c4eb079e36a463685b70765197680c8c6c8cab1ce4505414b98e2052a2f2c9671406289c60689aa89a3134470845af8bca16ba191c735064518ee2b789ea88cf1cd439e84668c5300b479a45198c6a1462305c509217d180e38e9083040917fe3868ec88477483411d4095832a02522f9c2830ca9108e74984228be3012485d45e1894a30021aac0e506a916862d08db08bb7031c35e909e8b6b04e484345b181c62a6a268c04909a105b62e4816d1505169e06c90b08b4b1f6451345898dd21b8c773455f94ca3dec595855e81df1c3c077457d8a0a0f3452b857987b60f348cd455f9bf20c3228fc19f061908ae11589730a6914661678f328a0339b401886ed07fa159a27ec5051afa418452b812489cb0d9c55844dd886e10ec31044d7a2e63e72052c73d014913560f0835307d628ea140c2811ad1134e38786ef0ac60c0400544d183b6028c0628242869743741a5447f801a2c0a23cc62f0c62294a191c323137111c62e3853488cf15e460a445d8f520df20a3c1471359103e3328cf287cf25743a3895087bb191c64943c3810201f405f80cb21a50ef6061860287631d144a8437da0ca212a1b7c8a122b626921acc67d00190d5e313862b1421087e10f8d8d1c010d3617481ef21c10cfe2758e08867b17643fe41a98c4e179a096c1a908ce1abc06b812d0a690b2e2e782cb1d710c9e19387450e8e30da193cb610e862da20b8c9c502e10c960188693020e158218ec2df11ea060410542f3806e3d8216fcc5701ae342216ec049024d03be077834a859723d410542bd89fa12520b8d04904ba05c213cc3cf184d097606a823d1c49092e1de8e031f7d08be1a48e2506f90886295821b83720d02105cdb7037d07ee091814a820b082c0fd810484173fb473e84171fe107ee20e840f1cfd07a606c87da83c32b6c561835b0ffe2c020edcf4d04cd069e39b913282cf2c842d8835706b22aba0b2cbc50785052e4229164828f1d1439d8bb482871c7488041338dd61bb489c84d682632224863834a820b3a0c2088ff4814b) (q (ReplayFast.packedGroup 6 0x52c2fe81670fe633b48008ce9208a118c20c8679091e007c57f83e682cf13c417a83b90789052e09087050dee40d48ae800d0a2a174c0dc90e50296139c24787f302ce05ac12082c282971bdc382915d024240d42e981b921ca052a0dcc3790831060e0ec822f0526372a0b8c18704ca1a720b3c02f0c6a078c8e786fa8297145434e8705001a1bdc1e190450dde19e42ed91668113017c082800d02ce411419a82e30112171410a903881131bdc38286ef001a0ae48278f110bb6003a02fc00d040e003419a8719001a070c0068335020a0b8c17387ab0cf6022437b87050236048c30886ef21de455402f906f0a1214948ae82cb0296464411b81d904721a740c184ed0fc64a9c788414b8dee046c09186110dde1424292915d001a4284407840108320cc407d8f87047e0b0a02fc00d038641bc29185250246457400686f7063a052c5a28bf509ce1e5402f8171232207648e7916c82e30d4c1bb8b27101e08fc86d4089801a070c0068335020a0b8c17387ab02e207cc0b8867b0e0a1bdc81a89c522ba00340448a7704ba060c40784ec81131bdc81a81b9001a08f48ae800d08320bb433886650802022416f423d98f2269c0848dd706860b7a0f9c00d138a0b8c37b82ed101e08bc0f98c65047907ce00682e3020a0cd433d86f70e0a40d43d581f285db171c5cd8cac85970034407903882e300340b881c2857303643da41718cf61c1437b9035037227148ae800d039205c42e890d10e560acc12081830fc609fe24782c28307113c20c41718dee40d40dc915d001a05c418e82df0bee10041a1841882e306e44e286f70e52171c0c1905320d610647a484d102e1060e159872909a10416006810522ba1c7c1bb800b08960ce426a8452820b003419a87190209059e06580bf05710416082800d066a09fc0908029080a033405f868502ce33dc27a818284ff0414064800d017e06fa103c0bf019206fa0f9c9bd130a26fc1dc81350ae23c62082c1050d0907a693c908c834f263c09a89ec82871e4c6fa410582860484082800d02ce0cd20b5c17f2091059e02882e30dee1c5c67b883882870414028800d066a1bdc0a187170c8a44720a1c6f70a5a41f43954105801a0cd437b82e305ce1eac8ae8143024233dc08b811d08f21c5c38c902909b61bbc80682b30e52060c63c89a1028e069c0b58377020a28bc51d816703c20fac2c08ed51eb609347da41a798f213c45c992e718ae03640f4817f04fd060e8ae8419028d050e00683350e32050c00681c282871eac17382e3001a0cd437b871703e6069c0a18f490d3242b41358285105d050e37b81a718f2003410389c5201a45741598e29030605c42e3814305be190c25d86ef09ea16e406288f904ff269c11e827e82e306e4829817121be0b0e1bb827f820a409c5174183834e1adc30a818300bd069e34b9016830727147148c79034e171c0a182df0c8612ec37784f50b72031447c89a7047a060a103c5cf029e269418e41f3801a45740a581b9080a10640e4c00d028d069e0dc905302e2437c1bb818386a623c47cb414b934a0b2a068c407080a031c67e40b39a520b0a03dc6b70c0201ec5c08fea811313240594087810e0224041800b017e01f400a904b21d9022604480d10296060c33e80870296005405f80c9011203440c182c506321c34357862d0de62ae449e85eb133a0714418855720961944327902f083221da0c1c2c5010e033406580c9017e009418c8c9b1d5e1e620a5c0d1010e02242e6867b01a2021c2e680c9017e0c640a58c7b0389052e06880870b9a02fc06680c90196326c04486f30632327c27d856d0f5a40ec1bd40d1810e0224068867b06b2052a068c089010e009418c80d1001a060c0dd8ab70b2e173c5c78b3c830703440438319004e1cb4565882881a3021c0a580d1010e02fc06680c90196326c03f8f7b011201f401383190d0231ec2e181830d321e9c5bc4183817e033427c80cb0d760054040802703fa0ad444588831122226443e887710ea1aac26c8fa0829721c4190889281a3021c012801521461c4418c8087019a032405f80cb1936327c45a808300fe24d4186860908da00a414e80152096022403e80810d02429c27c859f1c2a3f141d6838d0a3e41f40e4836b01a102260a5887f010f09fc04382070e461b943878319058a1b8c044871f034e20c40f983ef05da19f400686a915020ff40c1835f21320c3a1afc31904fe0b14043870f040e20c437286e3009e022438f904d0e46069c0f983ef05da19f400687cf05660e24354811715020ff40c190bd06ba19445aa91df0812016c2d5838704e201e417582190cd60dec21f833909660e0c0c987e506bd0bb6176858b22b10fbe13f8089040e0c64418804f034e19f433d904d07de244c54a43ef84fe02240d3867d001a04840e142078112021c13f8319034e18b454f8830834f052c0d3827f08b6022618c827f010e161c3e7870f058a18ac38f85ab1062013c044904d05661adc1c38389087e0fbc1c183392296081a1f7c71f1306293c3538b6c811320c4162870f0f9e1c7c2d5853105d6003404491eb081609641878385070e408c470839307f2102425983ef23161df2315c31904fe161c04387d90b83013c0f986e9153d161e2c3808702960c6464787b88b0f021c13f8319001a1654341455f8ca2) (ReplayFast.packedGroup 6 0x3db4237847308ee3dac4b98f6682b303cc0768ebd02b23da4727817301f63db4252809b01ba358c668876683673d8c79f80f7249e124a0b9c46f01da3af407d8f6d08ee3d9c0aa847312e63daa0acc155018e34f469f854908620d3c551415581f63db40638d3d1a7e3dc40aa860f1ede054c7b4843102b21d4c203916d20d50566218854d0a8a16ca0a9c0c3018a031c7b888ed1d7a05cc7b581530186031406388ed1d7a03e47b181590186031406388ed1d7a03cc727809b0eae05d606d876c82e703ec7b680f91ec6030c06280c711da3af40798e4f094e026c1cc847302e62a643b68769231e1cbc5f085df08a905ce0628159848a09341248f3f110a3d7a0aacf7101da3af407980d582aa03547b5415581e6393c01a80fb1eda129c04d87bd02a703ec7b680c708de11dc4568f6681fb11bc23b88c307463d9a07bce4f05e63cfa06dc6b11ac50356727803501f63db4253809b08e61ef204dc0fb1eda026c7b7841f01d1026e06a80fb018e036c33480f30135036e06a80c71a7a34fc06d80f71ece20b446e86570b7a153c77480fd01f23d8a07ec0fd020703b475e40fd81f63db47b986c71ee2066402b84a901ba01d42f98f65051e3ebc7af40f781f63db420d80e981e6393a06dc0fb1eda035420580c71b5a15247b384010836006c8398e4e81ab102c07d8f6d03da3da42068ae51ecd033e5648f68816b0a447af40b1885a1e1204dce4f1eda07b420d882d1ecd026616081e7177e089c12788cb106a0a6c18c91e11cd20e4202cc6c3072100f633f800c807724fc18a40078e461c7438f809b08de1a6412280071a8a00ec0f882510ca2095c5588d5d10d6127c443844b21061334221845323120fb4651838906c210fc259803d0856056201dc71f000e351404d8dcd120e1c7437386e30db61b942378699048a08e41e883cb187a328c1b2838500b2026413683611a0200ec23d8dfd0ea210bc21f81950501026638f8d45070a0164040871d08de09140678099091a094c0058429085e0e2425180e904e602c421f84c70fd6102421c8399095e065411140b18d8e061498689fe800f1b8c5e3871d01361a64003826b156a0ac40678204800f1c8c38e86e30db6026c34c865116e6001c058826910d6127c0a99083096e03f4221843f0812036c85a8ca3070e0a241c286790672197c19d8b1e8163194438e809b08de091491580b521e6110c815800b07da328c1c38429087247fc65a8397095e02c41c288030d1a08c205ac099013648ac34c87230ca22dcc3718bc7048a125405a80f720961c7484191890896328c1c38389085e114c8a78385087e12940e784c302c20ce419d8193046502d638e87230ca21a6424a90830896026c915869f016a32d491283ed19460e1c1c48339103e10bc229914f0676064c06a40b58e3a1c8c3288699092a420c2258099013648ac3718bc708de412c34f86db0dc619e48c48dcd120e1c7c6518389085e114c1c280b50d8e335432f91a681ef040c912843e81ab19640d940b5903e1f4c217400781ae001c01681a11551001e34c87230ca22dcc3718bc70136078406a922b0726373448380070e3a11bc0d081a3033e002c05a83a91f8603dc0e1860d02ee0e2419c84390f7e207c2178175229e12143d840f7833e1b9436d81a30ace0684005844b016a06d4826845319460e1c1c483390872207c217914f06761e2c29c40d581ae035432881f70e461c7436d86e50d3209a4435849f075220bc221902b033e40e40da84390ace0e745c186810d25026e04d815501ee00bc016801b079644bc241861f075e329a07bc09b013e1a6437980f709ce40bc8928aa882ab02f40fb8f5481ef027c34c88df013603dc06c86f3017a0ae4439815519e903de34c86f32326071a04dc0bd0f2607e42ec877b013e1bcc13290010fe633248108b4b25be026c0b98d95005a050c07b8ca683f31e4407d827c817b0b0c05e81f90ca2120c67084b7037609fc01683af194e03dc6fa427f817a1944379869923260cf205ec27f0bb2027c7a584d701790b0e13f8264817b1a64379872b071e1b9436d86e30dce02f4174823900562d7213fc083017e03340dd827d8f22120c1e884f884cb1a640fb847909b60f440068f5484bb0ccc6894241801a0cb42ca423d810e25fc18d899a818311ec71087e118b6030211cc6f309b61c843774237872e11d425782d9012108be2958b5c81a3102c06887c7080a3524016814108b1085600c8820840f1bcc34140ef86ce0b340778686828f051c006896d010e0c6c4c241f38bae40720f1c329003d01be00a806e82bf057c302862083c307e40f88030814b02942bf41b981da3dda0d9c07904fa26da0c1c477081a1db43f6918f072a1edc1e086570edd008e011823e82bb209c0ae417180fa020c24d416b9ce639e42d68e3482cf0ddc005414b89d628f208ec3fb0e16422a08bc47d0365041639b89f4803f003419a8719001a007c38f83770016112c3d5915d06c60ce422984330a6e0782044c93b00bf26e43a28a2a803f003419a8719001a0cd4082805f024245743d582e705c61c1437b83190cf640d404481c9003e07643388419022e13c43f98ced200209fa08bc6f70e0a4574090903508320764006851502e21fcc24781d903060b0a00fc1c902421c1437b867b206a047408b915d001a))) (q (ReplayFast.packedGroup 6 0x243b68f73231e2b247b481ed17c1024e727803500a214c42668d3f074a0e9c1d183a115163dac7b481ed1692420201dc051100200ea046c0791ece3af402388611c9e00d4046817901363dbc0a6841f178625e404985311a7a34fc24c83a11ed63b4c7b44093811a011c03c8f6710c2393c04d8f6f02fe3cbc0a68bc312f21c3c2988051020e107c0bc8ebd006a01547b180e300ea34f469f8093084e3da47698f6b010624fc05a85050aaa1434411855f1ee2450c4f0819508de1f4c4138f72816b020c7b48d3d1a7e157473581b308de25ca049c05102f23af4727803501260f842378175012102a634885b6813702a4774808d02f23af402380791ece21847278035099a34f469f8bc3020e25e4028809b0a6215442a78547106241947b481ed15b23b4c7b540a9811a05e402380791ece21840bf8f2f032214ac75e80a91c9e01547b1807515923fdc7b98c511e7d02a621d8e4f1d7a13347b481ed0126022c34283a30cae33647b540939ec63af4328864d1e7e09b461d408d808e01e47b388611ec63af404686c71ee62b247b48093087617b4110846f0ca206ca04dc107045d024e02388611c9e34fc0a6819f037e2f0c083897900a2411c44a8505024a0b1454585ff0eea306c59e86490d05023675e804700f23d9c4308e4f006a34f469f808d081610ec213814d033e07040df8bc3020e25e402890470c1a3e4c8c38505024a1c3c3ba83cf02be306c3ef8f6b048a16c2046c04700f23d9c4308e4f011a05340cf81bf020e01440068124811b011c1538f71094e01e47b388611c9e01547b18ebd01c601d4266808d03da2b247b982770126183404d81851a1a13841228f3f08de02a204dc19503323cbc6608ee8812707040e1818f07020822046c03501c62f9448e87650ece1f0c33a84df09c6183404681c307020aaa047c58317dd01e602380790816106c02e8e4e80f33af423b83b5099a023c04980791002026a03cc0791c9e015423b80e300ea34f469f88011eca02d4122885d0ee6471c33a877f0c1a07a406192b5031e068c0cf92571ee23ba40a6827b217209547b4872b086200348b840c3855a091442e87691eca01e469e8d3f03622f04061827b04aa29b2061cf6501c601d40238749090a065c0c98f711dd23cbc260810f11120694230813d059a2d7a05ac8011eca01e4727805501c601d402380b502f21f9c3b4872f056a4a6c137828505161d242428f5f1ee6065c0c98f711a323ba47978f6b021e2d5c44440b590023d9403c8e4f00aa11dc0718075008e02d440588091bda0ad4137828505161d242428f5f1ee6065c0c98f711a323ba47978bdd1ed502d63bf860d1381026e7b2807f0102020c6e18f2f1ebe125c19d88b88127023c7278f631d7a036c23b876d101a1d5c2498229048a092479f80b51ee5023e75e804700ba111c21a8f6f077e3da203cc4a9094e3dcc5848f70808f030c06280c711da3af40798e4f006a01e40238f7102aa1b84376809b01f63db405f8d3d1a7e042c5cd8f2f032a023c04981d505ca39ac1c9820303fa18e432882451ece11dc42e892d0781024e06180c5018e23b475e807501e6393c01a80f91ec603ec7b680471ee2129c04d80dd1e7e358c428824d0ec209dc8e38f731532024c07e8f6a811f03e47b180c3018a031c4768ebd01e6393c04d80fb1eda013c0288f3f1ece358c126924f10b901e602381550dda03ec7b685a900f214d439485cb01da3af407c8f63011e013c0288f3f04da3d9c126847712a9023e0aa85a9011e01e4023881302f21bac3708d3d1a7e447203cc10302aa023c0bc8115018605bc1a38f5f00f20d147b2827b008e3dc40cd80e901f63db40238f71094e026c01a8e8a811f03ec7b680471ee2055404d80dd01da3af403a80f301f2393c7b18055006a033c30781531ede3da406a81111dd206dc6528f2f02b206d40478f65219a1da20dbc0db0f1d06d60aa817f06890446088854f19dd035602381531ed23dc407d8f6d0c1e3dbc0aa81950332066c7978ee91eca0c2455640cf81e603b475e804701aa3dc2023c04702aa1bac37080c31a7a34fc0798e4f019e3d9c535814d0c2e14ac21d859e819f033c79780c3018a031c4768ebd01f63db423b807501e6393c02a80bf162e3d8c02381550dd61b8404d8d3d1a7e29ac774814d03221f4c5918f72819f030c06280c711da3af407d8f6d08ee02fc58b8f6301e6393c023815502b21d5c3b481730e5e185c1de8eeb0b52033a0b9c173029905660aa86eb0dc21bb40628d3d048a09240ac40cf99f63daa023c0f30a62011c7b380fb1eda393c0678f6900720e5466d40cf8a9215640a6404781f63db402384a9094a033c7b9415984763d7a023c159008e3dbc0aa80c3018a042c028852b024e04ac0db82c7058a0dd2023c15902aa15a40238e4f029a0c244bc40478ad2055437086ed017e011c0da856307422a2449f90ce836b055437086ed061204442ac851c82b3055406380c5017e3d940768ebd01e62c5c7b1827502b2064c0cb8f2f1dd205ce44482cd10bd0566727803500ea026c06e80ac82ab040c0798e4f02b23dbc0aa80fb1eda030c0b98f67029a0efc7b485591dbd05ce0b980bf018e05540628b1701e6393c0ac80fb1eda030c69e8d3f029a3b7c083855b0ab215543d48e6b03663da20b9c15501f6) (q (ReplayFast.packedGroup 6 0x1ad43e686c50b32418437888910e0e141457e8afb016e2afc84581250bf227fc7ba802b1bca05ec0ab89a8818b0bac120800d065a00f44f887ab143a087c2b881350e0628ac06284ff102e2044356881d0a7e15042ee85e3141616745e88eef0d02275c32d8fbf14290316120886913e1030e8368a28817b0cac2e140b78a0a162c57e81bb2102158203dc52901de01ec0988561160a4052033c0670d1102d630f814281631a6c7a582dd04d9008e62a802313a102ae59987371661028e2cc91508137165c2cd8ed8812b173c80e4093859a0d2a048c6f3212902364b4894d03ce264203cc96b0e7601de4a48a1880bb182c8754057824607ec01781ef2301011e1d5855c8047008c62a4035834237a2011c6a70d46286a004c4b90161001632285128003011c0028f6d00ba393c0118f6f029a067c5e189790e1e000400481c5214e244c2828bf91be90026023805d1c9e008c0a6819f1ede041c4bc80571e5e00045e1870f00123af401a80df000a3db469e8d3f0c323dc45a8807702f206ec8178079011a20c41728a8d10023abc7b1910b18c62b8c7b98f6704ee08dc6128f6b1ed2045c1d48e08811b34fc0028f6d00460174727814d178625e43878001008e067c08380771a7a40bc03c817900ae2d4430c8f711e5e002475e803501be383c5ae8f67046e3dac08b8e0880f3187430c8afb0a0a122c5fc8c5680ef06fc006905880af43240bf80ef02dd000602e8e4f004605344bc8107033e00147b68047000213a403b805700fe05fc1b8816e80af015c7b1805d1c9e008c0a6819f000a3db400084e9008e01dc5668f5f04e218647b8860d178614c44bc80091d7a037c02a8d3d1a7e3cbc5a880951ed6126419f4077800a3db400086191ee213ac30680571ec601747278023029a2f0c2988979020e067c0048ebd01be01547b2813d102a209413a80768003011c0028f6d00123af402e8e4f004605340cf80571ec62f0c4bc870f020e07040e2817902fe0e0479780791eca2054546800117f23d7c88b851b0fea3dcc11a8fb11e7d01e602e8e4f0046011c0a6819f038205fc797818902f207145e189790e1e041c0048ebd006a037c0028f6d1a7a34fc1b683090e5640942978f6b20563dc421182371ece122c5ae91690ca620c202bc05d1c9e008c0a6819f000a3db4023805709d613a46e88801000a3db430c8f710c1a01747278023029a2f0c2988979020e067c0048ebd01be01547b2813d102a209413d807782e611c42b28f2f012a3daa02bc05d1c9e008c0a68bc312f21c3c083819f00123af406f80051eda011c0e0885702f205fc7b28815151a3cbc5fc8dd1222e3d7c3fa8781046a3cfa011c0051eda110402380051eda187c0118bf30381008e0028f6d0c3e002475e805d1c9e00d406f80471a7e05e402b814309f213c406c84a1097212dc25e846f0bb23da47b5809107321da4397845711a2008c05e876a80bb011c02e8005088a3db203ac129024a04342674057800a11047b64009830e00147b6804702ee393c00481c10c3e053468284eb00e900260bb8e4f00aa00147b680f11ece34fc0c7819d034606847978f711eca01dc4298d051ec611bc24080e504ea3dac1cb84ad044612ba002c00900f20014023805703821744051405780f2001469f81a10136070c4248390801300148a5804700f2023404d81bf00ae02ac05b83811a7e34f4002809300123da4122872b0f4a09847b187c101ed026e002817700123da40cf8ee903463dc429d8079000a133469f8e4f03da0534682914b14ee04a42cb858b1205015e002914b1a7e34f400280790126393c073838100123da4252805b0f4a1cac79f825b04c2015a049c0eb208647b2046c00502ee00247b4804700f207040cf8ee903463dc429d819d1e5e01dc0d08f65031e41dc0e189bb094a016c00284cd1a7e393c0f680e71a0a21242378f630fa609d47b991970d7e463c5854079830e001202bcf63188a3d7a004c00502ee001426680471a7a34fc72780091a0a452c34d805700ea053401d84870e5501d60248187052a00348404057800a452c02481871a0a00240238057033e411c32e81c080af393c218814c8077452c02481871a0a0aa4294877724561fea004c0051a7a34fc2488d04800b34f469f80791ece002400280c901ae068402b8e4f029a0144295803b0742109446e834120ea05142a2862d200e144c117403b80f23d9c00480571c9e05347748005033a3cbc0d18f7101ae3af42668f6903da14ec01d8f6b074610ec58d890280af01e47b3804710c100ee23988be800b002403c8f67008e00140a688611c9d001603c8f67011a002477480571d7a038c0238d3d1a7e01444008f65007606fc84690c902f2062430b8f2f0e563dc408084a7000a21047b58f5f07460a1412a8df1047d00ee69e80791ece023429580511a7e00ec30d81bb0e56049c3fd865304be3ff201dc08d00123ba469e804700f23d9c21e8e4f10023d940cb80571d7a038c69f81c102f205fc5368f2f020200ec7b884a710823d7c1428255004500ee0718075008e36b47b484a510823d7c1428b59162a3dcc7b5828324b223ba004cbc3033e0bdc12c8531033e023403c8f671d7a011c0288861012600ec03f808101063cbc7af8f6b001205e40df8125071a0b1409e40099c9e00d407184cd11de) (ReplayFast.packedGroup 6 0x28e04a808d0aee249c340867f014627e450983570e01028e04b80230632025404685750aee249c340867f214e054c05085cf057e189438082d313f9028615f89f7140e281435a85030c4a1eea04cc071012e02540468577124e26941da867f0d02029c0754071812e008c04a808d0aea01c419690a7131e02640518507019e269204cd0a7012a02342bb89270cfe1a04080408d812e01c401180950a620cb4853808d0f56418404c80a101d611ac05c9089029902e64b481331aa102665a286e5086618fc8ae408d80460254196808d026a02e48538023065a025429887ab00e208543aa808d026a3b941c7914b013102e63c4894a81333acc1268efa811b008c19690a712d201c418c8095012e026429887ab042a41843aa80b9011a0b843e586ad13222efc4ca40b98a6219ec340909d124e101470580b9130e25343ed8992817314c409a814712be3aca050c023065a01c483080970b92392428389a502da04b204cc0710e25025e011832d025201c604a80710ae21d3c8538023012a047c0388577124e15d41968319012e0e2c0dd817f01722a9c33782bf005e37c44d192230f8a1f4417c835b141d025e04a80710aea429c0684071812a14c485380990cf601c434087ab22ba249c05083ad01d6025c09a874301a306ec4c740979c62034479084110c9a3c62038c0990cf6025c0118095065a429c082807112d225dc4b881350d0214c449383b701a20fac7fc8f21211e0502038c07113d606ec39f40718046429c04a80990cf614c418c8919057e264c07e807101e103f60dd80fc82a71bfc3818992820b026433d8097012a14c4853898713a6051c07840fd812a429c07e409980460cb404a90a707020e2c1c781bb02a6025429890a7004606ec1c086f107160e3c3d58099048a05e46738f0f1df609d40828ee5244a38c40aa87871d650556131818a820b09d40bc810482a714c43d5817903fe054c07ec53101331be40d3409780460254298832d214e1bc41c087ab01fa025c3f9838b071e23cc0aa813512d226444ca8981013225320aac1ff02f2054e7728f0f1df609d4082c79d030e3aca04bc7210866010c59d8097209503f667b8681014102560758105000b008c19690a702be025400240a78e6e029c51040958e0e1bc48308129042a055428287f51d520f5c7d5915d1192054c332810a800b1be4011832d02b2025434080eb07ee1d2c38386f115f603f4002409582b207d48538095233a1d3a04ac0950e9d0566011851702b1057e0dd81f4821708541ff8505024a009408585131bca038c301837f15510566196812882af1944571415382a60556528812882a741840a28a8f01ae04a417b8c2882870a6433c40b99b861f5a050d15d0865015e6c890308047050c7918b2d214e008c006818d20f61a040f280f3014202e402b8a19148a20ec36489f510d227aa05cc02320f602840f780f303ca00343408143165a429c50c899b13ea283c522883510762074364815506de41a450140a181e603ac85381530d66054c011907b009e00343408d7301e62cb405c8bc3229602820aac9f5141e290c4f540a192ce27d450781350aea028205cc1530046132c370907b001a1a0487f80f303ca3c8c0a18b2d0de24c0414e81550172292450c8a45106a1a3c0ab911713c211220abc0210b490556011929b02a6048495a41538046132c370800d0d021b6c36f81bb149242bc2e787c88047008c0a7c0f312fd051e09a807187d615dc06887ab1e41008e0758737028601c4340814f00460ed4053ca1915c230ac66f4071829e008c0a18f23165a429c3e38071028e029c60183eb063615dc7ea40a7a14e2cb40a7802300e2051c26586db09b20c6c2c28fe109e2029c24487dc828f240c0a38ba1026a15d43d58f04814f122c2784071a2ba029c0dd8b2d1e46008c3e3814f05ae132c36f90a700a21eac092810906363c1479d81bd026a240c03886190d4a11c47f38fdd0b5a2fea053c0230de240f426586db165a193405385cf0fb9053e853899a8047429c011814d8e6e266a011c14309962cb40118681063607d436f8a35057e1cdc4fa89eb143213fc312824b118a276c6f1896680470c6c7918143124e008c35b8fd11fd210748f58e7a82873c8c0798a20827b4184200413392de1982098c6e51b2a28d2093c1f705d1045e043837681ef1c1c37b82e3065240d407b85530d0904562e7915b22b104460fb9084821b1c7489b8b068207001c0a741019336261c4c6899315be265435585ae800b01448308125000a410207ec5990b9e1b9438e8a3502be2b94682911081ef1b7c28281e3099503ce39b80ea81e31a0449340ef8b8218b454f40eb945602dc32a40d58dba0352074c0fb0301038e1d484bf25be1e0a06ec70b0a01036e1e9857c80c7143c03140d58daa1622067c5c7045503161728132816f1d6c0dd89211122030c05b897b065a00f40068a1d0b3a429483d84cb132e1a040f286df018a28544f3862500ae18fc4b189d702fa18f205bc0cf01860b5c09485e5132e0c6c35a87c50fa20afc05b89f105f20d442cc9061134a028c515805106b637c44d440cf81860b5c09485e5132e0c6c35a87c50fa20afc05b89f105f21c0c09a82fb103a27fc28185e714561cc415b85430aee196c493867f143902de49080c305ae04a42f289970636)))) (q (q (ReplayFast.packedGroup 6 0x2468ae8087073a0b14006809101261a142028145019a036406b80ef08a20aec1bd912a8127021c1ce8d79058a1bdc83586650ce229bc40a8f9b0356155c09f4091810e0b14006868b024e0acc733906d053d01f6384866d0d1101ee67b868480df1cdc501406d8b32008a033c5c30b1e008c197406380c6141c282852122a619f45c082ee80c70f4c6368ed8808f1b1c0754025804a00b41a68ffc808b03cc11e40418e3e059a017d26504d90056282804100ce00bc00a806f0fea163402283c7008e1c74235800b00da1c7438790c300c645241898563098a06bc17387710c0e06ec19b406380a61c3c043806280db014c387808700da018e09c904d0115011e00a86f5008200bc03780450e1e1414832858d08ba01b409c8ac500ce2332022c58d0e1e141437a8afb16de2694391804f20ca01ec1be83f9008e018c87a8c3f008a112203dc58d0a0a1bd40368e93157a04e409d90670c0d005600a80671605005600a802f00ce1a0a00ac06f0b1a1fd4043850500da3a4c09c80150e3a41e4097807a802b01bc2c6850500da04e460d87f500821c3c37a8b97002a1b0453e8e491bf235f47bd872900f90056037858d0a0a01b409d81391d26306c00a80cd114245e4092408b8e3a01ec1d18c1880fb022c268407b873a43c4005406f805e019c345402f805e01bc03d86992332024409c857900f90246020802f192601bc87380910a4e333a048c06f00f61a6403ec06719d501ee020802f07b901be03785050e1e0f4c2c68c6d232a3eec03d878d202a068c72e407b87a63eec8ca91850fea01bc020802f192618c428280910d32019c387912709a2024c1b3833680df01040178c930c621414048869900ce1c3c043806f0fea0f4c6368b29232a3eec323821d20da134403d81c280df01040178c930c5e18c4282809100ce1c3c04386f5210e04e404c85cf0baa01bc3d085b480df1a6400a80bf019a01bc8cc884d09e6192c03e4099999e00be01787231652019c344402f8132162c3918b290dc6374c003871d0e3e019c38780870a0a14c432b9073073a027c041846b075241e465d802f0af6159c06c80c70986090c18292610d7a050a04fc087073a1c7c175800b08520c0417f846906c60e141c48273258647443cf835d156204dc0e7838681331c8c59486e31ba6001c38e8041010e141437a84cf1ffe002c04b84d30c0634148904097a0e60e72033c0410a0a1bd42c78067012e0f541e683d301321b8c38e85c30cf63ffc00584d306021de204cc0970d32019c2c780410a0a324c048864b2332036a04bc0970b1e14146be806700821c3c04c8017014e1b8c38e85c301520f2404f8c1916c902a638785050dea06b47ff842709a5029e2c78023014e1b3c05b40a78082141437a870f00ce163c04b8d7d0132005c3d485c3004632a41e18ef103be20f482084270ac649841a48c930c460ed404386f9154e02ac91187cb121e0c9a00bc017024902662c782ba812f14b4033408b8032076a033c58f00821c3c282853d1f463aa44d287290e460aec2e18c93042a30cc83084d1011618dc3338067081d022e38780910d02449c57c8067a4c2024a02ccafb1db1010616682cf00b2010434d809d009e3842020c05915fa0b3416780410a0a35f439485d70b7e134202cc2d1059e0b143738b45013200c402c858b15f6173c3a690610af2407448a4059859e02643738b4500b2019c34c81c30d8207cc581406780b21b9c1d681c280b30b1405e8059059e0b4404c81250d821a2a02cc0990dce2d1416882cd0dd61a647e2857909b606e402c838f1376025a02cc6eb0d32026416886e70af2136c5a28fc503720b3c05e86f500b203e4309808b01ba019a04cc6e70192026405386991f8a4ad433940a7813233a405e82cf058a02a4053868a81531ca41019198814f163445080cd019214145b78607084e22ca04cc6e705a20b142e78ccf21460b4416286e70e1e141437a80a90785022e09d830905fa0c8a020c58f1db1005e09c870f002e01042138c1e808310ec00bc017004a00ac043808b0082088429585ed013204a4173913c8083022c314870f005a009400b802b064a04e460f84c51d8e029c0678129008213946c888eb0ca60f5438d40a78a2204e4168802d0e1e2aa449c80911951010604581390e1e307c31480171d8e033c05380410172364433d8336819f0b9c03280b8814f022c09480a7002e00b409c870f183e18a41688f3107c245fc0329110814f005c01583d50405022e09c802d002e0094015870f20e6029c1a08c5b0116046c60f8325098a033c38f87210c062aa496f8ab121d22aaa067c6f502721c3c60f811b0baa13f428882d120d502e628882d1010e09641ce8676814f005c839851102720b44016870f010e1bcc0538eb504b20e740488f52814f1bcc00b9073027200b438780a30252312c2968c1f09fa439c08540a3865211fa050d2250739026637983d90c96229a04bce8904d101f6041807d1aea004446b4035806a0e4204ac70b228d02360c1885c809707440254071885a443a011c09500460cb418c90a7012e02342ba8577124e1a0433f815300e2175485789af0dca21541d98aa70142263a038c023065a053c8538023012a02342bb89270cfe054c340831900e20afc04c86b50f961f1435680a3142227ec50d85030351) (q (ReplayFast.packedGroup 6 0x431413380608057000c6c58eed1a8d003e00786f30de21104345400f80ee195c00080030de21bd403e8f470816003c6878c731a3e345c69580e500aa10dc13a802f1a360e540158d2d005a1d7c88d8c830eb20fc469185310a6e12cc6658d310cd6341c0488bd705d613ac678402d80062f6c687402b833612c40158be2801f00b47a38437191201dc03e8c8d000631f4049840b0cae003c63b8eed0f5e497c5f1875901323272007cc8d086e32241ca805b190a102c32b86d10dae19ac65084b307e2463c0078c9d0aba1ccc29989f4801f000c63e86d70976015c0ad8c670c32068c476800f0432047202bc4bb0e4e1bd439286f7032e064c6358c6f01f640ac30c810f0b7613dc831849c805b3d1c205807d00ee195c0018037005a362c6e080e504ea01a43af91291dda351c3358df306aa015c6b58def01020a341cf402d9e8e10dc01b807700fa3d1c049840b0cae000c04b8dbd1b0e09d407280690ebe446c894802d1bba3bb46a1866b1bc20fd404cc6190ad500b60cd802c812f0e5404b80370816195c001803f0ebe446c89483f1011e12cc69c866b1b3900fe20586f700d217c401f4097872a00dc20586570de21bd407280eb00d21d7c88d83f30e6e18ec51640938816195c0018c991b2e37ac21b803701ca376403483950ebe446c89483f1096638343358d53011f072c05d407d8de61bc4216868a805b105c258802c80af066c25a802c807f000c07280df195d00be0478c89007e31ca000c0010de61bdc37a80568003022c0008da500a6000c37986f50e4a1bdc0ff80d3115e0f94246802e8003000c37986d50da21bc437a86f701a6022c6bf8c8100721a2c341842d0882102c32b8da71b6201f4000867917b62ff43af84ab223636ac3ac853117ae13ac461409184e608445ed400380063d1a047c039006e346a030c06112f901f60278cb2801f1bc437a8bd680071bd437b8129011e024407c808b081601f437886f7066e38fc0078db9012636c421884411b4e36bc073800324720002049c08b02922f0c66b408f811601f437886f5071e023a048c08b00fa1bc437a886301ea10d4222817701220e3c0a88db08123022c37886f7066e15cc3668f171b61023e0dd81510b4101f603e808b8dee011203ec07d0da21b64045808f012248ea015d25f005502461c6807c811f022c03e86d90122022c37a86f7060a04e404782351a25023e37986f103ca1a2c045830b00fa0c1407c80770ce2369c3358db91b4204ec14382eb0702195c29886f10dea1c9420583f5056a1fdc8cc927b0b2236146da906d0a9636c404780a50d46396a048c38f071a24e2045c08b1e8e01f415782ad11fa1bc404880d70b223b62048c07d11fa2f040d886f50dee04a2045c6f30de21bdc0ff906d12fa097203ec6f1160501de378820680cb038412682a280c31cd403b4031911e26da016c88f0159004e44780128057223c95c401b8992211a004cafd002d001e0e480a30012001c00680870036004405a80b28037019441840098012001c16286f700361c34015862d0abe0c0418280250c9a2ae41ef852519da0da2015c01b0e1a2b9400482c5001a1bdc0438091073a014408390350a4a1bbc3508a7c804b1b8c6ca8f790015006e34282c50d12194419482e88013028c162800d00121c347cd83111d5e0ba410b870d010e2b941ce82c50dee01840ab82c517be0092004c2c500120c4438486888013021c572839d001a3abc34480d5058a1bdc38483130f522a74861914300320aec295911c800f00ac003800907420034018802d1d5e006a016c009074200341628d79005a001c015808b00fa0262045c3a1005a35e4162800d011500c61d0802d1af20b14006803101172acc06c85a71d3a0c5a018c02d074235e4162800d006201f606c85a707fe2d4a018c3a1005a2b9401886f71eea22aa018cd79058a0034043839d021a0c5c2d380928057002401683a11af20b1400686f7005600c409c811315661134377806b8b4e002a018cae5074235e404380310aae2a2c2a7808a8057002401586650f8d00ae004800702723dd41d0805120cd001e004802d07420b14006802b000e18d40ee814501ae169c3cc83290d11001e0158ae5074235e416286f7010e001c01885570a9e022c37740319566035c09f40078056009c00c83a1058a1bdc018852b206e0f8c81188310652168c4588a312106002c6808389000e1bf41b24031804e00b41d082c50062048400690a1101e070c0a2840121fa04c434a40318056009c00c83a11af2003481b83e3204600c405883a1004e00ac00c83e3204640dc34b802d138a452c0c482011e9e0ffc28c82a1013100c64188697058a1bdc4008317138a0434536402d87420b14018806b005a0424824406b874224f438f8d7908fe42140eb888d1fed00c61d0847f127a0b14194811100d60d3410d402d927a006e02880308013002437b82c50752006c005807c8037002400d82c5001a1bdc0439073005a025c03ec07d075500b61d4802d00520b1437b830306020eac38f8363220e340453485a706ba0e240c88161015d02660a28aa9058a1bdc83585570ce23b12049c3e925be114c554846922220c041c4836324060d740c891cd015d0246194868a8013028c04880090ce220da004c8370fc6021c592839d0dee0b147cd85570011) (ReplayFast.packedGroup 6 0x11c43740018792006402b893f0062085c55586630002009203ac075002e016203ac9151db1017602e8fda808f079c634804680e7227434e405d9fc616b479c40419e620102027c05d009d01c61e9842080df103449340698826249a032c411124d018e20a892680c3106c49340138bea004a02ec5c90025005e0288016804b1b6c012405b8c122cbc303403b81da00ea02bc5d500b9015638f81170739003e836800e80a7141c009404f8806004a008c927042603a4008404da0da0592025c59d004501267e78fc90b5a3cda023c1e705c100de2848633006d000600080e280870004269403f80021f7a01cc0011d8100de0008306806700045cb403180023592017c0010f0900b6000872a8057000437740198056166c011801917a22d8a00cc02b003204842cd80231f5217543fa860111ea13ac1054019805a00ac2cd80230c7e1b7c00c8592805b00ac2cd802316c500ae76c802b0d360eca015c5d5029601241e78c6d0dca165c01590a90a1500ae1128ed88043000480040198032008400c87a309d63b62010c4eb16c500661e785d50fea008434d827902ee006415e859b02061a0a00cc0210d3609e404e81770baa0f3c5b982a9005600b400c80310b3600ba018d083089100be000811b058a021c2908a7d0e820e72016c0210d3609e404e83cf0baa338404d80748057008438e8b44804300ac7d48020805700841e7863f0a1200ac021817720963c3424b402b8b360f3c3fa84490cfe452c038402187663b6200fc11f212e0dca00ec0010e1e0c7c37740138026225c0dd802a8037000401040139406004c00d40098b9e002429e4013802600ac0118599025200ac009801d0b3a008c44b401380262932001c007003e1c640018afa805701bc5018739183900760068896803723a422f40198002001c275869b02e21c341628597022a0eec85783cf042e1b940ae82a880271cd4501400f80c6001a001c0f703c500068f5800f0002000c37986f100ee195c009801918fa357c69c8f411a2244a43af8d3300061bcc37a86f7109e01a468780331b2204aa00cc01300061bcc39286f7003607fc87480191b22340a009c01303a6013c45740138006006c687800f1a72072c63e803700023d046c986f1018601dc32b86f30dea1a2c009840b048a213c10781eb0ebe1d8488d91290bde083458c8ef90e7a0afc33489e91b1622f43db87630e0613fc1cd8f1280371bc400780c300ee195c00080030de61c9400d801d192a31dc3638eed19421ebc34580130cd2497c205826d191a320c3db8e4c803b01dc378800f0186006c32b800100061bcc3928f41003a353c3638d5b0d16004c334840b04da351c427875f223634bc3db8d4b009a350a00ec0770de2030c00d80370cae3bb4894875f005e2f6a00dc657001e00046398d071a4e17843638d1f0cd234c2009c0770cae1bcc378868b0816004c00780030dee030c00d8d0f0e7a25f200dc6570d8e00b46398d071a6217843348d1e8027003c0008003192a353c6c98d271e82308c776400f8de61bc4341801300020074338802f001e004c000802b003500be37986f11a6500ae33589270de21bcc37b8b03070207fc32b843b005603ac3638d311c1a00dc4be802f1be615bc45e402f8dea1bdc4f189708057381c6f38d2704ee00dc5ed875f0eca446c3e18c8300ca37dc0268cbe80371bc437986f70ce2003c0ff80130cae0004335868b0056102c00d8de6805700bc32b86f30de21a2c20580471be600ac6f0400f80260004007801d992a19ac0238ca0801f004c000800f1bce19ac0238df2801f19ac009865700021bcc378868b0816003c00d801d1bc200e4015c7b724be1d9c5ed401d808e004a00dc0031e821bc437b8e071baa09dc01880451b5e0ccc17f83051b8e065c671400f80061c94007826d009a006c6938df7006e45345ed401b808e34c46ff803717b6058c69740138cae000400187251b2631f4338866b01ce362c6ce8415003600ac657803f04ce07640438d7f218a0c146c18cd30506065c018801d0026361a01fc003000219c46c58d930036343c016c6f30de21bdc030402b8006364c00d8d0f0de61bc439286f7010a09b4030401b80061bcc37886f7001e32cc02581ff1b0e00cc65782450119004e0268d8e801f014c65940019e8e11040008f4709d22f62000cf4700021bcc378800f1a5610b40498682801f00b47a3840b001e000402b807d086e00bc009803f0036000c3928267223644a402d80550de203945ed8eed00561d946a18d350f861d645f18247054a14c46ab87430c32119c53a405b9a0e344468540559b1634e46c38395011d004e0008f47001e00b402b807d086e00bc009803f81f62392009c01300371d7c01f4013852610dc205911b00aa004c6b38d6b0eb22f8c1ca8c830a6235dc1f88d6f035e12cc0419011003635ea02ac40b1a3e346c6418be31a4634b4041839e8027446c02a840b0006073402d8d8b1b0e0e543ac80130a6214dc07f8cd3061601ca02dc40b0de20394138824700d21d943e182a307022c0a02bc65700ed00b637886f3005a195c341402d9e8e10b46468437191200046398c99000631f400786f30daa1b44378802d18ee2bac14b87f908161d646418be30ad6324464e84ef035e4092016c00118e6003c00186f30de21c9437b808b1902))) (q (ReplayFast.packedGroup 5 0x6a004c5e90046166c0068008801717a42eb80230b360034009800b0fb900260228008802717a400280230b3641f2008c1f50eba17a4025800c801f014c0274005800a19fc382802300da1c640078d550baa21541788d5516822b1c6fa8021019a12e41c88169006e00e400f400f8cfe00f400780230e3201140368013002a004400c8001008a000c2268017003714840bf805d009d006633f803d001e008c00980150e3201140088001000611340368521009e005c0bf8006802f000483b813c802b19fc000803d008a008c38c800f0026000c226803b092d004e2958022800f0124030816a8007000c003400f9986008a002c67f000a00f4011800b808a1c64004d15d0739001633f800522ba1c7c1ce8055010e022419c40058e461c7c37280010cfe1c64267915d000a11340358ab2800b1c6421986e30cf619fc382840900d210bc060800b226e47fc33c4003800639bc0318fc6800701bc0308e70800317a400080670b1e00140008121000646740e140038006002434240038b1e00043838a510a0a047404a83ff000614f439185c305c600ba001c58f00021c1c52883ff012a141408e811b02460024002852d20060ddc6ca915f00fe020c064882b0ac2016c0018c7a8013002433d8fab0d021c1c2c7800500021414091811b14a20104426802b059203140148cb88013163c002909b000300242c7800500022bec5b140018012163c000868122ba19ec3148015000a0acc7d5870f0a0a0f6c1e686450ca22a44555919b004e32e400e8b2c80130004282800900b20f4c572801300020164581800f0376005a009c3d5079a0f4c038804d085e1a243168033119a0dca004cafd1db1001e7e58e7500ca3f4a000c70f002a141400081210246046c0048c1b0002001c2c682d48013021c01f905b0141000600080090b9e163c0028b628013402c000c0750b1e0014000800911a61cec482400980ea0024000858f000a0c9a004c0750a7a005c00486e3212e005428a868500321a72004c01500ea163c0ff853d18f62cec02880050a0a002403c836480131c3c009400180ea14f41da8015010e000436586270cc20b6c3e586ad0011004e015801d074224fa004c7150c81000600080750b1e001454380750a7a0ed42c78005002a021c0758d150761000603a853d00a2163c002870f002a021c2828c7b0bf6002459d811903fe00040d68d05078e137421382b302fe004c2fc856308ca44d493086b9008600b46f8802500e5000600a80750b1e07fc00481190a7a1c3c59d85fb00a2001404385050032006c34282b3000201fc04080cb100a0096012889b114a228c11688a8804b) (q (ReplayFast.packedGroup 2 0x45728005073a149c83e802c800317a4011800101ea1c64003806d006900062f4800700da008c000859b000a003483084050e3201145a08002800f17a4011859b00da1c640028009000e01ec27840078bd2008c2cd915d001a011438c800500160004001844d1546003c2f480010b36000c226817f000e) (ReplayFast.packedGroup 0 0xeb0e6e017c0af8011025217a401187190bd2008c2cd800d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41421 : (runProg 6 (evenMask 217) (s41421,get4 s41421 0) p41421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s41421 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7823,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5170 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1813,Z5800,Z1813,Z1813⟩,⟨(R Z2448 u127 127),Z6672,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R u116 Z2706 116),Z6851,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4672 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5512,Z1373,Z1373⟩,⟨(R u57 Z2089 57),Z6280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7251,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5088 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1606,Z5663,Z1606,Z1606⟩,⟨(R u12 Z2257 12),Z6496,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1839 u52 52),(R Z5822 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2501 u128 128),Z6727,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z294,Z4248,Z294,Z294⟩,⟨Z1202,(R Z5402 u127 127),Z1202,Z1202⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨Z2826,Z6877,Z2826,Z2826⟩⟩,⟨⟨(R u74 Z485 74),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u12 Z1410 12),(R Z5550 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u74 Z2166 74),Z6376,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u126 Z3197 126),Z7274,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5107 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5692 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2291 u76 76),Z6534,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3495,Z7681,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),Z5224,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u116 Z1861 116),(R (R Z5847 u117 117) u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6798,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4396,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z6084,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6976,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z5052 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5583 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2213,Z6416,Z2213,Z2213⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7502,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5130 u20 20) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1735,(R Z5734 u117 117),Z1735,Z1735⟩,⟨Z2345,Z6574,Z2345,Z2345⟩,⟨Z3547,Z7736,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z5267 u127 127),Z1118,Z1118⟩,⟨Z1902,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1902,Z1902⟩,⟨(R Z2634 u52 52),Z6821,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4608 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5485 u120 120),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2054,Z6212,Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z7204,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R (R (R Z5069 u20 20) u84 84) u117 117),Z621,Z621⟩,⟨Z1577,Z5632,Z1577,Z1577⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5150 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨Z2404,Z6626,Z2404,Z2404⟩,⟨Z3610,Z7759,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,Z7833,(R u1 Z11 1)⟩,⟨Z932,(R (R (R Z5174 u20 20) u84 84) u117 117),Z932,Z932⟩,⟨Z1817,(R Z5807 u117 117),Z1817,Z1817⟩,⟨(R Z2452 u127 127),Z6688,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z262,(R (R (R Z4175 u20 20) u84 84) u117 117),Z262,Z262⟩,⟨(R u71 Z1163 71),(R Z5349 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6858,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4706 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1379,(R Z5520 u127 127),Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z6352,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7256,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R (R Z5092 u20 20) u84 84),(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨Z1637,(R Z5671 u127 127),Z1637,Z1637⟩,⟨(R u12 Z2262 12),Z6504,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3433,Z7639,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1034,Z1034⟩,⟨Z1848,(R Z5831 u127 127),Z1848,Z1848⟩,⟨(R u57 Z2516 57),Z6756,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z298,(R Z4312 u127 127),Z298,Z298⟩,⟨(R Z1207 u20 20),Z5418,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6905,Z2834,Z2834⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4953,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1424,Z5561,Z1424,Z1424⟩,⟨(R u74 Z2175 74),Z6384,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z3207 126),Z7283,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5699 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2295,Z6544,Z2295,Z2295⟩,⟨Z3501,Z7696,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3806,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1079,(R Z5234 u127 127),Z1079,Z1079⟩,⟨Z1866,(R (R Z5851 u120 120) u127 127),Z1866,Z1866⟩,⟨Z2593,Z6802,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z324 71),(R Z4409 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z5438,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z2898 64),Z6993,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5056 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1495 u94 94),Z5590,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2220,Z6424,Z2220,Z2220⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨Z811,(R (R Z5136 u20 20) u84 84),Z811,Z811⟩,⟨Z1743,(R Z5739 u117 117),Z1743,Z1743⟩,⟨(R u126 Z2380 126),Z6584,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z7742,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),Z5285,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1921 u117 117),Z5956,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2645 116),Z6834,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4630,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1336 u94 94),(R Z5493 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2061,Z6224,Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z7217,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,(R (R Z5073 u20 20) u84 84),Z631,Z631⟩,⟨Z1581,(R Z5640 u120 120),Z1581,Z1581⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5155 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R Z5782 u127 127),Z1765,Z1765⟩,⟨Z2417,Z6636,Z2417,Z2417⟩,⟨Z3632,Z7765,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z5178 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,(R Z5812 u117 117),Z1822,Z1822⟩,⟨(R u64 Z2462 64),Z6708,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z269,(R (R (R Z4180 u20 20) u84 84) u120 120),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5382,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨(R (R Z2740 u54 54) u61 61),Z6864,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4724 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5531 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2125 121),Z6360,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7264,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5096 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5677 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2273,Z6512,Z2273,Z2273⟩,⟨Z3446,Z7648,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨(R u116 Z1852 116),(R Z5835 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2542 121),Z6760,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4340,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),Z5422,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2842,Z6912,Z2842,Z2842⟩⟩,⟨⟨(R u12 Z496 12),(R Z5001 u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1443 u76 76),(R Z5569 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2189,Z6398,Z2189,Z2189⟩,⟨(R u64 Z3221 64),Z7325,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5121 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1704 65),(R (R Z5704 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6554,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3833,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1103,(R Z5246 u127 127),Z1103,Z1103⟩,⟨Z1885,(R (R Z5861 u120 120) u127 127),Z1885,Z1885⟩,⟨(R u116 Z2602 116),Z6810,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4420 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6188,Z2036,Z2036⟩,⟨(R u121 Z2949 121),Z7000,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,(R (R Z5060 u20 20) u84 84),Z599,Z599⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨Z2225,Z6432,Z2225,Z2225⟩,⟨Z3321,Z7527,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5142 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5752 u127 127),Z1750,Z1750⟩,⟨(R u126 Z2388 126),Z6604,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,Z7747,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4128 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R u116 Z2649 116),Z6841,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4644,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1349,(R Z5500 u120 120),Z1349,Z1349⟩,⟨(R Z2077 u120 120),Z6248,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7226,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z647,(R (R Z5078 u20 20) u84 84),Z647,Z647⟩,⟨Z1590,(R (R Z5647 u117 117) u120 120),Z1590,Z1590⟩,⟨(R u12 Z2246 12),Z6472,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3378,Z7594,Z3378,Z3378⟩⟩,⟨⟨Z897,(R (R (R Z5162 u20 20) u84 84) u120 120),Z897,Z897⟩,⟨Z1788,(R (R Z5787 u120 120) u127 127),Z1788,Z1788⟩,⟨Z2426,Z6644,Z2426,Z2426⟩,⟨Z3642,Z7772,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R (R (R Z5182 u20 20) u84 84) u127 127),Z961,Z961⟩,⟨Z1829,Z5818,Z1829,Z1829⟩,⟨(R u80 Z2489 80),Z6723,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z289,(R (R (R Z4188 u20 20) u84 84) u127 127),Z289,Z289⟩,⟨Z1177,Z5390,Z1177,Z1177⟩,⟨Z1973,Z6014,Z1973,Z1973⟩,⟨(R u126 Z2816 126),Z6869,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4732 u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1394,(R Z5538 u117 117),Z1394,Z1394⟩,⟨(R (R Z2157 u46 46) u58 58),Z6368,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7268,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5100 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5683 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2280,Z6520,Z2280,Z2280⟩,⟨Z3456,Z7660,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,Z5220,Z1060,Z1060⟩,⟨Z1857,Z5841,Z1857,Z1857⟩,⟨Z2560,Z6778,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z4380,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5427 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z6072,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6954,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z535,(R Z5047 u117 117),Z535,Z535⟩,⟨Z1459,(R Z5578 u120 120),Z1459,Z1459⟩,⟨Z2200,Z6406,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7357,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1724,(R Z5721 u117 117),Z1724,Z1724⟩,⟨Z2334,Z6566,Z2334,Z2334⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,Z5258,Z1109,Z1109⟩,⟨Z1895,(R Z5866 u120 120),Z1895,Z1895⟩,⟨Z2625,Z6814,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z332 71),Z4484,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5473,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2047,Z6196,Z2047,Z2047⟩,⟨(R u121 Z2953 121),Z7175,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z612,(R (R Z5064 u20 20) u84 84),Z612,Z612⟩,⟨Z1560,(R Z5624 u127 127),Z1560,Z1560⟩,⟨Z2233,Z6440,Z2233,Z2233⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5146 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z5760 u127 127),Z1757,Z1757⟩,⟨(R u126 Z2394 126),Z6614,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z7753,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4148 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5304 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5980,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2665,Z6845,Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4662 u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1364,(R (R Z5507 u120 120) u127 127),Z1364,Z1364⟩,⟨(R Z2081 u120 120),Z6264,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3029 57),Z7238,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,(R (R (R Z5084 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨(R Z1602 u127 127),(R Z5652 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2252 12),Z6484,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨Z909,(R (R Z5166 u20 20) u84 84),Z909,Z909⟩,⟨Z1793,Z5794,Z1793,Z1793⟩,⟨Z2432,Z6656,Z2432,Z2432⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z7824,(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1814,(R Z5801 u127 127),Z1814,Z1814⟩,⟨Z2449,Z6676,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4172 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5324 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6852,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4688,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,Z5513,Z1374,Z1374⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7252,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5089 u20 20) u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1611,Z5665,Z1611,Z1611⟩,⟨(R u12 Z2258 12),Z6498,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z969,Z969⟩,⟨Z1845,(R Z5827 u127 127),Z1845,Z1845⟩,⟨Z2507,Z6730,Z2507,Z2507⟩⟩,⟨⟨Z295,Z4260,Z295,Z295⟩,⟨(R Z1203 u20 20),(R (R Z5412 u117 117) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z6028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z6880,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u12 Z1413 12),Z5551,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u74 Z2169 74),Z6378,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 Z3198 126),Z7278,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5108 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5694 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2292 u76 76),Z6536,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3801,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1075 u117 117),Z5227,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1862,(R Z5848 u117 117),Z1862,Z1862⟩,⟨(R u116 Z2587 116),Z6799,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4402,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5434,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z6088,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2886 64),Z6978,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5053 u117 117) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1484,(R Z5584 u120 120),Z1484,Z1484⟩,⟨Z2215,Z6418,Z2215,Z2215⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7503,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5131 u20 20) u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1737,(R Z5735 u120 120),Z1737,Z1737⟩,⟨Z2346,Z6576,Z2346,Z2346⟩,⟨Z3550,Z7737,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨(R Z1918 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2640 116),Z6824,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4616,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u74 Z1317 74),(R Z5487 u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2055,Z6214,Z2055,Z2055⟩,⟨(R u121 Z2958 121),Z7210,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z623,(R (R (R Z5070 u20 20) u84 84) u120 120),Z623,Z623⟩,⟨Z1578,(R Z5635 u120 120),Z1578,Z1578⟩,⟨Z2239,Z6456,Z2239,Z2239⟩,⟨Z3353,Z7578,Z3353,Z3353⟩⟩,⟨⟨Z859,(R (R Z5151 u20 20) u84 84),Z859,Z859⟩,⟨Z1762,(R Z5773 u127 127),Z1762,Z1762⟩,⟨Z2407,Z6628,Z2407,Z2407⟩,⟨Z3613,Z7760,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7834,(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R Z5808 u120 120),Z1818,Z1818⟩,⟨(R Z2453 u127 127),Z6692,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z265,(R (R (R Z4176 u20 20) u84 84) u117 117),Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z5351 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6859,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4707 u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1384,Z5524,Z1384,Z1384⟩,⟨(R u121 Z2119 121),Z6354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7257,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5093 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1638 80),Z5672,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2269,Z6506,Z2269,Z2269⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R (R Z5191 u20 20) u84 84) u120 120) u127 127),Z1038,Z1038⟩,⟨Z1849,(R (R Z5832 u117 117) u120 120),Z1849,Z1849⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4313,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1208 u20 20),Z5419,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6906,Z2836,Z2836⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4994,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1427,(R Z5562 u117 117),Z1427,Z1427⟩,⟨(R u74 Z2177 74),Z6386,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7286,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5701 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2308,Z6546,Z2308,Z2308⟩,⟨Z3503,Z7701,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5235,Z1082,Z1082⟩,⟨Z1871,(R Z5852 u127 127),Z1871,Z1871⟩,⟨Z2596,Z6805,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),(R Z4412 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z5439 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2024,Z6178,Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6995,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5057 u20 20) u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1496 u94 94),(R Z5595 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2222,Z6426,Z2222,Z2222⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5749 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2382 126),Z6588,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,Z7743,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4121 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5289 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1922 u117 117),Z5962,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2646 116),Z6835,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4631,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5495 u117 117),Z1341,Z1341⟩,⟨Z2067,Z6232,Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z7218,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R (R Z5075 u20 20) u84 84),Z635,Z635⟩,⟨Z1582,(R Z5643 u117 117),Z1582,Z1582⟩,⟨Z2243,Z6466,Z2243,Z2243⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R (R Z5783 u117 117) u120 120),Z1773,Z1773⟩,⟨Z2418,Z6638,Z2418,Z2418⟩,⟨Z3633,Z7767,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R (R Z5179 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨Z1823,(R (R Z5813 u117 117) u127 127),Z1823,Z1823⟩,⟨(R u80 Z2484 80),Z6717,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z270,(R (R Z4184 u20 20) u84 84),Z270,Z270⟩,⟨(R u71 Z1172 71),Z5383,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R (R Z2741 u54 54) u61 61),Z6865,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4725 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5533,Z1391,Z1391⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3090 64),Z7265,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5097 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨Z2274,Z6514,Z2274,Z2274⟩,⟨Z3447,Z7649,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1047,Z5212,Z1047,Z1047⟩,⟨Z1853,(R (R Z5836 u120 120) u127 127),Z1853,Z1853⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4356 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5423,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z6062,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,Z6913,Z2849,Z2849⟩⟩,⟨⟨(R u12 Z499 12),Z5010,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5571 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2194,Z6400,Z2194,Z2194⟩,⟨Z3231,Z7334,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1706,(R Z5705 u120 120),Z1706,Z1706⟩,⟨(R (R Z2320 u46 46) u61 61),Z6556,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7713,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5255 u120 120),Z1105,Z1105⟩,⟨Z1888,(R Z5862 u127 127),Z1888,Z1888⟩,⟨Z2605,Z6811,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z329 71),Z4448,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5463 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R u121 Z2950 121),Z7005,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z602,(R (R Z5061 u20 20) u84 84),Z602,Z602⟩,⟨Z1554,(R Z5616 u127 127),Z1554,Z1554⟩,⟨Z2226,Z6434,Z2226,Z2226⟩,⟨Z3322,Z7530,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5143 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5754,Z1752,Z1752⟩,⟨(R u126 Z2390 126),Z6608,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3585,Z7749,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4132 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z5974,Z1928,Z1928⟩,⟨Z2655,Z6842,Z2655,Z2655⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4645 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1355,(R Z5502 u127 127),Z1355,Z1355⟩,⟨Z2078,Z6252,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7227,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z649,(R (R Z5080 u20 20) u84 84),Z649,Z649⟩,⟨Z1591,(R (R Z5649 u117 117) u127 127),Z1591,Z1591⟩,⟨Z2248,Z6476,Z2248,Z2248⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩,⟨⟨Z899,(R (R Z5163 u20 20) u84 84),Z899,Z899⟩,⟨Z1789,(R Z5788 u127 127),Z1789,Z1789⟩,⟨Z2427,Z6650,Z2427,Z2427⟩,⟨Z3644,Z7777,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,(R Z5819 u117 117),Z1831,Z1831⟩,⟨(R u80 Z2493 80),Z6724,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z291,Z4192,Z291,Z291⟩,⟨Z1182,(R Z5396 u127 127),Z1182,Z1182⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z6873,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4904 u20 20) u84 84),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u12 Z1397 12),(R Z5539 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6370,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7269,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z5686 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2282,Z6524,Z2282,Z2282⟩,⟨Z3488,Z7662,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5221 u127 127),Z1070,Z1070⟩,⟨(R u116 Z1858 116),(R Z5842 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6793,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4388,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5428 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),Z6076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6955,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z538,(R Z5048 u120 120),Z538,Z538⟩,⟨Z1461,(R Z5580 u127 127),Z1461,Z1461⟩,⟨Z2207,Z6408,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7358,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5127 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1726,(R Z5724 u127 127),Z1726,Z1726⟩,⟨Z2336,Z6568,Z2336,Z2336⟩,⟨Z3534,Z7733,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,Z5260,Z1112,Z1112⟩,⟨Z1897,(R (R Z5867 u120 120) u127 127),Z1897,Z1897⟩,⟨Z2629,Z6817,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z333 71),(R Z4500 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5480 u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2048,Z6200,Z2048,Z2048⟩,⟨(R u121 Z2954 121),Z7176,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z615,(R (R Z5065 u20 20) u84 84),Z615,Z615⟩,⟨Z1566,(R Z5628 u117 117),Z1566,Z1566⟩,⟨Z2234,Z6446,Z2234,Z2234⟩,⟨Z3328,Z7548,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5761,Z1758,Z1758⟩,⟨Z2396,Z6616,Z2396,Z2396⟩,⟨Z3595,Z7754,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4152 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5310 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R u116 Z2694 116),Z6847,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4664 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1365,Z5509,Z1365,Z1365⟩,⟨(R Z2082 u120 120),Z6268,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3030 57),Z7244,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R Z5085 u20 20) u84 84) u120 120),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R Z5659 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2253,Z6490,Z2253,Z2253⟩,⟨Z3386,Z7604,Z3386,Z3386⟩⟩,⟨⟨Z910,(R (R Z5167 u20 20) u84 84),Z910,Z910⟩,⟨Z1799,(R Z5795 u127 127),Z1799,Z1799⟩,⟨Z2434,Z6660,Z2434,Z2434⟩,⟨Z3651,Z7800,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,Z7829,(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R (R Z5172 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,(R Z5803 u117 117),Z1815,Z1815⟩,⟨(R Z2450 u127 127),Z6680,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4173 u20 20) u84 84) u117 117),Z247,Z247⟩,⟨(R u71 Z1158 71),Z5340,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6856,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4692 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨(R u121 Z2112 121),Z6292,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7253,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z5090 u20 20) u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u64 Z1615 64),(R Z5668 u117 117),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u12 Z2260 12),Z6500,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3428,Z7623,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨Z1846,(R Z5828 u117 117),Z1846,Z1846⟩,⟨(R u57 Z2509 57),Z6752,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z4264,Z296,Z296⟩,⟨(R Z1205 u20 20),(R (R Z5414 u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6882,Z2828,Z2828⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4926,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R Z1416 u20 20),(R Z5558 u127 127),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u74 Z2171 74),Z6380,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3204 126),Z7279,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5110 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5697 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2293 u76 76),Z6538,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3498,Z7689,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5231 u117 117),Z1076,Z1076⟩,⟨(R u116 Z1863 116),(R (R Z5849 u117 117) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2589 116),Z6800,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4404,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z5435,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),Z6092,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2887 64),Z6983,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z545,(R Z5054 u120 120),Z545,Z545⟩,⟨Z1485,(R (R Z5585 u120 120) u127 127),Z1485,Z1485⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7507,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5132 u20 20) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1739,Z5736,Z1739,Z1739⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨Z3563,Z7740,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z1123 u94 94),Z5277,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1919,(R (R Z5872 u120 120) u127 127),Z1919,Z1919⟩,⟨(R u116 Z2642 116),Z6828,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4620 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u74 Z1322 74),(R Z5490 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2056,Z6216,Z2056,Z2056⟩,⟨(R u121 Z2959 121),Z7211,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,(R (R Z5071 u20 20) u84 84),Z625,Z625⟩,⟨Z1579,Z5636,Z1579,Z1579⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩,⟨⟨Z864,(R (R (R Z5153 u20 20) u84 84) u117 117),Z864,Z864⟩,⟨Z1763,(R Z5778 u127 127),Z1763,Z1763⟩,⟨Z2413,Z6632,Z2413,Z2413⟩,⟨Z3615,Z7762,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7839,(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5176 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R Z5810 u127 127),Z1819,Z1819⟩,⟨Z2454,Z6698,Z2454,Z2454⟩⟩,⟨⟨Z267,(R (R (R Z4178 u20 20) u84 84) u120 120),Z267,Z267⟩,⟨(R u71 Z1167 71),Z5355,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,Z6002,Z1963,Z1963⟩,⟨Z2735,Z6860,Z2735,Z2735⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4716 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1388,Z5527,Z1388,Z1388⟩,⟨(R u121 Z2121 121),Z6356,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z7259,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z5094 u20 20) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u80 Z1640 80),Z5673,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2270,Z6508,Z2270,Z2270⟩,⟨Z3443,Z7645,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1041,Z1041⟩,⟨(R u116 Z1850 116),(R Z5833 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2535 121),Z6758,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4316,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,Z5420,Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z6909,Z2837,Z2837⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4995,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1433,(R Z5563 u120 120),Z1433,Z1433⟩,⟨(R u74 Z2180 74),Z6390,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 Z3219 64),Z7289,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5115 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R (R Z5702 u117 117) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2310,Z6548,Z2310,Z2310⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨Z1876,(R Z5853 u117 117),Z1876,Z1876⟩,⟨(R u116 Z2598 116),Z6806,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4416,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z5442 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6996,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5058 u20 20) u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1497 u94 94),(R Z5597 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2223,Z6428,Z2223,Z2223⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5138 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5750 u120 120),Z1746,Z1746⟩,⟨(R u126 Z2384 126),Z6592,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,Z7744,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4123 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),Z5290,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1923 u117 117),Z5964,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2647 116),Z6838,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4636 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1346,(R Z5498 u127 127),Z1346,Z1346⟩,⟨Z2071,Z6240,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7221,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,(R (R Z5076 u20 20) u84 84),Z644,Z644⟩,⟨Z1584,(R Z5644 u120 120),Z1584,Z1584⟩,⟨Z2244,Z6468,Z2244,Z2244⟩,⟨Z3375,Z7592,Z3375,Z3375⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5158 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1779,(R Z5784 u117 117),Z1779,Z1779⟩,⟨Z2423,Z6640,Z2423,Z2423⟩,⟨Z3635,Z7769,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R (R (R Z5180 u20 20) u84 84) u120 120),Z956,Z956⟩,⟨Z1825,(R (R Z5815 u120 120) u127 127),Z1825,Z1825⟩,⟨Z2485,Z6719,Z2485,Z2485⟩⟩,⟨⟨Z271,(R (R (R Z4186 u20 20) u84 84) u127 127),Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5387 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨(R (R Z2744 u54 54) u61 61),Z6866,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4726 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5534,Z1392,Z1392⟩,⟨Z2131,Z6364,Z2131,Z2131⟩,⟨(R u116 Z3105 116),Z7266,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5679 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2276,Z6516,Z2276,Z2276⟩,⟨Z3449,Z7651,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z5214,Z1049,Z1049⟩,⟨(R u116 Z1854 116),(R Z5837 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2548 121),Z6769,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4364,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5424,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z6064,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z6920,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z503 12),(R Z5032 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5576 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7342,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1712,(R (R Z5706 u120 120) u127 127),Z1712,Z1712⟩,⟨Z2323,Z6558,Z2323,Z2323⟩,⟨Z3521,Z7714,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,Z5256,Z1106,Z1106⟩,⟨Z1893,(R (R Z5863 u117 117) u120 120),Z1893,Z1893⟩,⟨Z2611,Z6812,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z330 71),Z4464,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z5468,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z6192,Z2042,Z2042⟩,⟨(R u121 Z2951 121),Z7018,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z606,(R (R Z5062 u20 20) u84 84),Z606,Z606⟩,⟨Z1556,Z5617,Z1556,Z1556⟩,⟨Z2228,Z6436,Z2228,Z2228⟩,⟨Z3323,Z7535,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z5757 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2391 126),Z6610,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,Z7750,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4136 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5976,Z1931,Z1931⟩,⟨Z2658,Z6843,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),(R Z4646 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5503 u117 117) u120 120),Z1358,Z1358⟩,⟨(R Z2079 u120 120),Z6256,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7228,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z650,(R (R Z5081 u20 20) u84 84),Z650,Z650⟩,⟨Z1600,(R Z5650 u120 120),Z1600,Z1600⟩,⟨(R u12 Z2249 12),Z6480,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,Z7598,Z3382,Z3382⟩⟩,⟨⟨Z907,(R (R (R Z5164 u20 20) u84 84) u127 127),Z907,Z907⟩,⟨Z1790,(R Z5792 u117 117),Z1790,Z1790⟩,⟨Z2428,Z6652,Z2428,Z2428⟩,⟨Z3645,Z7778,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,(R Z5820 u120 120),Z1833,Z1833⟩,⟨(R u80 Z2495 80),Z6725,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z292,Z4197,Z292,Z292⟩,⟨Z1196,(R Z5399 u117 117),Z1196,Z1196⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨(R (R Z2821 u117 117) u120 120),Z6874,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4909 u20 20) u84 84),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u12 Z1404 12),Z5540,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6372,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7271,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5102 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1677 1),(R Z5690 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2285,Z6530,Z2285,Z2285⟩,⟨Z3489,Z7668,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),Z5222,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1859,(R Z5844 u120 120),Z1859,Z1859⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4390,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5430 u127 127),Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z6080,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6961,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z5050 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5581 u117 117) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2210,Z6410,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7359,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5128 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨Z2342,Z6570,Z2342,Z2342⟩,⟨Z3545,Z7734,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨Z1898,(R Z5868 u127 127),Z1898,Z1898⟩,⟨Z2630,Z6818,Z2630,Z2630⟩⟩,⟨⟨Z334,Z4524,Z334,Z334⟩,⟨(R (R Z1312 u10 10) u58 58),Z5481,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2052,Z6204,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z7178,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,(R (R Z5066 u20 20) u84 84),Z618,Z618⟩,⟨Z1569,(R Z5629 u120 120),Z1569,Z1569⟩,⟨Z2236,Z6448,Z2236,Z2236⟩,⟨Z3333,Z7557,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5148 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,(R Z5770 u117 117),Z1759,Z1759⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨Z3608,Z7755,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4164 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5311 u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1952,Z5986,Z1952,Z1952⟩,⟨(R u116 Z2695 116),Z6848,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,Z5510,Z1370,Z1370⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7249,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R Z5086 u20 20) u84 84),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z5661,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2254,Z6492,Z2254,Z2254⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1805,(R Z5798 u117 117),Z1805,Z1805⟩,⟨Z2438,Z6664,Z2438,Z2438⟩,⟨Z3653,Z7808,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z7831,(R u1 Z10 1)⟩,⟨Z917,(R (R Z5173 u20 20) u84 84),Z917,Z917⟩,⟨Z1816,(R Z5806 u127 127),Z1816,Z1816⟩,⟨(R Z2451 u127 127),Z6686,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z259,(R (R (R Z4174 u20 20) u84 84) u117 117),Z259,Z259⟩,⟨(R u71 Z1161 71),Z5345,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1959,Z5996,Z1959,Z1959⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6857,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4699 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1378,(R Z5517 u117 117),Z1378,Z1378⟩,⟨(R u121 Z2115 121),Z6350,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z7254,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R (R Z5091 u20 20) u84 84),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5670,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u12 Z2261 12),Z6502,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3430,Z7634,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1847 116),(R Z5829 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2512 57),Z6754,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,Z4308,Z297,Z297⟩,⟨Z1206,(R (R Z5416 u120 120) u127 127),Z1206,Z1206⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6903,Z2830,Z2830⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4929,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1421,Z5559,Z1421,Z1421⟩,⟨Z2173,Z6382,Z2173,Z2173⟩,⟨(R u126 Z3205 126),Z7280,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5698 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2294 u76 76),Z6542,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3500,Z7692,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5232 u120 120),Z1077,Z1077⟩,⟨(R u116 Z1864 116),(R Z5850 u120 120),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2590 116),Z6801,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z5436,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6100,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z6988,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5055 u120 120) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1490,(R Z5586 u127 127),Z1490,Z1490⟩,⟨Z2219,Z6422,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7508,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1740,(R Z5737 u127 127),Z1740,Z1740⟩,⟨(R u126 Z2377 126),Z6582,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,Z7741,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4076,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1124 u94 94),Z5283,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1920 u117 117),Z5954,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2643 116),Z6829,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4624,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u74 Z1328 74),(R Z5491 u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2058,Z6220,Z2058,Z2058⟩,⟨(R u121 Z2960 121),Z7212,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z628,(R (R (R Z5072 u20 20) u84 84) u127 127),Z628,Z628⟩,⟨Z1580,(R Z5637 u127 127),Z1580,Z1580⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩,⟨⟨Z882,(R (R (R Z5154 u20 20) u84 84) u120 120),Z882,Z882⟩,⟨Z1764,(R Z5780 u120 120),Z1764,Z1764⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3620,Z7763,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7845,(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,(R (R Z5811 u117 117) u120 120),Z1820,Z1820⟩,⟨Z2459,Z6700,Z2459,Z2459⟩⟩,⟨⟨Z268,(R (R (R Z4179 u20 20) u84 84) u120 120),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5360 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,Z6004,Z1966,Z1966⟩,⟨Z2738,Z6862,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4720 u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5528 u117 117),Z1389,Z1389⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7261,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R (R Z5095 u20 20) u84 84),Z705,Z705⟩,⟨(R u80 Z1649 80),(R Z5676 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2271,Z6510,Z2271,Z2271⟩,⟨Z3445,Z7647,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3755,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5208,Z1044,Z1044⟩,⟨Z1851,(R (R Z5834 u117 117) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2541 121),Z6759,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4328,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,Z5421,Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6911,Z2839,Z2839⟩⟩,⟨⟨Z493,(R Z4998 u117 117),Z493,Z493⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5565 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2183,Z6392,Z2183,Z2183⟩,⟨(R u64 Z3220 64),Z7322,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5119 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5703 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6550,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z7707,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3830,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5242,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5860 u120 120),Z1879,Z1879⟩,⟨(R u116 Z2599 116),Z6808,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4418 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5453 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,Z6184,Z2031,Z2031⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6997,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u16 16),(R (R Z5059 u20 20) u84 84),(R (R u12 (R Z569 u10 10) 12) u16 16),(R (R u12 (R Z569 u10 10) 12) u16 16)⟩,⟨(R Z1498 u94 94),(R Z5614 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2224,Z6430,Z2224,Z2224⟩,⟨Z3320,Z7525,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5141 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5751 u120 120) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2386 126),Z6600,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,Z7745,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4124 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z5291 u127 127),Z1129,Z1129⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u116 Z2648 116),Z6840,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4640 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1347,(R Z5499 u117 117),Z1347,Z1347⟩,⟨Z2074,Z6244,Z2074,Z2074⟩,⟨(R u121 Z2964 121),Z7223,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z646,(R (R Z5077 u20 20) u84 84),Z646,Z646⟩,⟨Z1585,(R Z5646 u127 127),Z1585,Z1585⟩,⟨Z2245,Z6470,Z2245,Z2245⟩,⟨Z3376,Z7593,Z3376,Z3376⟩⟩,⟨⟨Z895,(R (R Z5160 u20 20) u84 84),Z895,Z895⟩,⟨Z1787,(R Z5786 u120 120),Z1787,Z1787⟩,⟨Z2425,Z6642,Z2425,Z2425⟩,⟨Z3641,Z7771,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R Z5181 u20 20) u84 84),Z958,Z958⟩,⟨Z1827,(R Z5816 u127 127),Z1827,Z1827⟩,⟨(R u80 Z2487 80),Z6720,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z288,(R (R (R Z4187 u20 20) u84 84) u127 127),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5389 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨(R u126 Z2815 126),Z6868,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4728 u120 120) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1393,Z5537,Z1393,Z1393⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨(R u116 Z3106 116),Z7267,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2279,Z6518,Z2279,Z2279⟩,⟨Z3454,Z7659,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R Z5219 u120 120),Z1054,Z1054⟩,⟨(R u116 Z1856 116),(R Z5840 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2556 u117 117),Z6774,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4376,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u120 120),Z5426,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2007 71),Z6068,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6950,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z5046 u127 127),Z519,Z519⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5577 u117 117),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7354,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5125 u20 20) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1723,Z5718,Z1723,Z1723⟩,⟨Z2332,Z6560,Z2332,Z2332⟩,⟨Z3522,Z7723,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5257 u127 127),Z1108,Z1108⟩,⟨Z1894,(R Z5864 u117 117),Z1894,Z1894⟩,⟨Z2613,Z6813,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z4472,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R Z5472 u127 127),Z1288,Z1288⟩,⟨Z2044,Z6194,Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z7027,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,(R (R Z5063 u20 20) u84 84),Z609,Z609⟩,⟨Z1557,(R Z5622 u120 120),Z1557,Z1557⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨Z3325,Z7539,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5759,Z1756,Z1756⟩,⟨(R u126 Z2393 126),Z6612,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z7751,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5297 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2659,Z6844,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),(R Z4648 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,(R (R Z5505 u117 117) u127 127),Z1361,Z1361⟩,⟨(R Z2080 u120 120),Z6260,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7234,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z651,(R (R Z5083 u20 20) u84 84),Z651,Z651⟩,⟨(R Z1601 u127 127),(R (R Z5651 u120 120) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u12 Z2251 12),Z6482,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,Z7599,Z3384,Z3384⟩⟩,⟨⟨Z908,(R (R Z5165 u20 20) u84 84),Z908,Z908⟩,⟨Z1791,(R Z5793 u120 120),Z1791,Z1791⟩,⟨Z2429,Z6654,Z2429,Z2429⟩,⟨Z3647,Z7798,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5185 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5821,Z1836,Z1836⟩,⟨(R u80 Z2498 80),Z6726,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z293,Z4208,Z293,Z293⟩,⟨Z1197,(R Z5400 u120 120),Z1197,Z1197⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z484 74),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u12 Z1406 12),(R Z5541 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6374,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7273,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5106 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1678 1),Z5691,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2290 u76 76),Z6532,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3493,Z7678,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),Z5223,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u116 Z1860 116),(R Z5846 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6795,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4392,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z5431,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z6082,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6973,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5051 u117 117) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5582 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2212,Z6412,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7491,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5129 u20 20) u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1734,(R Z5731 u127 127),Z1734,Z1734⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,⟨Z3546,Z7735,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z5266,Z1115,Z1115⟩,⟨Z1899,(R (R Z5869 u117 117) u120 120),Z1899,Z1899⟩,⟨Z2632,Z6819,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5484 u117 117),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2053,Z6208,Z2053,Z2053⟩,⟨(R u121 Z2956 121),Z7203,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R (R Z5068 u20 20) u84 84),Z620,Z620⟩,⟨Z1574,(R Z5631 u127 127),Z1574,Z1574⟩,⟨Z2237,Z6450,Z2237,Z2237⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5149 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R Z5771 u120 120),Z1760,Z1760⟩,⟨Z2402,Z6620,Z2402,Z2402⟩,⟨Z3609,Z7756,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4168 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1953,Z5988,Z1953,Z1953⟩,⟨(R u116 Z2700 116),Z6849,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z387,(R Z4670 u127 127),Z387,Z387⟩,⟨Z1372,Z5511,Z1372,Z1372⟩,⟨(R u57 Z2086 57),Z6276,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7250,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R Z1605 u127 127),(R Z5662 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2255 12),Z6494,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3390,Z7607,Z3390,Z3390⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5169 u20 20) u84 84) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1808,(R Z5799 u120 120),Z1808,Z1808⟩,⟨Z2440,Z6670,Z2440,Z2440⟩,⟨Z3661,Z7809,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41421 ok41421)
