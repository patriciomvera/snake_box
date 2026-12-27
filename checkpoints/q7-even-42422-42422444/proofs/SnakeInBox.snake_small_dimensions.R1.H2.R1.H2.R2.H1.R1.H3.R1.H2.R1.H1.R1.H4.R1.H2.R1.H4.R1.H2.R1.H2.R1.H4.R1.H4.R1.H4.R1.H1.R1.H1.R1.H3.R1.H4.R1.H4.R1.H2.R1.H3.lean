import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s28094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 1053968765970890854) (lf 6644080675) (lf 6644080675)) (node (lf 106115557105825) (lf 8412724213885960978504) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 828753601639006240) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 1008889888743620632) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 8855446045267516456984) (lf 102816082665643) (lf 102816082665643)) (node (lf 4899528713) (lf 6272523563778688778248) (lf 4899528713) (lf 4899528713)) (node (lf 16175177901) (lf 8781541985277836836906) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 1080962875676033076) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 7896107282434980642868) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 765686709349597192) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 12550660251) (lf 1008916276754251848) (lf 12550660251) (lf 12550660251)) (node (lf 9150449853405433594008) (lf 9150611981338590085174) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769369) (lf 101164465717260) (lf 66526963769369) (lf 66526963769369)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 7895981166252251250712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 8634058128869695373398) (lf 15235326147) (lf 15235326147)) (node (lf 7449927719) (lf 828753601907441700) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155205) (lf 837764097751072812) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 6124994647185017716744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994831) (lf 108863999901766) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220741) (lf 981884783653765174) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 8634058110177997701172) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1071957875511640072) (lf 132506252353681) (lf 132506252353681)) (lf 17248936127)) (node (node (lf 87971266199692) (lf 1026938369496236043) (lf 87971266199692) (lf 87971266199692)) (node (lf 846779546229620890) (lf 8412679170193105797178) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 828747003898052630) (lf 1826911) (lf 1826911)) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9150395792063801491480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 8634085152666482901082) (lf 13490495621) (lf 13490495621)) (node (lf 8121016421) (lf 891802892078989348) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433759) (lf 1035922479140667403) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 8855401020266358947884) (lf 3288719399) (lf 3288719399)) (node (lf 15906513099) (lf 7453178234893030866952) (lf 15906513099) (lf 15906513099)) (node (lf 1153054011731837136) (lf 999907975236354118) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7896026205551489900678) (lf 900822189115768890) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 9150639001836842729524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1720516) (lf 1071931485487562760) (lf 1720516) (lf 1720516)) (lf 17249018081)) (node (node (lf 12819112095) (lf 1080983766396960858) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 7896107289032050409536) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070879) (lf 792716003695263766) (lf 14967070879) (lf 14967070879)) (lf 3391789))) (node (node (node (lf 1237127) (lf 136348502523915) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 8412616101106624823320) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023060679) (lf 9150621011627589025888) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 999890383050309670) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 9150620983040286703660) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 8191093033839028895752) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 101715094462613) (lf 900825487650652224) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8043744286519220420662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 6272640659568023879692) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 12953329823) (lf 1117015861950873696) (lf 12953329823) (lf 12953329823)) (node (lf 7084410014100092207262) (lf 8855473088855513284672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709957996704) (lf 909809594007109654) (lf 123709957996704) (lf 123709957996704)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 141300197630113) (lf 9150593976835685220424) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 855785095008075808) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 1053925884748972056) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 8855464059666025971736) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166948361) (lf 7305541231908302716936) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 101166881636400) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029701) (lf 1116991671687872523) (lf 29138736029701) (lf 29138736029701)) (node (lf 8855301943827497320592) (lf 8486403092794760036404) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101206735) (lf 7010555456314998652936) (lf 15101206735) (lf 15101206735)) (lf 206716307161176)) (node (node (lf 14698373275) (lf 1026930672914726923) (lf 14698373275) (lf 14698373275)) (node (lf 1414164371814629418) (lf 9150639002936354357302) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 8781541968785162420236) (lf 6107521051) (lf 6107521051)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 9150359763266782461976) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 8634085150467459645526) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7010528450110397169700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 864785695783780396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 7379562415175108132908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 7010438362724686807048) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 122058139484248) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 1026920777309929483) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 8486511179185817124916) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151171) (lf 7305793433487435923464) (lf 5839151171) (lf 5839151171)) (lf 16577716415)) (node (node (lf 103364831641740) (lf 1080981567642140758) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 6125057705276382412822) (lf 53332690001951) (lf 53332690001951)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 9150404799263056248856) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613957) (lf 8634103167064992415834) (lf 1613957) (lf 1613957)) (node (lf 8121016393) (lf 7305676356389798494246) (lf 8121016393) (lf 8121016393))) (node (node (lf 1140957193) (lf 1080958477897957420) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8486484153190006341676) (lf 4228243495) (lf 4228243495)) (node (lf 15906463885) (lf 828750301493461000) (lf 15906463885) (lf 15906463885)) (lf 1153054011731607728)) (node (node (lf 13745439023113) (lf 1026922978682372154) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 1605780) (lf 6051225687487578062860) (lf 1605780) (lf 1605780)) (lf 17248821441)) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 8855337980866691924032) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 909828289865531414) (lf 1843297) (lf 1843297)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 819738704125280280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 9150485864056349065240) (lf 101166882275464) (lf 101166882275464)) (node (lf 8486466157489772093574) (lf 8634112179761805312100) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411765419) (lf 7453277332776530870314) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 981883683873701940) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8043600170231632674868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 828753600028393480) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 101715094446217) (lf 1026926277217255488) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 8855401025763917086774) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 828755799320117260) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 10805780625) (lf 1035953265466703883) (lf 10805780625) (lf 10805780625)) (node (lf 175926223028256) (lf 9150666030031676768320) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 6493992588950267789338) (lf 1859683) (lf 1859683)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1117021359509012586) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 9150611991234194735176) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741859012) (lf 999900283084193824) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1206973497100812292) (lf 1116976278524854279) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633859947400709554314) (lf 9150666008041444212760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 8781280757807751200776) (lf 5436416009) (lf 5436416009)) (node (lf 132507192090855) (lf 891809489148756016) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220755) (lf 837769595577647158) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 8781442887394336833544) (lf 15101206729) (lf 15101206729)) (lf 17181909176)) (node (node (lf 12684894363) (lf 1053952273028038728) (lf 12684894363) (lf 12684894363)) (node (lf 103916399583387) (lf 7896107285733515526202) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 7379508360984463310872) (lf 12148056197) (lf 12148056197)) (node (lf 11953940559313576148996) (lf 8634103164865969160278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 8781415881189735350308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 963864887317676076) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 7896107278036934131756) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 5903651732698609958920) (lf 14698537163) (lf 14698537163)) (node (lf 7584210993) (lf 7674737355146901635140) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615582834835) (lf 1053942377691824182) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 8486529193584326639668) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (lf 140753998954686)) (node (node (lf 2080595991) (lf 1026940568519524359) (lf 2080595991) (lf 2080595991)) (node (lf 1581245) (lf 9150593969139103825978) (lf 1581245) (lf 1581245)) (node (lf 15101321435) (lf 738672808166719510) (lf 15101321435) (lf 15101321435)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 9150422813661565763608) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 9150621008329054142554) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098313) (lf 909828290939273254) (lf 8121098313) (lf 8121098313))) (node (node (lf 2214731785) (lf 819754097288069172) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 15906414733) (lf 8191075019440519381000) (lf 15906414733) (lf 15906414733)) (lf 811059)) (node (node (lf 48929945346057) (lf 1035930175722176523) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 8043645207327418089526) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 7305604284502109274124) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 8412697187890150195264) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 1071957876451164182) (lf 6510223393) (lf 6510223393)) (lf 3424565))) (node (node (node (lf 13490004101) (lf 864774700399067160) (lf 13490004101) (lf 13490004101)) (node (lf 58827026571307) (lf 8634040080386325397528) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166964805) (lf 9150639028225121796196) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 891813892698193962) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 1026919680147488820) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 7379535397975390371892) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 747672310840082440) (lf 14966989007) (lf 14966989007)) (lf 7986667575)) (node (node (lf 828746454143238280) (lf 1035933474257109003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8855419040162426601526) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348809) (lf 765688908372852748) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 15100813457) (lf 1080989262411497479) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421873) (lf 8486466154184659615816) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 828755800259641370) (lf 7181459523) (lf 7181459523)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1117024657037197323) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 8855491107652069310536) (lf 6644392003) (lf 6644392003)) (node (lf 129757741613220) (lf 7674737335355692335136) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 11611021453) (lf 810742494416699403) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 8633886968994110799916) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7305577260705321746440) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194343) (lf 909831590682116158) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253525) (lf 900819990092513334) (lf 1253525) (lf 1253525)) (node (lf 12148170899) (lf 8855401024664405458996) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 909828288926007304) (lf 15101206673) (lf 15101206673)) (lf 17181802684)) (node (node (lf 10805747853) (lf 1117002668079775816) (lf 10805747853) (lf 10805747853)) (node (lf 102816351084699) (lf 8486403096093294919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 7305793440084505690132) (lf 122060489179290) (lf 122060489179290)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8412526029114077249560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8855491115348650704982) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 792723700276658212) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 8855337969871575646252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772377291) (lf 6493947543058389352456) (lf 15772377291) (lf 15772377291)) (node (lf 141303419363537) (lf 936856480538820676) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782210711) (lf 1116992772206690358) (lf 118209782210711) (lf 118209782210711)) (node (lf 846776247694688404) (lf 8634112153373526245428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 909801897425715208) (lf 14430134419) (lf 14430134419)) (lf 2105585)) (node (node (lf 6375596055) (lf 1035947770123173978) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8855473085556978401338) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 6494019608349008805910) (lf 15101321375) (lf 15101321375)) (lf 3244331))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 9150449835259330035736) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 8634103170363527299168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 7453340380972290916390) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 837768496066019380) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8486529189186280128556) (lf 16040452267) (lf 16040452267)) (node (lf 129755929673868) (lf 828752500516749320) (lf 129755929673868) (lf 129755929673868)) (lf 2023635)) (node (node (lf 10330573015638421454868) (lf 1080966172666970123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 828752500785184780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443)) (node (node (lf 53330676293657) (lf 1053965467167572064) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 8486529200181396406336) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 7674737329858134196246) (lf 123710025113761) (lf 123710025113761)) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 963853892201398296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 8855419023669752184856) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436416071) (lf 9150666053121420951658) (lf 5436416071) (lf 5436416071)) (node (lf 1941739) (lf 7453340383171314171946) (lf 1941739) (lf 1941739))) (node (node (lf 14161191059) (lf 1035926877187244043) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 8265006135112823734324) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 828755799051681800) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 10404224882845061103626) (lf 1116998268757737483) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 8855446061760190873654) (lf 16711622837) (lf 16711622837)) (node (lf 48934106505241) (lf 792710506137124876) (lf 48934106505241) (lf 48934106505241)) (lf 3244301)) (node (node (lf 123708011454609) (lf 1117018060974129252) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 8412697192288196706376) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 855785094605422618) (lf 15369789635) (lf 15369789635)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1080990363466727526) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 8486511190180933402696) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 747685504979615776) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 1026904286984699928) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 9150593950447406153752) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 6493884492663606050824) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 8781559999676346351658) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 1080962874132037643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 8043681235024925491252) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 8191120055436793167880) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943)) (node (node (lf 14698143899) (lf 1008916277022687304) (lf 14698143899) (lf 14698143899)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 7305793435686459179020) (lf 66526426767385) (lf 66526426767385)) (lf 3260687))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8043555118842196099096) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 8855419057754612645974) (lf 13624729795) (lf 13624729795)) (node (lf 7986798663) (lf 7010510435711887654948) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988677) (lf 837764092583575563) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458404) (lf 7379535393577343860780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514207752328) (lf 6272568599774962565128) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411994799) (lf 999907981276201030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1482901) (lf 1008906378532012043) (lf 1482901) (lf 1482901)) (node (lf 12550824083) (lf 8855419039062914973748) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 7305766411889671651336) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17248805055)) (node (node (lf 103364831690900) (lf 1026938372113596502) (lf 103364831690900) (lf 103364831690900)) (node (lf 855786745484361882) (lf 8855401027962940342330) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 828750302432985110) (lf 53332690034775) (lf 53332690034775)) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 7379517368183718068248) (lf 12282290339) (lf 12282290339)) (node (lf 15369576645) (lf 8855446081551400173658) (lf 15369576645) (lf 15369576645)) (node (lf 6913040457) (lf 6494019617145101828134) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 14027415693) (lf 693629115311538184) (lf 14027415693) (lf 14027415693)) (node (lf 1153054011731837104) (lf 1071965570348023878) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026205551422750854) (lf 963872583899070522) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 9150666023434607001652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1720468) (lf 6272568601973985820684) (lf 1720468) (lf 1720468)) (lf 17249018049)) (node (node (lf 14966595743) (lf 1080983766665396314) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 8043681241621995257920) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038159) (lf 8781442895090918227990) (lf 14967038159) (lf 14967038159)) (lf 3440941))) (node (node (node (lf 1368199) (lf 774702708119928856) (lf 1368199) (lf 1368199)) (node (lf 101166882275492) (lf 8486403077401597247512) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023044291) (lf 8855491120846208843872) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245323) (lf 828759099868315690) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715081) (lf 900818886352863243) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 8781388844198808289288) (lf 6375989323) (lf 6375989323)) (lf 135255098540210)) (node (node (lf 101715631349911) (lf 900825487919087680) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 7010510422517748121612) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 15100813471) (lf 1117015860944044043) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 9150620994035402981440) (lf 1581121) (lf 1581121)) (node (lf 140752589668512) (lf 936831191771381782) (lf 140752589668512) (lf 140752589668512)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 8486529204579442917448) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806309) (lf 891813892027105312) (lf 6778806309) (lf 6778806309))) (node (node (lf 1663115) (lf 1053925885017407512) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 9150611964845915668504) (lf 129205167055019) (lf 129205167055019)) (node (lf 4899512329) (lf 7453115184498247565320) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929895) (lf 7305766433879904206896) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1243006692703223812) (lf 1116991672963498036) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1466419) (lf 8633977045384704884788) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 7305703361494888349704) (lf 16174948559) (lf 16174948559)) (lf 17181909238)) (node (node (lf 8043618172539877081226) (lf 1026930675532202056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 9150666024534118629430) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 828744804740546580) (lf 52232909840411) (lf 52232909840411)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 6715425574329711493144) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 8855446079352376918102) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 7305676355290286866468) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 900814492534374444) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8043645201829859950636) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 7305586267904576503816) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 130854232637528) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 1026920779927552054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 8634085131775761973300) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839151123) (lf 7674728314962298044424) (lf 5839151123) (lf 5839151123)) (lf 16040845503)) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 1548475) (lf 8412724206189379584058) (lf 1548475) (lf 1548475)) (node (lf 52232909938767) (lf 6272631657866327261206) (lf 52232909938767) (lf 52232909938767)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7379535382582227583000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 8855464095949909688410) (lf 15369543813) (lf 15369543813)) (node (lf 8121098341) (lf 8781415882289246978086) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8634058105779951190060) (lf 7449468967) (lf 7449468967)) (node (lf 15906513093) (lf 7010483398720960593928) (lf 15906513093) (lf 15906513093)) (lf 1153054011597390000)) (node (node (lf 48929945346069) (lf 1026922976333217803) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 8855274924974350483510) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 6272586616372495335436) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 9150485886046581620800) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338129) (lf 936849887629803542) (lf 6510338129) (lf 6510338129)) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 819738698689216523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166882259080) (lf 8043744270026546003992) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486466157489704943750) (lf 8855473108646722584676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690250) (lf 792726998811541546) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 981883684142137396) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 8264961099116549947444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 7010510420318724866056) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 101715631349897) (lf 1026926274868150283) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526455) (lf 8412697182392592056374) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 7010528436916257636364) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 12953329817) (lf 1035953267949748324) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047604256) (lf 8043744296414825070664) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 6272640667264605274138) (lf 6913040483) (lf 6913040483)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1117021358502264843) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 8634112164368642523208) (lf 5033730115) (lf 5033730115)) (node (lf 129757741858980) (lf 7305766425083811184672) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 9887652990688889487364) (lf 1116976279532273688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695816810634) (lf 7379508371979579588652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5973286921) (lf 5534689829625983565832) (lf 5973286921) (lf 5973286921)) (node (lf 16175194347) (lf 8781541988576371720240) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925139) (lf 864791193073483830) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 855785093397463048) (lf 16174948553) (lf 16174948553)) (lf 2105581)) (node (node (lf 10403094669) (lf 1080973870792310856) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276715) (lf 8043681238323460374586) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 720657310145576980) (lf 122610245001371) (lf 122610245001371)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 7896017195049270280216) (lf 15369412773) (lf 15369412773)) (node (lf 13490495683) (lf 8855464093750886432854) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846534) (lf 828759099465662500) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 963864887586111532) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8043681230626878980140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 6051225685288554807304) (lf 15772278987) (lf 15772278987)) (node (lf 62129856716849) (lf 891820484265033796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 1080963975187660854) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 8634103146174271488052) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 891787498916200456) (lf 1728659) (lf 1728659)) (lf 140753462083774)) (node (node (lf 4228112411) (lf 1026940570868416602) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 8486529196882861523002) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 7010510428015306260502) (lf 15101321431) (lf 15101321431)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 7379562404179991855128) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 9150639022727563657306) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445350457416) (lf 101166210547750) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 3288473609) (lf 819754091852234763) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8634085127377715462188) (lf 16040468655) (lf 16040468655)) (node (lf 129756332376260) (lf 6125057697579801018376) (lf 129756332376260) (lf 129756332376260)) (lf 679987)) (node (node (lf 18143619751945) (lf 1035930178205564986) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 8412580088802280210486) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 6272613637970259607564) (lf 52232641470535) (lf 52232641470535)) (lf 3227907)) (node (node (lf 35736342749209) (lf 1026943869671735392) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9150566950839874437184) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 7305766419586253045782) (lf 53332287299617) (lf 53332287299617)) (lf 3473717))) (node (node (node (lf 10268844169) (lf 864774700667502616) (lf 10268844169) (lf 10268844169)) (node (lf 32438613270563) (lf 8855401009271242670104) (lf 32438613270563) (lf 32438613270563)) (node (lf 4899528773) (lf 9150666049822886068324) (lf 4899528773) (lf 4899528773)) (node (lf 1071985919098699946) (lf 909828291207708714) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 1026919677798285323) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 8264979113515059462196) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 8191102041038283653128) (lf 16040730831) (lf 16040730831)) (lf 2040055)) (node (node (lf 828750302635278472) (lf 1035933476740448320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 8781415867995595816972) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 15101075617) (lf 1080989263955099748) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421857) (lf 8634040106774604464200) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459491) (lf 7010528444612839030810) (lf 7181459491) (lf 7181459491)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1117024658312331376) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9150639012831959007304) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 891800693055733792) (lf 1892455) (lf 1892455))) (node (node (lf 1187981) (lf 810742500255236140) (lf 1187981) (lf 1187981)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194319) (lf 104465953390654) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 963870384875814966) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 8265123228703135580212) (lf 12550856883) (lf 12550856883)) (node (lf 16174948497) (lf 936849886690279432) (lf 16174948497) (lf 16174948497)) (lf 17249001695)) (node (node (lf 12684894357) (lf 981902375571374166) (lf 12684894357) (lf 12684894357)) (node (lf 855787295844221098) (lf 8855337977568157040698) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410617757850) (lf 7674737328758622568468) (lf 120410617757850) (lf 120410617757850)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8486313005409049673752) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 9150639020528540401750) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 855785095276511268) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 1008900883859898412) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 9150485875051465343020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129207314768067) (lf 828747002958528520) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 909835982286176326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6715326495144419672198) (lf 1116992771199516683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163456660) (lf 8855473082258443518004) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698569923) (lf 8191264170624869285896) (lf 14698569923) (lf 14698569923)) (lf 2105569)) (node (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 9150620990736868098106) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099727) (lf 7305676347593705472022) (lf 122610245099727) (lf 122610245099727)) (lf 3260715))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 7896107267041817853976) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 8855464099248444571744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 7305793449980110340134) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 864790093561856052) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 8855464070661142249516) (lf 12819226791) (lf 12819226791)) (node (lf 129756332327052) (lf 7010501413119470108680) (lf 129756332327052) (lf 129756332327052)) (lf 2023603)) (node (node (lf 10330573011789929414664) (lf 1080966174479351866) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 8412616117599299239990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 7010501415318493364236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 53330676293649) (lf 1053965467436007520) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325087) (lf 8634103152771341254720) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 891795195497594902) (lf 141302345490593) (lf 141302345490593)) (lf 3408183))) (node (node (node (lf 1138699) (lf 981868290710913048) (lf 1138699) (lf 1138699)) (node (lf 58827831861283) (lf 9150566928849641881624) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120453641) (lf 5682227753418909384712) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 8781532978078582079530) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403111059) (lf 1035926879670681652) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8412580087702768582708) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 7010528434717234380808) (lf 14966972615) (lf 14966972615)) (lf 2023655)) (node (node (lf 10404368998033136959498) (lf 1116998270033264704) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526425) (lf 9150593966940080570422) (lf 12953526425) (lf 12953526425)) (node (lf 66526426882073) (lf 8781442889593360089100) (lf 66526426882073) (lf 66526426882073)) (lf 3293453)) (node (node (lf 8265006124671624741008) (lf 1117018059967332363) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744817) (lf 8486484168583169130568) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 101165405241370) (lf 15369789603) (lf 15369789603)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 1080990361923141643) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695665) (lf 8634085142770878251080) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 828755800662294560) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 1026904287253135384) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 8486529178191163850776) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120437257) (lf 828739306377019400) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 855785096081817648) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 1080962875944468532) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8265042163909842763828) (lf 16174686353) (lf 16174686353)) (node (lf 12396644407632502259728) (lf 8781415865796572561416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577650871)) (node (node (lf 12550627475) (lf 1026930672914726919) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115739) (lf 9150620988537844842550) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8264916047727113371672) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 9150566962934502342742) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 6494019616045590200356) (lf 6912794663) (lf 6912794663))) (node (node (lf 1417357) (lf 837764098019508268) (lf 1417357) (lf 1417357)) (node (lf 1351106279510458380) (lf 8412553061706957799468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362699792520) (lf 6493929528659879837704) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943823) (lf 111063023157322) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 1008906381418037302) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 9150566944242804670516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 7453340364479616499720) (lf 1728595) (lf 1728595)) (lf 16577847519)) (node (node (lf 103364831690892) (lf 1035945571099918422) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953559227) (lf 8412697184591615311930) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034767) (lf 7305631311597431685142) (lf 53332690034767) (lf 53332690034767)) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 8412535036313332006936) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 9150593986731289870426) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098343) (lf 828755801064947750) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 1053936880133685292) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8265123224305089069100) (lf 4228243499) (lf 4228243499)) (node (lf 15906463941) (lf 6125039683181291503624) (lf 15906463941) (lf 15906463941)) (node (lf 1085498367919390896) (lf 8781650087062056714310) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 981886982677020730) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 7379535399074901999670) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14094467220) (lf 828744804203675660) (lf 14094467220) (lf 14094467220)) (lf 17248952545)) (node (node (lf 10671579287) (lf 1117012562409111559) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 8412616123096857378880) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038111) (lf 855785094336987158) (lf 14967038111) (lf 14967038111)) (lf 3457325))) (node (node (node (lf 1630343) (lf 810731504870522904) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 8633977029991542095896) (lf 96768164659336) (lf 96768164659336)) (node (lf 7896134315035445444742) (lf 9150639026026098540640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407546245291) (lf 7010555475006696325162) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456905) (lf 900818890849321012) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 6272640657369000624136) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 88520954912905) (lf 963875882433953856) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 8412679167994082541622) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 7305658327697637818380) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3547567)) (node (node (lf 123705863954585) (lf 1117015862219309152) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356162593) (lf 8855491103254022799424) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 999881586957287446) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 8634103157169387765832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1603336999258325028) (lf 936849888300892192) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 1080947482513244184) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8855473066865280729112) (lf 129205167022243) (lf 129205167022243)) (node (lf 5973352521) (lf 630578720528236552) (lf 5973352521) (lf 5973352521)) (node (lf 13503521126143398363182) (lf 7453340386469849055280) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876947) (lf 837769595309211702) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 8855337974269622157364) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 792708307113869320) (lf 123709085573321) (lf 123709085573321)) (lf 140754200477880)) (node (node (lf 10805797013) (lf 1035937874518523976) (lf 10805797013) (lf 10805797013)) (node (lf 1414162721943142426) (lf 8412580091001303466042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 675621313871790100) (lf 50033349713947) (lf 50033349713947)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 6862999526919656341528) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 7453250307880231714852) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 900814488306286603) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 8412580083304722071596) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175256455500754599946) (lf 675614716802023432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 891817185730150462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517438318590189256710) (lf 1035927978913873974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 8855446060660679245876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761491) (lf 882780299661443080) (lf 1761491) (lf 1761491)) (lf 140753999085790)) (node (node (lf 2214846487) (lf 1117010364661170262) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 8486511182484352008250) (lf 12953559221) (lf 12953559221)) (node (lf 12913148743045081579550) (lf 828752501456273430) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 8412553050711841521688) (lf 11879637157) (lf 11879637157)) (node (lf 15369543813) (lf 9150612001129799385178) (lf 15369543813) (lf 15369543813)) (node (lf 7584129097) (lf 8781442903887011250214) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855419034664868462636) (lf 7449600047) (lf 7449600047)) (node (lf 14027366541) (lf 7305631303900850290696) (lf 14027366541) (lf 14027366541)) (lf 974947)) (node (node (lf 18143619768329) (lf 1026922978950807610) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 6493947545257412608012) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 14966579351) (lf 1026943867054456839) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 8412679173491640680512) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338081) (lf 101165136805910) (lf 6510338081) (lf 6510338081)) (lf 3375413))) (node (node (node (lf 9740205138888510980100) (lf 837753102634795032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690218) (lf 8781442906086034505770) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 8412535051706494795828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 6789122479188201341064) (lf 1026926277485690944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 8486484158687564480566) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553853078) (lf 7305676342096147333132) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 15100813465) (lf 1053967666190827620) (lf 15100813465) (lf 15100813465)) (node (lf 175926222913568) (lf 8265105225299742343240) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 7010510430214329516058) (lf 7181475939) (lf 7181475939)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8855473093253559795784) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 855771896036704288) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1206988890464952330) (lf 1116976279800709144) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8633913990596238000266) (lf 8264952087519248678956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 5903624711100845686792) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090831) (lf 8781560002974881234992) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 864791188308672523) (lf 10268876933) (lf 10268876933)) (node (lf 12550840499) (lf 8412679166894570913844) (lf 12550840499) (lf 12550840499)) (node (lf 14027399313) (lf 882806691161735176) (lf 14027399313) (lf 14027399313)) (lf 2105533)) (node (node (lf 12684845205) (lf 1080973871060746312) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276699) (lf 8265042167208377647162) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 855785094202769428) (lf 122060489244874) (lf 122060489244874)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 8043591147639215128600) (lf 15369281669) (lf 15369281669)) (node (lf 13490495683) (lf 9150611998930776129622) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 7010555471708161441828) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 981879285827190828) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 8265042159511796252716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 6125012661583527231496) (lf 14698504387) (lf 14698504387)) (node (lf 7583965233) (lf 8191246189211708604484) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782161559) (lf 1080963973643681803) (lf 118209782161559) (lf 118209782161559)) (node (lf 846777897163571364) (lf 8855464075059188760628) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 8191246156226359771144) (lf 14698602707) (lf 14698602707)) (lf 135255903944894)) (node (node (lf 6375596059) (lf 1026940568519524363) (lf 6375596059) (lf 6375596059)) (node (lf 1548469) (lf 8855464078357723643962) (lf 1548469) (lf 1548469)) (node (lf 123710025162911) (lf 7305658333195195957270) (lf 123710025162911) (lf 123710025162911)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 7896071238244798824472) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 9150666044325327929434) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361844068057160) (lf 999900283486847014) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 5435957257) (lf 837768495797583924) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 114362766885004) (lf 6272631650169745866760) (lf 114362766885004) (lf 114362766885004)) (lf 1666396739890462770)) (node (node (lf 48929945329673) (lf 1053944576446644282) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 7896107283534492270646) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 7305631306099873546252) (lf 47834326425623) (lf 47834326425623)) (lf 3252619)) (node (node (lf 35736342700049) (lf 1035951068658057312) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575583) (lf 8412724209487914467392) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738332016672) (lf 855766398478565398) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506485))) (node (node (node (lf 13490069641) (lf 900803497418096664) (lf 13490069641) (lf 13490069641)) (node (lf 58826892337187) (lf 9150548914451132366872) (lf 58826892337187) (lf 58826892337187)) (node (lf 40136939708425) (lf 9150639029324633423974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 101166478983210) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 1026919680415924276) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8412553066105004310580) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 8781397851398063046664) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 828750302635262088) (lf 1080969472745799744) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526453) (lf 8412724203990356328502) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 7010555458514021908492) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 123705863905425) (lf 1080989262411497483) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389105) (lf 8855401035659521736776) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7010555466210603302938) (lf 15504023779) (lf 15504023779)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 6641602569237720039448) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 9150666034429723279432) (lf 13624713411) (lf 13624713411)) (node (lf 6913024071) (lf 999887084515426336) (lf 6913024071) (lf 6913024071))) (node (node (lf 11611021453) (lf 819749693805658123) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699792580) (lf 666607517547266056) (lf 114362699792580) (lf 114362699792580)) (node (lf 16175194287) (lf 1071961177267748926) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147957909) (lf 963870381587218443) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 8412697181293080428596) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353737) (lf 101164197281800) (lf 132506252353737) (lf 132506252353737)) (lf 17249001663)) (node (node (lf 12684894349) (lf 1008923973335646294) (lf 12684894349) (lf 12684894349)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 891794095985967124) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 8633886957998994522136) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646789) (lf 9150666042126304673878) (lf 1646789) (lf 1646789)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 8265105209906579554348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478159274122) (lf 7010456377123196321800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057660081) (lf 936857580050448454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7895918115861830975622) (lf 1116992772475125814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 9150620987438333214772) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 936823495189987336) (lf 14698569875) (lf 14698569875)) (lf 2105537)) (node (node (lf 10805829787) (lf 1035947770391609434) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244527) (lf 9150639005135377612858) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070935) (lf 828759098526138390) (lf 14967070935) (lf 14967070935)) (lf 3309867))) (node (node (node (lf 581639) (lf 83571943604235) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 8043681219631762702360) (lf 12416491657) (lf 12416491657)) (node (lf 127007083520195) (lf 9150612004428334268512) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 7674737338654227218470) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 7305649318299359805448) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 10330573015638421454856) (lf 1116994970222805003) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 8855337975369133785142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 7453223273088327909388) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326211)) (node (node (lf 10625756950164884619280) (lf 1080987064931844192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819292335) (lf 8855464081656258527296) (lf 12819292335) (lf 12819292335)) (node (lf 141302345375905) (lf 8191246163922941165590) (lf 141302345375905) (lf 141302345375905)) (lf 3522871))) (node (node (node (lf 106507) (lf 981868290979348504) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8412724187497681911832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286983) (lf 6051162634893771505672) (lf 5973286983) (lf 5973286983)) (node (lf 16175177957) (lf 7674737340853250474026) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1053941277911760948) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8633941016587685855284) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 7305676339897124077576) (lf 16040714439) (lf 16040714439)) (lf 2023639)) (node (node (lf 85232590957989897410068490) (lf 963880280480464968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 8486529194683838267446) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 855785093665898508) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744801) (lf 8855419050058031251528) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772475619) (lf 7305766421785276301338) (lf 15772475619) (lf 15772475619)) (lf 3211591))))) (node (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 1080990363735162982) (lf 6644097059) (lf 6644097059)) (node (lf 141300197695649) (lf 8855446071655795523656) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 7305703374689027883040) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 1035911486239457304) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 8634103130781108699160) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973286981) (lf 7010393326728413020168) (lf 5973286981) (lf 5973286981)) (node (lf 1941677) (lf 891813893100847152) (lf 1941677) (lf 1941677))) (node (node (lf 29138736029715) (lf 1116991672695062580) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607889) (lf 8412616116499787612212) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448521) (lf 828759097586614280) (lf 14027448521) (lf 14027448521)) (lf 2039929)) (node (node (lf 14698111123) (lf 1026930675263766600) (lf 14698111123) (lf 14698111123)) (node (lf 34638576050203) (lf 8855491097756464660534) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087579) (lf 891789697939456012) (lf 6376087579) (lf 6376087579)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8412490000317058220056) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 8412724221582542372950) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 828755800930730020) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 864785690750451723) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 9150422824656682041388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114362699776136) (lf 828744803935240200) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943791) (lf 114361558040656) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238247673875) (lf 1026920779659116598) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 855758701897170952) (lf 6107619411) (lf 6107619411)) (lf 16577847487)) (node (node (lf 103364428988556) (lf 1080981567373705302) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 720658409657204758) (lf 53332690001999) (lf 53332690001999)) (lf 3244321))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 8855256894083166552088) (lf 15503646887) (lf 15503646887)) (node (lf 1876165) (lf 8486529214475047567450) (lf 1876165) (lf 1876165)) (node (lf 7584145481) (lf 7010528451209908797478) (lf 7584145481) (lf 7584145481))) (node (node (lf 7600842271574581133446) (lf 1080958476085461003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 8412697176895033917484) (lf 7449468971) (lf 7449468971)) (node (lf 13624713357) (lf 6272613635771236352008) (lf 13624713357) (lf 13624713357)) (node (lf 9445818464107209818288) (lf 999910174259609674) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143619768341) (lf 1008908580441292858) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14094467220) (lf 7305586270103599759372) (lf 14094467220) (lf 14094467220)) (lf 17248952513)) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 8486403099391829803072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265145767599913156766) (lf 891813891356016662) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522861))) (node (node (node (lf 1122313) (lf 810731505138958360) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 8855337958876459368472) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 9150666047623862812768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 7305703380186586021930) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 963869285364187188) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 7379517383576880857140) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989319) (lf 6494001586253917896712) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 101715631349909) (lf 981890280943468608) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 8634040096878999814198) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 6494019602851450667020) (lf 999917328870719638) (lf 999917328870719638)) (lf 3383707)) (node (node (lf 123708011454623) (lf 1035953267681312868) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 9150639008433912496192) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589553824) (lf 6272631660065350516762) (lf 140752589553824) (lf 140752589553824)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1080992562489983082) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 8855464086054305038408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 101165807894560) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652990688889487364) (lf 1080947482781679640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 9150638986443679940632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 8190984947447971807240) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 7674737344151785357360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147925139) (lf 837769590141796363) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 9150485879449511854132) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595529) (lf 8191147077034557440008) (lf 132505178595529) (lf 132505178595529)) (lf 140754200477880)) (node (node (lf 10805797005) (lf 1035937874786959432) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559963) (lf 8855301948771138011194) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 828750302298767380) (lf 122610245066955) (lf 122610245066955)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 7084360455804573614104) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 8486529212276024311894) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 765702102512386084) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 900814492802809900) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 9150449846254446313516) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328513094792527882) (lf 8191029983444245594120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 7453376426261984362564) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 1035927979182309430) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347742228) (lf 9150593965840568942644) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 7453376393276635529224) (lf 1794259) (lf 1794259)) (lf 140753999085758)) (node (node (lf 6375612447) (lf 1008926172358901850) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 8855446063959214129210) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 7305649325995941199894) (lf 123710025195735) (lf 123710025195735)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 8855274908481676066840) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 8121000009) (lf 855785095410728998) (lf 8121000009) (lf 8121000009))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 15906513037) (lf 720650713075810312) (lf 15906513037) (lf 15906513037)) (lf 974899)) (node (node (lf 48930482233367) (lf 1035930177937129530) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 7379562420672666271798) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 7010456379322219577356) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 12953575611) (lf 8855401031261475225664) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 999900282413105174) (lf 53332690018337) (lf 53332690018337)) (lf 3391797))) (node (node (node (lf 10268778629) (lf 837753102903230488) (lf 10268778629) (lf 10268778629)) (node (lf 32438747504683) (lf 8412679151501408124952) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 8855491123045232099428) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458493610) (lf 855785095679164458) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 1008905281906409524) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 8855256909476329340980) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 720660063086346376) (lf 1035933476472012864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136902151184567) (lf 8634058111277509328950) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 7453250294686092181516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 12953329809) (lf 1053967666459263076) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421881) (lf 8412679177889687191624) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 6494019610548032061466) (lf 7181492323) (lf 7181492323)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1117024658043895920) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 9150620998433449492552) (lf 6644359235) (lf 6644359235)) (node (lf 1062975421309026468) (lf 7305793446681575456800) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731940485) (lf 810742499986800684) (lf 9731940485) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 8412526040109193527340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 828743704423596040) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 891817192172601406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147957909) (lf 864791193341919286) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 8634040095779488186420) (lf 12148170915) (lf 12148170915)) (node (lf 16175079633) (lf 891813890416492552) (lf 16175079633) (lf 16175079633)) (lf 1941693)) (node (node (lf 12684845197) (lf 1117002667811340360) (lf 12684845197) (lf 12684845197)) (node (lf 105015911211163) (lf 8412616119798322495546) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 101165002588180) (lf 122060489244826) (lf 122060489244826)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 8264952076524132401176) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 8855473100950141190230) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 7453277329477995986980) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 981879286095626284) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8412616112101741101100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246211) (lf 6272586614173472079880) (lf 15772246211) (lf 15772246211)) (node (lf 1657386792661942320) (lf 8781541999571487998020) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782145171) (lf 1080963975456096310) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571348) (lf 9150611980239078457396) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134467) (lf 8781541966586139164680) (lf 14430134467) (lf 14430134467)) (lf 2105593)) (node (node (lf 4228112407) (lf 1026940571136852058) (lf 4228112407) (lf 4228112407)) (node (lf 1548461) (lf 9150611983537613340730) (lf 1548461) (lf 1548461)) (node (lf 15101321423) (lf 747680007421476886) (lf 15101321423) (lf 15101321423)) (lf 3195179))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 8412580072309605793816) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 8486529217773582450784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 7305766428382346068006) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 837768490630152203) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376204) (lf 6493992579054663139336) (lf 129756332376204) (lf 129756332376204)) (lf 2023651)) (node (node (lf 48930482233353) (lf 1080966174210916410) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 8043681236124437119030) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 6272631652368769122316) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 53328528744465) (lf 1035951066443415563) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819325111) (lf 9150593972437638709312) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490641) (lf 7305793441184017317910) (lf 141302345490641) (lf 141302345490641)) (lf 3522869))) (node (node (node (lf 13490135177) (lf 900803497686532120) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 8412697165899917639704) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 9150666050922397696102) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726117) (lf 7305766430581369323562) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 6494019600652427411464) (lf 14966972619) (lf 14966972619)) (lf 16712130775)) (node (node (lf 1269787) (lf 1116998269764829248) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8634085132875273601078) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882121) (lf 7305703363693911605260) (lf 66526426882121) (lf 66526426882121)) (lf 3195149)) (node (node (lf 123708011454617) (lf 1080989264223535204) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 9150548940839411433544) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 8781442897289941483546) (lf 15772459235) (lf 15772459235)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 7379472332187444281368) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 8412697199984778100822) (lf 14161584323) (lf 14161584323)) (node (lf 7449927751) (lf 6272640672762163413028) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988677) (lf 819749699509993516) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 8191020976244990836744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943847) (lf 936857586492899398) (lf 16040943847) (lf 16040943847))) (node (node (lf 12147925125) (lf 981884783385329718) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 8486484157588052852788) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 999900281473581064) (lf 123709085524113) (lf 123709085524113)) (lf 17248936159)) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 12684796045) (lf 12684796045)) (node (lf 855787295844155546) (lf 8265105217603160948794) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794715) (lf 6272586621870053474326) (lf 794715) (lf 794715)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8855247886883911794712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369576645) (lf 8412724223781565628506) (lf 15369576645) (lf 15369576645)) (node (lf 7584145509) (lf 101166076330020) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8412679162496524402732) (lf 3288719403) (lf 3288719403)) (node (lf 14027415749) (lf 7305604282303086018568) (lf 14027415749) (lf 14027415749)) (node (lf 141303419117745) (lf 8191291226307494019142) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7896026202252887867526) (lf 864793392096739386) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 8855491096656953032756) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161584277) (lf 999873890375893000) (lf 14161584277) (lf 14161584277)) (lf 17249018097)) (node (node (lf 10805829783) (lf 1053962168632688730) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244511) (lf 9150666026733141884986) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 7010555464011580047382) (lf 14967070927) (lf 14967070927)) (lf 3375405))) (node (node (node (lf 1122439) (lf 109960223064075) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 8265042148516679974936) (lf 12416589961) (lf 12416589961)) (node (lf 127007486189767) (lf 8855473106447699329120) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545428901930) (lf 891803991590617126) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 864790093830291508) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 738665111585325064) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 88520954929301) (lf 1116994971498381370) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 9150485880549023481910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 738667310608580620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3449251)) (node (node (lf 10805829785) (lf 1080987065200279648) (lf 10805829785) (lf 10805829785)) (node (lf 12819292319) (lf 9150611986836148224064) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 8781541974282720559126) (lf 140752589668560) (lf 140752589668560)) (lf 3359035))) (node (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8634085116382599184408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 6124949611188743929864) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974509) (lf 891806190613872682) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 1053941278180196404) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 8855301945472603127860) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 7453250292487068925960) (lf 16040845519) (lf 16040845519)) (lf 2023607)) (node (node (lf 10671579283) (lf 981894679258415176) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 8855464076158700388406) (lf 16711622809) (lf 16711622809)) (node (lf 53332287234073) (lf 891813890684928012) (lf 53332287234073) (lf 53332287234073)) (lf 3211535)) (node (node (lf 2885984291) (lf 1053968763756265483) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 9150566955237920948296) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 828752502127362080) (lf 15504007363) (lf 15504007363)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p28094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fe23d4c8570f511b5642186d49077210436a475d90761b52006c75d00191d663ac800c8eaf1d5c00647538ea600323a7c74f00191d2e3a5800c9f37016c7cd41ab83563eea7dfc6f70e1d3c660448f189e27022478942af81120aba775c0eb1dd5092e031824a852f022414b428f81120a3a148c08905210a4e04482929daf022476b429581120a52233c06508cd04ee030813a828301840a0414380c2050a03cc05f00f104fe030813e827b018409e446980ca11a2232c06508c93be62118ef89d97018c7654fbd8e761c623d9c6830e31057e0df806102be1eca7ddc07f01e205e27dcc60300591f2606987c90f131dac42b878902153ede1538fb58fa61f1641c87c49f67034c3e44f91880e1c643418375047105963a481649ebb1d04779c6f70e151ede3a483af0a3d1e4e0d9805b06823e423bfc5d91de502a63dc87b7108a215c3c9877f015204b2235c06508d502a62d580a88fd30ea41cf47b18d261ce439943c7859206cc1c38f5d078e1ec442287e89ca339441a08dc89f63144c2694faf8eea1e7642a879c9f5b01f406682a10072023a7d5c0ef028e04aa7d4c1bf018d3e9e230856a9db3022476c40e7808e039a120c05b04813e960768fa389e2031a7d0c2f1018d20c617980c68f1b20c43c6478f8f1e21543c3810a8ff71fec3b44f9f86e20d6a7cec0850116135a7cdc2c31eb93da63fe880790ae201a77fc0a91dfe04b225ec08b097900061a08000812700bc049475581a613843aa4f6181a6139c31287548e9b1d34047477d81521df442a876900d920f602b814d02591d5624080570ea91ed63be80a88ee33d84120400990b220f436a400180ae000440887b5047e00240018f688003015c3b8879700013e667b887a08f4b003405487a50e9d1ef640887bc9f2f082415c48058fd620123a6c74d015120263bf80a88a0b02a428288090ef93e5616986c09f273e341f64f9181e604aa13ec38704f93e3e040827c8fc321643f0477b8f7a20443bd4f8d8fe2212e426884a8f0b1e140544f8b828e0caa7c4c30f06551fb61f387df8fda1f7a7c3cf4f06513e160f9840e9f07145c3634f81861e0ca27bfc4f3018d3df61878f7c9eb709fc05487a50f6d1db6422876c8f93016c7ad42ed8f920bb27bec32904260e2a7bdc85b0fbd3de620e84da81c714440fd40438086038a7adc03100d11dde42b877685d73d6c1754f77885e15023e5c08100b6080c3e5827f0f5e1ffe42b87b68f5b016c3e5475b815202443a6c77d10aa1dd2002c7ad0f6a1d343ad8769100600123c0c78101511d56054877d0f021d343aa87690ffe0016002806c9eeb21143ff4f738f6a204440147cb8406090222dc4150aae116a000c069000204aa174c08f05d21ddc42b87ca8f071e0c0544f71908a1e4a77fc793108a1e023c1c7831dfe04aa002c00508b13dbe21d86109edb21543c7475180b21d427acc059006603440a6806901523d643b447a390621e8a7b5c8550f591e7e42b879e8ff721543fd47a590ae1dfa3a8c0f301521df43bf87810e9a1d443aa87a50f3e1e4c0ee817b0b4604b23d9c0f502751e563ca88310f653da609580690f1e21543b44f6790ae1e227afc0891ebd3bde0458ef69ecb1d6c3da4f6383e61792413c859104d3d863da80a90eb61e127afc2d705253d76101823e9eb702a43e48f5990aa1df241bc3730e191d863b088369e5f111c308418b810e062a3eec7390d321cba3b2c7650fb9084e79787de8423084410986e29e2f0ec478b4f57826a0d7a7aac09b09b53c8e79187de9ea70c3c7a8c70906563d3e42487cf90b21f3a405c52f1e851d9e4058767108e1c227a6c2df07cd3d2e1da87189e931bb422a85589e8f0c4c19b4f458a5e150a7a1c43d0a813d06082832a9e7f04142a14f3d8e7e1c3279dc73f0e153ce677d802c8fdb1d9c3f64f3783b20fa279ac1230a853cce3f687d990b61f62798c52d1e5704642a147d1874e3caa3afc7d107d21d7c3f84f2f90b61f32795c3771e553cb6186832a9e570c54794c11d066d3c9e09483449e4b167c563483f907e1b523cdc6f30e5d1d8e3b1879a9e47216c4234f2183e6179a78fc85b10153c761ce839f06420a42183c84d0fa10bd618382f5018d3c6e04d81f103493c6610b82d905213c5e0f7809b03493c5637885750252156a173c2e703aa0fb2789c2d505213c463a0870a8417082c10483a09e1f0e741d0808904120b5c14842af84120abc1474f0d879e0e72785c08b09ea108c25e4f099e1234f423c8d329e13123423e8d309e0f0bac3d688550f913c161d483a09e0713ec0e685630b8d3c0639e8165875e1c62071c05f01c6059403c480190023bfe41887949dfb02e405f802c9df7082c10686e28acf1c042b3806509ea119a77cc06509ea119277bc4f709793bd636b86dd0ad13bce2788ef18386171a777c7430e213bb6379870e9dd71764774c4f10a453b9e074830890132154404456d8ada1b642b34ee58bba1c622ebc5d70e313b8e3a48718893713bc03284950836119a073c05f01ce126c03c4ee18dd616043844edf8d0e3b761db87189db70ec438c4ed985b20a4a76bc20f051d206642c88188a3f1a1c38c450d8a1a147c0634ed58dd215ec3844ed38dd61c22768c5310a6600b2767c7090d9e0ca2766c31107760e22765c20f05aa092a764c2e50545) (q (ReplayFast.packedGroup 6 0x438638a832121bf1b8c10b83a0a1bb020415f8784a1b7016c0fe874aa1b3020c27187b4a1af03a486ac1c1018d434e2628718a1a303a4867c1c3018d433616782ab04120a3a865ce1b1d5a3a4486590ad838242b2865c40307ee3a2a864c3e91d9f1fbc3f887cf10963b3a022c04500f13056327864b1829431e32286490c82303a85cc0612171431629a90509e6b14b479a50c38bda1832860d0a5018e021c1d050bfa0763b4a85ec52d0ad542ee0a481551b8142e6032856ca16f13f43964ddf9bbe18846da50b58db61c2a3bdc29d011e1dec7c750b38e6e1c2a858c41b0a8142be0d880f302f142b616883e090af215c3bc50ab8eda1de2854c6830c21429e064802f0121429604482d7018d428e33c866ca1431d3c3b5409380d21dac3bb80929dff016477f509f80a200b284ec1ff053e3e3a84dc73b0e5942660e280fb0285421627a9084a12f0c4c1da8336a12b0c1c3f8509387920c6c1cd5083814a06a20fbc1f721053bbe1be8eeea12308ac19a508f8a6a165a846c5410dba1842845c73f1fbd42262f48660a10f19d438c50858846119a841c5e70bc610447d2840ca1031b44306507f8cfa1b2a83ec70b0dae184a83dc7d7065141e621e8548a0ef0c541d050758a5e151a839c0a520e306240d3506f888e151a836c7050add41ae3a383030d8541a63a28718a0cf14b42a15065888e1522831c43f0a9141861d68718a0bf062482ec4b90b35416e2238616a0b31f8c1838f88a0af0a1c78250558bee19aa829c4b90b2941460c48596a09f17ec0164a0b8e2e1c543604a058e8e0c0c20849e9887e136a4ebc8490e1126ee3a3871886770cec39c8a050e6e282c4dd84470c9627a24ddc33b0e76275c2cf89bb209b14bc2a05047a08e0caa825c1210a8d41262fd85f90059411e3678708a08b14bc2ca5043a0721792820c69d0d36031c81c85210bc940fe34e80c6a07b1c2481dcf8d07d140e60f881e3018d40de28b85dea06b048c19c503385ca0a92818c7c50fc940be343897187521c624a8c3ab0e311f1e3e382a691f3031c28c81f10bc9230622385408cbf0a1c336433b867601fc03e80810e320ec41da83b7075625c447c88c112a20c3c1c687e50f8a209415282df05ca281432f86c2a05b0a1c1cd502b861e0e324ffc08301021e0219dc717010601f4040867f0d0e19e43418a05118227fc4f485ed0cc220b43e382a7054a086c10f82e511f225c40918375067540a64258828a04f0bdc20550258e520e72811c4f10a42031a32fc08301021a24349865e8f0317b4330465f8cbe27fa003c05b10063dd47b28781000e0902810c08309ca1ed27bccf7909793e8e20a84810ff711643fd806c9003070c0758fa2825f01642ab845b100204ba80fc5fd0cd5407616986bb09e61ab280dc5350b29406634384d8a02f1b8c77d802d0bf208e280ac1b7068204aa7ebc5350b5e16522b1c41b0ac63f5a7ecc6771fb1404e3b4806ca02302940d24fb98c0a3ee2807c52f0b35403630386e2a0171cec29147958a260c22213c71709ad109621384250dc51e4e1da8334847f0d043c98795047d3a6641e82409ca3394474c44018812100438c50098a5a15021fdc3f107f61c62803c69b0e5940161898334a0073ed4151500189f611aa7ffc0610396031a7fec5d903f53fee1ff87189ff31bf439d85b30e613fde0e6813a9feb1b543b283449fe719e43384f339e660f9a7f8c5f70c213fbe0e582d107ea0d3c1f04fed8cea3fae349866e9f531dd4048484180c23ea235fc02f10811af635f86bd0e313fa639e872e9fcf073c1f04fe58cfe3f8e39c87189fc30f340634fa585a2073c7d24fdf8cfe1c627eec5fd0ce13f6e2968f428d2b1a540634fd98bee19c27ebc4fb08c9210642080689fab0c3c1c44fd389de11927e8c3290f9e1fbc1f34fcf83a205ba7e6c12d1eda1e1a7e5c557025d3f26087822500593e660968f9902f53f067e083e09f8f19c42fb860504713f1677d82389f871d743e64fc185ba1cb27ddc4ef08d53eae37e872c9ec3072c15bc0f502750ace15b871705653d6628986ca9ddb19e438c483b8d063b6a406c80d10751db63b6806890b71d9436a478980621e2403448598cf60ae242bc78b02151086210841f0dc5215639b8eec909b1cec37e85b30e5921163ec87cc8e231cfc38848438582033401c82a105d121063b5883f8eee02421b0c77901210d661ac86db06c120f67b98458815306e40544751836a1d42174c07d05d11d3603e874c8ee3016c3b8475581061d5241cc2c11ec1001602e8004906706b47ac45678ace15a21e3c05b078d09f6040827c88b7138c22d482b835a3eaa40dc1ad1079024e03e80928f970b0c3e5406d80ae01b2034c05700d101ae02b806a82f301fc0bc423f80b608fa13fc08104fd05ee03f817a82fb01fc0be445980ba1162047c07d011d12be04184ae88af017422b412f80b204ba096c059025904ae02c812a895b020c256409180fa024204ac07d0129205e426883e8fef213440d47c190b21f023a9c8450ea51e2e422878a8f6b21543da474b90aa1d2a3fac7f70fe91f9e3fb87e68faf1fdc3eb47c78fee1f1a40ac8171029203640b880c904b20e4415481d907220723aec85b0eb9208e42d88248fd71fac41148138fd6204a408c81110651eae40887aa8e9f215c3a747f990ae) (ReplayFast.packedGroup 6 0x19fc2914f4b8cfe3d2a762c6250c423b12893c0651d4544962cf887aa247003c00e86830d0e08e2841c3b7210544863e7832aa23f0b7c132511780ca018c34c863aa227018c03083d706360d8a705c06500c2017c6e38d17029a382a888c06300c20c4c1af4e0d80c2017c6e58d1b029a3832884c06500c6441e2fa8638901b1bb44068f48a1fb018c03083d106b1001e1608006800b001412050e98dba1b8410c5093852e0a4418d83a90739401e0fe80dd85960902020c04101ba01e200fc017003e009401585459da215127ccc5fd0ce53c6e39c90069b5703c40bd4c398dfe1cba5d1c59103151dee15f877a958310ac37146c9815a02ac20e804f00591b1636287130d9123e60d880f3028e3e6224dc3b706a706940d480f7031505860b086e5049316cc4268ff90e76419c8748d4b0bbe057c1a9852d0aca150424d862b0dc5058639d86e70dd21bac3728b69186e058461185b10e621cb41dc83d70d121a7c5d18c390a5e1b3c36685970b2a05dc254838b2202196a0b0c6e70dd230dc3758b690d9e1b94366816107ba0f7c1eb8ba3049223e42db89a9134e031c2c2809b1e3636ac0c548f99352269c39d86e50e5a1aa447c42499352269c39d871704921cb434486a90d3e424c06342499352269c39d85b7018e40e428c85e682c31ba436686e50d9e1bac3738c371352269c5b4873b0e621cbc2dc85b70d121aac34f80c715822e8c1d5831b0b0a26a44d3839b018e14640b08291013a1a1c8784161818e009c124836306b640e404d81a902c204f2560cc3921261c5c3438ac1220605dc78d50938a3230e42c2909322062b0404e90f19ef2135a849c5190b0a05dc04d8f79084d41ee41187cc9fd705dc1c54fdd874a424a7ddc1f90a3217927d3c7450a2e179a7c8c061027a00840634f85874a1c627a7c6991ce71bec3964e438a5a1c143714e3189463eec25348378df220da1b4c369212d38ae37f83d1220d387e38b87131f0937c61be90e49bd712e426c4de98bea18426dcc7050ac936ae81c81110351367e34585ef0cb511161db8687014a0ae2213c5190136109c78d4437886e11140164d61811602247ee495b8dea4392387c3c51ac21e144ad83af05da021404482f7045e0ae44a687130c9618fc4af870f12a535be83d881e9ac30f1404280892211251e1e28945810a022417b822b05651a3622184a2878b0f143468755128d1a362cf900f12890f163aa83c50d1a355e4f2900f0b3e272a3eec6fb0fb935361dc872e916f0a846b447438116021c2cc470f8dea1c32346c6f30e860bb438743c585da43ac45b83c50d19352e29685b30dfa15a26a1c2771be2162473949318b421a2439949258cea3faa43ec67d0e311a363aa83b1010a021c0d281a703d6041409188ef1f121f5c429868d0e7a1eca346c8ef0022022401189d304721a3410f89df1c4e1d1c13b87190cea276a1e2c085010e0f14878887c9223087c7c0487da01e021404383b1034e0414091859f10fa23ac4888ee09243021404390f0922321243e78f8885db0bb487e88b7a01e22dc3aa859f1175236633f911690df20743e9468d8c961914328888513d6262c76a868d1345204611782b28f0b0ebc042808905fe4412318c085010e069a176c37d1bd20bb431889108eab0ec4042808722251a3629687011f4d18c61bd837511b20c344378085010e0ec487681f3128e3b8442487cf22220caa176c37d1bd243ac0428089010e0dec1ba83b121da100c1fb81f3126218c41768d4a8c6324941e2d00f0b3e2482176c37b06ea0ec4876840307ee07cc49880b70116021403d808900460bb431883c50d1a0a846a183411ac11a366dc83411c850f161258257078918c604280891cca0a846b543c58c3606cc1e287851ade350c6b38c8100b21d540698d6d0c6235cc358868c8f0b186c15080391b7233dc734805901923e8c73386311cda408434687690ca201b2346c4e50d1a20443c242ed86f60dd41d890ed08060fdc0f9893107c602dc04580850112008c6a68e291c3e36ac6ab8e2d1c4a06cc1e2824b04ae0164066861b19aa1d5471586311c621ac481082ec9a9b0a64008802307623e4487649318532022c04280110112008c13b8d4d070e44644988d5a9a9b09dc14c808b002202240118d4d1a9224c611c8fd9126223fc44589db1f023d3c7704d4b9a96367c6f78df306820a846f5824f1bcd44761838f80a237162473c5119853e0a6c6ba4e3590921f3c7c04d4d810a021c14f829b1a99356e6ad829d1c69445e04580850a2e135a88ac08b010e16c42cc511383e6069270fce291b560d0470f5111820a069a793c6f11e4d443e4e5900f8116021c8074de98762022c04390ed03e627942cf910e9a93021404480871a92379c14e8de8a21f403c4e5510d8566233a885c1250689442617b82b2a20f1cf439850fb876643ea7dfc7371f7d43f634383af010a022487e51058d020ae2881c277071a1974880c8250fc943fe0178fa389c23e8a7f5c08b01123faa87ec2f7057143ee11582ba8ecb1bac3b250f98fc21f6a3b2c3450e121d9442950f7888e08e287ac52309ad43ce04580870a6a166a878c3b103d60692422c845068943be042808703da0692876c085010e0692875c021016a04ec7988142a1d316cc2f150e78d261b1a872c7430e1d438e10a82170dc5))) (q (q (ReplayFast.packedGroup 6 0x32c3fd454f80be01940308cab0bb234d42a78d328e9b017c032874d1a651e6636e85468e9b15c42bb90b313c1173e14e829f1a16096466e447988f234aa275c29f0e99121e4098798880b10147fd447184ee3b3222dc5990b16266a1ffc47f08e234520b3c6e90e11000600085b2800f124c6ed4001800e00041ff848109260194031806100aa3a446ed8e5f0c76034c0dc82c1097e133475d8d8721b200bc7d4400780ca017c73f84eb07fe00042d090b908da121c003857902ce11f4032806100be173a003c06500c6018402f80551a1a34cc6568cf109ce06e423986251a5a12fc2668d39191a116c0668006890f0004032805f090e34cc2d084eb106611cc64a8d2c890f00042d084eb1066121c64ac4cb1f7920ce38a8d1a89d7019402f883287ff019402f83ff09d620ce64c847d193913ae1ff848100ca32521ffc00107fe16cc0328e9f22aa1c542d0846d017e02b412c819b0bc6148c35d848100ca018c030863b097e124c7208e1b1bb6397c7618ebb09d60b2c4194e9f8e2a168485c846d017e02b4032806100be066c2f185230d763a7c69985cf995633342a785cf13393a7e03180650c6e168485c806100be11f46568cf1227e155c4d24e7f9a2e11f468e4d1b8336178a1ffc0010b4242e423680bf015a0194030805f07fe11dc8ac8d17194e347423886bd1a2a148c2658ee502e63664664447780ca11dc68d847f08f63a9a68dcea1091e3a7a1ffc3ff0b651ea6032805f09023c221ffc00107fe11b405f80ad0d7a402a31dc48b09263aca1ffc5a108da1c641ff85e3225216ce31d84810b6518ee032805f1e110ffe38c80bd017602b40b3840303f6177c35e83318d0e0c22000c33109020002103c2c32139000619880651936081c31d83311a361cec032806300c217648898ea11bb6397c70d80d1029a06b42458eb309961c641ff8e9105820004756872b0d8618dc76186210d62280a1ffc06507fe0964720803300ca018c72f80bd015a01a43b4876b1ed61ea473f83090d763b0c31090069cff07f414c82ad044239fc321914385861eb2889c49306613afe50b82e512ed3ad634f901e9a371cec0328ec10912123c75a91131d7d16ce0328c9a8663019402f83311e1111de032805f1a2e347423b8d1a866318ec8a1806500c2017c2ec83311a2e329c68e8cc902e616cc6cc50f78d021c62198c06500be0cc487b8d33223f11cc69650f78662121e032805f08fa121c69445d787c2348a198c63b040e450c26585d70662447c007801d21ed447e31d91430996459c2eb8517017a02b488f9165076e0c228b2c06500be459288fc06300be447a8b3c3b10bad4596685847d1a19455e1d782bca28f1a7c397514380ca017c69f847d1a69444e2f1819b1f9f132c38c4d9d83120c6c1ce49d58dfe444a31dcd9d090218ec85989e11f9e19244ea4fcf88da02fc056806500be445c2918f089b3b3f3c05f80bb00ca367476085410a5a451a7e7c63b21662784223864f139d367631d90b31b3a278272ec8490f9e3cb26cec57721ca267264fc06500c6397c8a18e5c993712442498ebc840f081c02f8065193232562498d9c9927445c4ea42078902081a35fc3ab099a06a2103d06700be327c23686bf040e15e464e420780be01846498c9b192a366464e4205840e08143ae4d99829e154443c4c9b8bb2327423b8c9a8d7f017c64f8061192618ec35f8c95193a11dc2a88c9b0bb2267235fc05f00c23f3a31dc05f0b921afc8ab8c9d22ae172435f806500be34cc8598d990c7534ae2398d2aa1ef0edc87b463b8d7e174c23690b3017e02b4031805f1a7a33c429184730c4a18ec69651638bea184a8b0c6dd0dae15aa8afd0210ed120ce0418832a2b70b240004d998afa15fc08c88928d7f36648ac85d308da02fc05d80ad00ca120424986bf1d7a386c291912922b51afe068848b092601940308ddb1d663af40a684cd0d7e361a8aec7471f09456e0b389bba25626ec0fd4d99890236626cdc7cf065d36662e9846d216602fc05680651b36148c2458d9922b618ee88b863aa2b7190c324844713f118ee504864f088e279a31bc63b0dae18da8acc06522a9455e859857d0ae243944d551558926120475051538d7a09a22e9c06500be11e42e98d17091e3a828a8ce71053a3a1a6d2c593098e06822e9c4910ba536360a68d8c9b2301940308da5029236428a7c7012211453625c866aa29716f486245d388f242cc032805f229615f42bf85d30ae226ac4498ccd02ce419a8a5c47900be019469951498d0e029426d51478a5e171a897c67f0d81445e37d91169ed33da425650e58dfa44ea42bc0bb015a05140fd86f88ff7215c048400b86e62152001c00b00061fea3fcc67d0c2110c621887f90ed51be6030805f225d0dbe37c836f21c9451608c81709fa30c347e8514380ca018c02f8477091e33b28a0cfc3065144fe032805f1a8218a469950b38de642ca89ec06300c2017c6788db7029a380a2bcd13d0af226742bf897c8af315d42bc8980a27b21fc43a857110f144ee0328061217944e621e84a2a26f19e4356513580ca018402f8d3f195e154469a51339a3a053c653512f9b1e44bc64b806100be44c60a38ca6a25f01846c7805f1991363e6c7814d02a6362a6c7cd8f0292368a896d1290e3144ae05d80ad076207ea894c0bf015a) (ReplayFast.packedGroup 6 0xedc110c74521ed06ae0f583b10e7a1032095c07f01e606c43d240dd8c520372003c0bf017a19fc89b4001800e0004240812a82df1c540d4412b80c2017c23e8cac81231ebc120408f8b0a171a034c1ad01ae3bfa01bcf8f0f7a4372018c8e708aa23da000c0070902001c0008105006215440479067133a15f4034846d006e15e2047c007006200040a58551020a419c082806100be21e40f6816e806f0dfc4d54031800203bc003805f011e00c466781ad006e137c22984e11a7a04b469c8791097e1ddc696803f0a9e130c6464037811e017c000810500c200c40b78ccf00c633c40348007006e0cf41a08d27012211cc69684cd035206841f782ac8123017c000810500c205bc69e85d310fe1cec2f3403790ba06b402f80ef00aa21a401b878301b2032c69e81ab191900de031805f19e20b041658d0d1a8216cc35d888d06e619444494031800e1ea423680bf015a0004003808f0256148c894806300be33c407780690442323401b80310a9608f43c887970eee3d9404880cd1a1a1aec6a0913f04b2401c66f423d80be04b40d88cc303223f8a018c05f000e02b4000808f025611b405f8221191a01f401b85232252018c67880ef017a015400e80311a7e1dfc2c287390e3206441db83ab19860a3c0d88dab1a021e843d182031ee21d5c228812c8063000401b80ef000e1e3c018422180be06ae266911e8257017c2ec90b91a7e155c0f68878811f0004082808f0a91034636c86e106c5023e236800700be00040a28147199e1ea402f84bf099634e404785d91dca42e469f85570322116c661408f899602fc05d80ad011d01a6000805f00d203440a4814b1a390346003806100be329c23f8dcc811f26ec291406988ee017c0348007011e0ffc68e408f8002017c0308069194e03bc0318ce9000e11b405f80ad00aa13346428037097e3464270841501a2148c0958cc9011e1e440d581b1197606448a9408f80fa018c02f8ce9017a015400e88070eee1d3c2e784af03fa33e432b8cd905220a64155808f019a341a0d5c06900be0154000806319d20184653846d099a321400384bf1a32138420a812b199203440779015025a344c2a585571a3e1dfc297859b0e460644896412b806e01f407781ad0a9e032c3bc87751ee21d4c3da823d02550346000805f00d21334642803700c2329c07781ab199203440d6854f0a961de47b8812c835701a40038001020a018402f85d91a3a05c485c8d1f0a9a21e2068c05f00c201a46538007000204140b68cc91b323472053c7ab044101a62408006806306e42ab812c800f029c032915501a2029c000806500c206ac198800721763a442478e8f00ca13346bb80c900620cfc3b58068867f0324018883e800f0cc400080a70062001c0a480ef067e13343e48c9e867f001c032833f0926052403280631cbe3ecc3b58777214d0cfe2498d86800f019403080068663123400041b785ca0fb20d5c1ab080602f4056867f066106ae032846d193606dc1db81aa836f02fc0568ee50d7a148a0d5c0651936100c0d582df03a202f405683090d7a145c89583ab028a0dc4249806500c601846ed8d872196397c06481b68357019464d84cd0c750346053800101a20cfc03281aa867f01940188d5501920d840328d55019204146c88390836f06dc8ad41ab8922122c70c84cd1c2d03460688491014d03460d580a7000201840328dd901de054c0688788855f1ba43b38558855b02f405d838f07c106ae0d581ad014e0004030806502a60344018848b1bae01a4266876b1a8e1ddc2a741ab814e000423680bf015a176c894852303560ab4157833e872300c43b6433f82a60344018806500aa1c6435e86b9091601a43b4876b0eee153c6bb8d891b060b0425f90211b090abe05f80ad08da148c89484cd0986054c068803100ca015438c86b9192a0b2c2458eaf22be01a2156c0a700ca000403182ad1aca13342458e5a855b018403280631b6a03bc0a980d100621fea0d5c0a709163264053800102a60344018806500c606ac6b290ab0a9d06ae64c80a70002054c068803100ca01a43b4876b0f3a1ddc2a781ab1b0612fc19f41ab80ca0ab41c1839103563542156c0bd00c6017c00e828f055e0ab4132433f82a60344018806500c2015403487690ed63db47b587770a9e351c6c28d6d01de206c41584930586173c3d6833f21b214a420c880c9933029c000815301a200c40328061099a01a43b58f670916375c077810a992b122c75b478b85960b0c74045db814e00040a980d10062176c3b687a68bb71724053800102a603440ee448d820a1522053c06500be000468b848d014e34ca2e7c08104061d3a2a7c0cb0121063e33f8612814f017c03280611956052c0828f45014e32242a78cbf031e173a2a7c1051e8a017c03280611956052c07781b1025a1e447b3879f014e3224082810b02f600fc69484c71a5e162c69a854f0b9f05bc83388788a9f134405f80bb033a1c642ed90670b8d029e02f806500c232ac07780a7197e06c47e68832814f00dc02f806500c232ac077806319da02ec00d818b02161e1c3c58f6d0ef240540968d23014e0e5c04785cf19f9123602f80650a9e34c42468d32906700dc08548138f161e823a6c6d90a85153e000805f00ca0184655874d0a9e33340a380ef020a15242668c89006e)) (q (ReplayFast.packedGroup 6 0xeac8b881851e31297e52f857b0b062fb252fca5f0aee29b278cc3ab22e246440c0813c82c70f5c37f91910736058c78c519b8b3e2b3a8ccc2e522e5465e19083230059465618d83d722d71bfc8b5839aa32707ec0d24f1d873e0e7404486db1e393afe75f88ca81bf068c0d380df03f536666cc84d8a2ff0b3c148480d839245fa276c4ed0a5e403c31d81890a8e166c088812110193c7639e83cf1e3a0e7c870c2d90e5d2d8e37486eb16c520360c483ab22f612d438d872321c2203478e519186360f5c37f913706c5463e389872e8ccf0e6c33386e2a31b1cf41e7873089db150434183ab0dba1b8482d8f0f09da463426c44ed8dc20eac34186dd20b63c3c29884bd09da136c8c6c1930a913f8e33e8fe2a31712d40165189849e1c328aec5810afa45747988a64a30f07bc2074f418a4a1b4c7a04ed78e063b5a8c2c5250a81460e31c8635230313f4232517f8182073c78e517d8d0632328bdc68312a145e60828f509e833d042a351778d0645d62238618a2e70eac3e187f107ce0fb41dc81d1073606a4136808d05493c364ce87c287d70b941d587c30fe23b24154826d011a0e6c0d483b903a20faa1e4c3c91fba1c14786517186360f5c1ce516f86360f5c1cd4fe98df60cc2761c7371d85306660c864b0ca2303260ccc6f0c9e3062002c3a5000a1cf47f4516d85ca087c7e8516b841e3e7a8b4c7c11091456e36e85409ff72b4c62c821f1ff6150c7a18119180a160c53f4ffba2b61c2408288490a8e20643e7842f1ff5459e08c8548a2cb2c842cf8b2aa2bf1a044b8515d8ae615f45f9515b98ca21fc5955159825236b28aac70322a71804371513f989a167c62e5137841e0e6a895c0a10892136a894c3a1073a0b5c1485121963a167c593511f861a3d42889cb750b3e2daa87bc129043e36b286ec67f0e72254286cc31b1c85435e38485471092041489050cb8aee309a863c67f21771d144a850b98cfe4572839c3070fee0cb4839860ca15714bc46050a78bf6089c309509d8e021b8a74fc3711d3d3ea67d490c2a10309143008218a06f1d1481b5073885e04142a35055820a3d12827c52f2097014402685469d5f19f475750298db618e2810c2df0d8d405618d83a29e130b7c784500b98ca401e2cf8c529ff7420419449d7861a00244eb4e9f848e3a7a7f4c3cf0ea532562f586ef19293f3618686ef0eb93f2630c86130896413a7a6c3b91e993ece181840a9f5321bc1974f959f2a1b2a7c9c70306bd3a3e2fa87031d1d3e1e5bd8ebb15ad3dae10f8e419c823b4a7b3c21f1eb30c347c387089e9f0c140634f298e7e20da78cc20f0bb13c361078f0c9e27145c2f24f0d86d61762784c1d107d93bfe28b86c090630c144184ed7848e3e7a761c6f30e593aee10f8eb7861a0ca2560c42915813abe39f86c09d4f0e9418d83c907393a7e38185d89cff0c3473f4e9190de0cb2747c2470c7110ae21586069cff086c1944e5d87ae1bfc3984e5b8e0218ca023c49d008e12923a9c7530e6139061868f869c3312fc27685410a6214bc25e4e178dfa1b8a620c4ed0a4530866208573184121fe43f87089b3f04440164d9b8c96193c5864d99897a13b426d4d919b0e3626600858314f9361e2be858114c13616325864d1835360e224904a9aef15f42bb8c289acb0eec85f47a18e6e1e826adc001132d355600089609aa3009c0148297018a12f26a0c177205534e60bb81a49a5714540634d27848e0d6a68ac5370059344e7c987089a03077c0634c9f87ae327a66fc0eb0349330e39e872c993f1bfc39a421384263f5264dc6fb0c793266215841d0c21153e344854e89171b9c2458d9e992b0c347e18f2c991b10fc6f44c158bea18ca5d1c21b0c2d27fe0758522800b0f3c00249bb8b3e2c923d4c2f70f512676183832e90ff366c424485d805a0c8c29c86e2907f3cb4419d09507d920ae00e80bd052d001639e8004903740ac1098f80901b02f401644418882136a3fdce5d1da51f26289843f09411f1e0de80c68f7b192462b47b5800223823d6c22f0c311eae11786128f5308bc15e47a585b21b12002c7330e621bec00247a18de61cc23cec2311f910ba606682e88ef703343bd45cfa232356a097c1b9025d08fe164823e89271b7c24940f181e220ca02dc05b0b9d11e624084788f37190460a479785a2435a3c8c3ab20e50b1633f8f5884fb0b1413e478f876a3ca2124c6fd04911e2602c882a8f070e9478645798e7a15e226fc31509bd1de633b9054820307240804369822e0da23bac7391e9d199e3338f188edb1cdc3cd42d585aa3b5a3b5c76712951da631480028ecf01fc040902a8eaf13fc16c80c68ea71b6c1cd46b9843e0a9a31dc189067d176e4ff821f0f8e20b22ecc31b06b5174e2a085b38db21c2a2bcc3d11871153e1dc8c3889bf0e9c1cd44af8dfa3fa2249c39d07460ea478c448d81ea419a245d0290e1111fe36f863888ef17dc33b861281a7034c001445b8dc20d7a228c315074e0e72002c4f905b219a435640038006001220cc5bd211d100e39d873087ff192c3228bb287df1934323865118d90ac607082b106110e46784848119350e3e31f864d0c96305a1b0cc11218e302a049c02f012504060808ba2867f14bc2cb43318dc61084165c6010059083e1078f128127032404942ad8cf2180c25b866a847b) (ReplayFast.packedGroup 6 0x1e3e29684ae879b37fc1e68a6b21661e3c1e688b51bfe2ba41d58783079e48240c0839b137e477c1488a9d15963d9c5b74a9d8bda2c4454e89d70a4a438c37d864115912c462f68a230c82192c5b687dd16e12ba65888b2107561cf41e7920907362ba41368ed31092209c8fd86890e5e1bec3208b1e93831d1c7d948b5938222d45a8c9d51c8614b47988705075646dc8b791b9042e04842a08421232129ae2b9857d14d647bc5f546d187ae45ac5364163843e0eac536916f0232058c13681a9011a152435c91c1085e1f0c368922a9383270445a4aab9fb62d5a511c21f228214947bb48b5879a0eac8db8da918423cc4296914b16a22aac54e88b514461bac1868e170b0207647a890bf020a0ee42a3839b1b0610e410b919096a33cc48a5852d1c2e17a452ecf7716a248647ed8a5c9eef087c18683290fa620747bb860c984336a41e68dff159b308486e8acc984326fc10f9003184217b484c85250da6151c86fc42f1adf35bc8614c21937e2dbc6108f66a13345043259218a00726fc082811914d621fa7e1cfdb21ba366a6d4c3cd0f1e37fc40cd0dd0c962c8a3fbc7f7060e0cbc19481050da247f42a343cd8b3e42cc40c8da9079a42e47ed8c550c9a2ffa257c3cf0dfa199c25743cd875646dc0c48f0f22520e8410783cc9b5320643c790b31bfe314c2f68c25138e2b3c1d591b71f86087c3c1873d079e48240c0909907362dcc136820f23be0c349028291200620a410481eb03de197453d80c70d1204a4399872f1b5213ec37d8daf0c52314280bc52d202d20663c790b307563f0c40c89c11e6214b438290df03122b3c629821f2372041480bc541085e3ea24e0c3ab242517661eb86ff0bb120664e09067138242cc3c78fc3103206245678c5317a62dcc612821f0bda48141f59216903342cc1d583a1034e2064136808d159e2dcc5b0c30d238127063c78fc31e320eac8db90b3023204841c089c10a5a48a40c48acf138e087c37e901716c148a637e90de938342cc08c838107562704901818d03122f4c53d8b73184a47e60ec81291b453f0e8598b251bff062440c4b61831a06246ff8bd303b229ea4e0c119020a42cc1d5839d077220645928bd314f647e45b9481987560e742978fc28f1f167c3c78818937f1ba43758b60903348a41d5812306723c3c0c48337245e0d9c1d5812306723c3c0c491b7044a08c491686eb103226fc86248198756048c384884910320ce47878189043646dc86186410c9610bc2a38ed11382445c4dc522fa0ce29aa916c91f218929ae2b9858114d548a62cf9228a4571fdc3065229a1660eac09183391e1e062478c91b7138e089411892279e2e489676892238872151a8dcd06714d9431611882251da2150a78bc225046200b22ddc703048e17fc22e8638879b0eac0c483a1042e0e741e690c50b763c5c8dc4a0586f62812801c26d072e103c16f90030651488633f84daa43f1f043f7521d86ea0cda17ac73d116a0bd4566c64b1599486e39c86990eea1b0c7d286c0a43343745b85217a1ba315290ac11f04620ce28b9c84b22e500de15f803693af1bac4eb5209879e0eac37f8a6d06da17627c3cb7b24123e1a909c3d70dfe29b41b885d8a42319fc4a8520f83b2333c0a48da6a41b0c2407080e903493e361f48f8d1da9482e0c48451062a0eac7e1d0df0e52414217ac69d05ea461c0634ad59f862b528f6c1890a5e47b42cd8d8323e944de1d581891e39176618d91370bb1450618691409e330eac0138f189f872de46218b2d1856087c18685270de23f0c75b52098de20c347e15207814206a2902c30d240a14948395205861a1bc440b5203a13204fc01383232251256e1be895aa4031b6479551ff85ca47228fec42f0c19470610f91c0a3f717b432e51f9861a42528fbc59f16413c3610f8f0d054d437e86f9128a3eb12d48cb51f39b0610e48cb51e78b3e312a52ec2e50c9a29748f381d9106547c63268b02a12b3cdc84a832aa3df10f48b351ed875644a41d0852f21c547ae27b85c6a3d313e456084bc9a57141c695486f90de18328f3cb571d762aca8f2c1d9144d46a60c491a8a3c70de442a51df818a0b648ef51e1830213fc2e351df8e7a12bc2e3873281ff03fc09f51dd8df61cba8edc5371c2d476600089928f1f0ddc3c751d78096069a8eac20f069a0e6a78ec3cf1e39143e34d850f0d81474e1228638a2ff08248bf46158bea18528e6c7032399474633e9162a39f19f430c51cd88c218e28e5c37b02e947260ec83eca38f1bf48c641ab86f606aa8e2c1770341470e11a8618a3833edc1944d599e16159200bc683002e02842258d9899b30c3437583428ef738cc7138d5919b200bc3bd51bd87560e741cf91bd064246aa87ac085011602ac05c90f4a37f000443a51bd810e00648d151bba32e0e6a8dcc01d04320a2406351aba35646428dbc087004644a28dac0eb1ea946ce47788ed23212c4659285731621203605a880ca36304442a351af8bde1a2c32e51ad8b3e2c0a8d5c0bd052128ce5198a370af62c4a519c5810ae628ca8d4c3ab01be0e748d3c1c103452c263288b08a34b2cfc3288b0a89db111c27651a3873a0e7c0449196958728a42ba8ac2a343021c044839ea33f13fc7784a5b8b0215cc2be8a5aa33b02ac05a81fb21d946461d59197005a3c660c2912894db)))) (q (q (ReplayFast.packedGroup 6 0x26cc3c7cd830dd61e3a3bdc59f07920c6c18a830b0dc21dec0d5816309da44dc60f9121136e26cc4df85731b061e3e45c919687931dec0b184ed1bfe167c3c78b6b07921dec0b18dff09da167c3c7920916d51e3e3bd83ab0f1e06ac0b184ed0ef637fc375859f2172312c60f85730e122124413816309da0eac1e789bb07361bec13691af188d20662b9858114dd1dee0d5816309da1dec40c889706360c5418586e12242444c2cf8d830dd626dc4d98c1f232e15cc45cc43921ad20661d5888909da1dec0d581631032225e2cf90dd1fb6312c3288bf8903313b40b1877b1e4a20640d584ed02c61dec889859f21ba1bac1868bd1183e312c2b9888b85ca3d44769810522e522265a886d090331dec0b184ed22420eac8db877b02c613b42cf83ab02460ce44d990c48ef706ac0b184ed075614bc0c48dff201e45c42cd830b0db60f3408281190ef60cac3eb885323da220c77089268ef714bc90583ab031245c4859859b079a04641c0914b112e37fa0d5c4ed02c642cc89f84ed02c642cc4fc89fd0ef637fa0b1d0b302c61b8419083230356206463289db13b2193c2a18541159a301240cc1ab02c60c8c190830b0dc2206444485430a82041408c8121085e222c55588b9117628940168583086a2ad2445c1630dc222242a181210232150440c81ab062a0c8451b91b30b0610d458248899116222440c85ed0356058c18d86e113c22a7c5628ac915d22af24f0cf770c9643745bc488b82c60c540d5881921ba192c5964889903206ac0b1831b06161b841d581892296166c5b183cd020a3d440b1831b062a0eac0c48f1d21661b842cd83cd02320e048a58896903342cc0d5816313c2279417ac32306421b8453541ab82c60c8c19086e1216606ac17a85430a820464090881922ba160421a88891116465a40cca1514222a3c016857f086a306a17ac1ab02c60c6c40c82f514ba167c5b78f6b1595297618d830b0dc20eac0c4859b079a04147a886e90dd6452c5b342f5835642cc80381ab2166284450a82f502c520660d58163062a47dc0b18315035623f447f82f586460c8437083ab0312166c1e68121231506ae0b1831b06460c8436d830b0dc206ac40c8a5d15a62b5479882f50afa160489d85430a820414090842f1556218c53f8a1e9557087c74890c285eb0eac39e83cf1e3a463439780870302170c555859f05e92aae10f8e410b3e48643268aaa95ab20645698a5d02c60c542cf90b91fb647c45914ad3a296206252ec8190356058c8a58ad306361b842cf85ed14ba193c7ed8ab294bb3cc452e4ad3862a3f0a566c12114ff10d4016481982c61b6c40c913713771cf453f4819937606ac0b1831b1032167c5664819937606ac0b183150b3e20624ddc16306161b841d5818920a2166c25483cd020a26ec19587d3104a1e04136839f0e461c641d586e1031241442cd83cd0232170480786db23da13240569192938f0ee43b249bb82c60c6c18a90b307561b840c4859b079a04641c0889787561b840c490510b360f3408c8323063617040a1900f062a1b6c8f690dd017a219444b88d111b6239c480920d02520b946de41ab8356058c18586e12166452c4dd89c7043e466a4e3c3290fa62074861842f0a8e041480b49bb82c606ac8a58315216626ea0d5d0b302c606ac370913706460c844e34a7f87560f3c78e918d23c21cba4e3c59f1396271c535cd83005a277621c8540835742cc0b181ab233642cc46788cb0ef71b6c8f641aba16606ac0b1831b062a0c8c19086e109da0eac10f859f0ef6272c4e38c2516e6360c11c802d0872151c08c8a7b24060e048ac477b82c61b84859830b0bda087c839882906360c5419084ed075606242cd84a90f0209b413a83cd023204841c08239075618ec0c4839f0e461c641ec86e10b36403c36d8383242247b4264920d00be1dea1e6c547098e069a0d5c163062a1b6c859890b120e167c8f68b2482c706ac19383cd216613b44ee8c6502c614b47fd86eb16a22dda0b1c1ab079a2774569821f216631940b18c290dd22ddc7ac8d770af630148f78a7e93bb29ac4ee83cd15aa2ba63278fdb15692b56535852d13ba17b40d583cd1eee193c5a88fdb16b129ae4ee81ab079a17b46ff83ab14d62af45628ac90da22a7a564c52713ae15ec2bb8a2523de2ad2535c1ab13ba17b46ff8327079a058c32590dd15a9277653589dc952b1c0437182cb8bfe0b2a535c3cd21663f6c60490dd1467193463349dd879a42cc6ff8c4503562b5c2f68c2d0a4e058c7c349af8cfe10f47d849318c02474a476c531244522d60c4839c866310bc8c241ab835622d41e68f19075646dc4ee88ed12621bf429690670a8204841988641165124c65898a330aee47bc58241ab879a0eac8db81ab1656276453541ab835622d44ee8fc2835717b44d788b5079a0eac54a8ac916261cf41e792090a4e0e6c575826d126206ac51b49318dd204a43848849108e209c78f865d1262156a564c3ab0246487254ac8b5079a0eac4ee8ac90232465457c8a9515d63b4c86e884b23322cb2564cb1321660eac51b8a6d15d60e049018a9d825237324eec3cd0c82192c1d58123067246dc8628c9313b926be1e683ab236e37fc58d89af14d7048c8628338916b0f348598b2f079a42cc1d58123067227848db90c4879b167c45a83cd0756) (q (ReplayFast.packedGroup 6 0x3dba78cc2771fa93b8668e8d811d4a3a84755c0c921fd3a4612182189ceb18bc3714e6b876207cc0d44e638e0618e271cc52f0a66062a71bc63102324672717c0f9034d38a60de818a9c4f0c7c0c54e17838206826ffc02d030a468a29bc537085935c608c81ed0bc606840808542821f0ed40d481a5021e35c2151c277054536a62d7908e95872b0c56b4d8f9b1e33248988c969b2714bc2cd81950a8d363683d865c9b130a6c1f34d7983a247126bbc6910cd935c6043802c87d70b541f54d5f810e02241d04d5d9aba38dc14e8e2c916f398c45b8e269a03173c7328d6b054238a25b6c08b16d9333e0e7839c993b1c543614c93992639ac6bc829f1c71324e649829b054235c2649cd5f053a38ba1f5c63707d63be2457c187115d30a616782d30cd93086167828e97d709dc1c441c5838a04f25bbc20905290cde18a833696eb071407d813a96df071c0c54b6d883a00b25b3cb511b26363464e4b6381de04b25a8cb51195a054c6d34b51828e05246674b4f86be0d6c58dc1cb02791d7e3af832882ff13ec233410382fe068c0df81028307060c2cb4a5f8e062c4c37148239046197252dca5b14bd0c66087802c862f0c5c18c802c96270c7418f802c9447288c06f4b11830e166a57cced1005a04442a14aeb8352069c0ef818a95d31c147ab4acd814a135a564c13506b12a1e74483e51c1d29c609c906c94db02cc06181fa94d70c7c1ad4a5d83d23402511c1c3034522be29e8596912f189c3ae48898cf60a1c1db80a50e1708bc15d43cb87963f82368c67b02c9089611283ab06362222112c163218e0892144c89709ad08960a1828902c60eac39d822504920bd438c86d10e1622bc5588583144122be2bb857b143d1c2e38588af17e6160c53848af8c9e17b45aa8b0111371bac511470b8aee15ec19c46d1823207b453585488673192c5334225862a089452e864b23b1089618a878f075646dc0b192150e7614442ef85e70b6e07c4368818d066e0ce412e8225094e129421980652321132e2928f3e8723130438c42f590162b22144c3912166232c46782f505110e461c890b309951b461ce912914da0e82265c2890dc20c2c7a185430a82356c082842f0da22854555890a85131c2c14443eb8e0218d20a1c14302c60eac3a4871903e6179c26585410dc20f3c144414387d6050c3838a870dc20c8418d85430a82046409083810472226c71f821f087a22bc54f86d0915f193c457489b87d62a1c19086e10a86048411c81430e0e0c6c08c83810a8238fc44d8acc95ab15ac7fb8564959b10f43da86d091370224042889b1cea0a7c6c04acb97822d3c0948a52939f1b846c18189139d2a1e5668acb0286058c6ff8a5d15922a1a569c6410c962cea566c9d514b92b2e1f581631bfe2b243da8a5d875646dc0b1878f05120f6452e4ac9887a14447a185490a621cec562c5e70bbe066477b84d4953f00044554a87800224647b588aa94ff06242cd4a6d803a4292535c4cb0bcd276e570821f1679273e370900f23ea166a130c21b04c10e4e121835e8287058c1d5873b0e32050c14486e10a8615046c18439099646f40c685e68513058c39d83ab236e1e3c1cd839305120b6439786d90a82360c21c91aa8727273c52e414382c60eac39d871904920fac1eb83db0e161b8419083230726150c2a08d830472050c08c90d30996177c39590b5070239d44ed8eab0cb23a92385c3db07b2058c1d5873b236e297400e912914d606342a185490db210f43854a6b8e76178c2f387290a221c2e3858d5a94bb1cec0d58a118bbe179c2db903893c32d0c3268b0e93b72b8c5a08b89187643dc54749d98bda196a022c269008a098a1f5c3ab062a048c19b837507d526fe3218c7687d726fc1f544af8a3a12921f5c391062a0eac091833904360cdc78c91b702c612bc90a825d13b601941f58961887a127e288849e87d7000448c88ab23b22584769884b07d50e461d5831502460ce419b8f19236e058c79a873b0e32150c2a489d90a6210f426585b708ca09741bc8f170722265a4edc225244d27662a484cb0bbd273e00e8290937f431c0b149bb8eea1f744dd83d9204526ee3ba86990fba16dc36283d91e9d0cd678b8334895f058c1eb8ff9095d26ce7d790ae917716c482848b995ca087c5a1480d8756203244bc4f71ef1222e37a8f108f1f0eac1ed818107391dee1ec869d0e5d13b639d90410e5912be1b48a6c87930f64870839a8357146428480c682c713b485981630356317425783c9184e3cc47ed8d88879315dc2bd83c8895f058c27681ab139e274c8598c5d095e1b84185831506362c9c3c78b748da31b848f944af82c606ac276877b164e2b448598c5d0756437462d86d10a5a2d442578b7517aa1bac186888a8da306ac27681630756225c3688b74912f058c0d584ed1bfe309c8598c5d0dd2437462d877b164e2b441868f510e121914082884b18ae1bec4dd919917a91dee1d581230672058c0d584ed139e274c86243cd94fa15ec61343c9980247bc53e41ab82c642cc27681ab18e20f342cf83c918910f362b9858118623cc454343c989da42cc0b181ab18e20eac29781890b360f340918b3314ba37fa0d5c16309da06ac1e486e10ef6225c7988541087a361a44bc77b0b3e0f2418d831506161b840d5816309da452c8909113136e) (ReplayFast.packedGroup 6 0x7ec1c091f885ff01940308ea10aae3732130c6f312ed0376002826111b6037437284eb0dfe0bfc48944eb8b422604032806112ce168c2b6896484c3172c06e898104c2480443d85a309d5098637f86e5130218a438488530fea1c1c002806300be05140ec83ed05be0e0442b810504c221fa2e5c98101ba173406e89810c52172c33186f700021c9c38380050db202ec05686ff12663cac28981fb0702383443447278dfe246237bc6290dca0bfa331c6e50e12214c3fa83ed05be21243e7806300be1bfc32286631d6e19ce10d82648cc71bec496462981ba16844c086d90dfe234476988490fc21bf447385a311d218a41dd905111a918a682888d50b2e0c447f540db90a61fd4428881503b6175406d83ec891703bc295855a81bb4804383800501ba1bfc1c0848b10ae13ae37e88788917037437f86e5020a1bf4473911f1235037637f84eb0dca260438380050e12211c3ec8381015a02ec0fd86db00ca1bec06e886510e2221c434848b061a1c943948f51020a46a443683bb215e3a743148e9681bb1bec37287070e12211c78f87d910921f3c00083810db6018470586f9020a198c2458f890e4a1ca406e890d0ccb06241d5839c81bb0c340948f15065a37441a3852909d207f406e466380c2236c8fc88d089d7152c00280ad017607ec38380bf00c2171c37d86ff0702122c4688dcf02522192245c06500c6018402f8dcf1d46395468f8e110aaa0534443866310d10bfe18680d5a2f23d12018c7e10aa5001601882ff0dee02fc05d8665000a171c37d86ff0e7a0ec438c80d5125a19fc34189330c7e249a06ac3b10e7a1c6439286e50df61c2442487cf0db61b6406a859b14fe05dc245868711423dac341894889171f843e786d70db23e24815810504da19cc34380010d06122c7b5827713d9122e02a88aa81ab0ec425485930cfe1e0c06a8f89020a13240d340d58916253a002c6e505fe260401886fb0dfe1bdc332870910921f8439e80050db213ac39385950b2e3b6c254867f02ee035439983b90aa6253c486848b92ae122c4aa867b0cee22847b589488e4f0ec437286fb0dfe1c2442387d90ea60ee439386e500ca167c48f89b9061a3b141a147538e7a1bec39980070e3119964c08573105513ae39e86fb074a0f3c3a98733017e02f47c286650d5a457c0b140058062260417f86f7000a4804275482b800243fc4be478b800225f42218641133d13ae27585730b0221e2275c6e50dfe1c2442487e10e7a16841d884eb0f16246c2d1891e8f17168439e86e50e1221243f083b109d61e2c2cf899a8f17168c094887a89d71bfc37d86d920a216542cb871902ee19fc06a8733077213ac2a9886d025224322a9c30f071513ae4d28645134d08160828055887a151a002c6f70db200140008f4312f9001637f86fb0b4200c44c082ff0dca15cc2d485a30b4e015449689b9061a059c3b288470fb20d1c1028553000908161648f1f00021574102875d082e3a6202ac9810b460bfc2b985a100621b9402a8709108e1f6478f855d09d60c341a386638c4e275a275c6e50ae61bfc38488471e3e15740318061123e13ac6db86e5112d13ae37f86d9061e414448640d5817e02f433186ac80ab0bfc2a9806500c226042b98dda800b0194030805f1956018c6da873d0df61b6405f80bd00aa165476d867f000a12e4356882b098a130426491231b761e2c6eb8dd91a8e36bc01a80d509d500c64c082ff0dee1b6447385730df61cf447b80310b42168c47485951db612a433f8901091612e447e403185fe260437b88e70ae601940318ddd1cbe1bdc37d803111c21bdc47382ff130215cc37d88f71bba02fc05d80631cc2171c870904c9bbb1bec47b88e70c4a1bfc46886fb11ee019403180611bba1c943948ddf00ca04a41a0886506f63a5a6eec06500c23774893812906f6219217fc6f32221003e02f830300c60994007801d20d60bfc33e8238a22300044cb90ff8db23d0a87bc4430ff11bde87b86f71fb6356a87bc701000243dc7ed898ca1ef1b642a08fdb0002111c3208986a1c3110c32088f0a1b707ac1bd8172a1af144c25250d38bee19dc21f8610a1a31bfc88850c7861e1d72809c7cf061e3d043ae40338066436c80940d981aa03640ae498180ca017c000913913014316030805f228942ee37d8638a143428403650b58e7230e2857c31107760d0a17fc6810e8e0bfc361509980ca017c3e4509180ca018c03087031cc61b7c1b1502d875240b232fc67b0cbd1ea61d787a896c7051c5b14d778cea35da3bdc7390ef5416e05290189ec71d247b147ad8d0a1eb26f5c68320b520f633c8dea866f0e9c19b41f78e9207da054c05901511d4603f875081bb18a441e80dc96c706b45b1508fa176058a419c8331f113e1e39d8f8685fb0f3c20782fd1e3941ee1d8840ea0db0ecc84850418df61aac397503f8e76178a80ed01d0e65405e3ba86990fba3e943615007a4361f72801c611214e10da7fdc3b71fef1cec28f4fe18b7217927e1c0eb1efd3ece34d903e896312c42ca4fb185a643427d7c3d507a6031a7c3c5b10bc93a266cb8d1d0292373271fc04b009e068231ec66d05aa18f2421ce891c7e36044218e529ef3021404584d89edf04dc2b5817f0ad13d9e38a86ca9eaf2ffc2cf8c08826304c41af4f4f8e06091c8c14f258bf2))) (q (q (ReplayFast.packedGroup 6 0x8ac15a4e0d8b7a3eaa705c4b309a538063c283c49bc719045464ddf95a62cc43228b349bbb0bec1624dd983e6178a6ebc1cf214937067d9884c9b77170c78d41f58a4207d26dbc645151136d6520821f151536be0f591ca9aef1a743614d59929e1b020fac1f50bcd353638183629a8f0c3c693c2770719347e33e87371d5e1db43614d0d8bfa1a7c3364cd185f2026415e4ccf85ca38ca2c7c4290b1e12f2657c3131a4d26964d28a81133629f4859864b150532963448d4c96b317f4230869f1cb52d461418f0493731a7c31949a58cfe26044409006933717d43418f2e92cf1a7c2bc4965845e1a148ab4957845e1a1430949558e721a6433e90170d81253e27f8fb092931bf42e287309287098c1328077070124fe0e48cce925b1bec34f8634923f00bc1f9491380ae016402e8caa920f1c5c0d240158056008c00e8015075646ea480c52d0e0a04d42b5476d9d863e943b648f7a0ce23c6027854091d317f46bb48e18d0618623b4c367200913a6348901e88633a5c3128e4e885b12d4216441389d21da201ac035082610c4036c0c900d9236e35684ff0e61235616c82968fdb3b341dd87ec91630dac123826291571cf47d78730914327f4467821f12150ba601782e882af44cc0ab814d1b99225e44b8157029a370244bcca5029e34320bdc0f302f521ee7e785e690e30ec40d2485fa1c60a3a42bc58b1a3d20e669a858b1a5d20ae20a84e108b10e2e188838a8c1f183c3c54809805600a41928420900b16246e441c581be06fc0d140fb81f6071227ac141027e02bc0098078812313d4211846a80d719dc035405b80b602423d5c0f5027d072e0e581408f1b118c5898ae88f17014411c47898db61b7c38687130c25118e2ff84630c711df609190968ea70b7c13446739da215022e5c3651e8d14ae77b8d5889d701445b6448b8b7a406a22bc26d053e3572069c2c101a50ff6145828102c50256270805d010606c4404877701290036402800c87e7015c3be434596ae167c5ac421789c2105422b41b985260a3c10b866a81b30ff41f9871881ab06e47e540bf8cf617dc3d5406b8bee19b2019c6930d8500c601887ee801f1a4c3364007801e42cc4d58879000a260405d80ad00c600cc003896503f607647058e010c4a269488b9109134e192c4cf4007806626040078879216626ac2c0806100be001c7444033817602fc019873d000a003c8598981135621e42c0806b0e62171c0038f4480d726ac473806300be0fd41e8891b0dd619cc7ac40078e7a26040078879216626ac2c088e7000a04141d88719000e0f3c1e8894312361bac7a94007817e02ec398872f0b8e14bc003806500c6424431c9109123617a44cf8f770d0e22c2019c981001e21e485989ab0b02239c0028965070227544a1830f00d604147a990950dce00ca035c9d512860c3c4b288791302076405680bb1356160405e806300be01ac1dc83e921921fbc3f8821b0fc2212c132838b0e1205dc37380df134a0edc88b830880d7018c030836321221b844d2878b0a8d00ce1dc90911349003e859806b001e0c34378833d000200144c080bf0176018c030805f09d603546ad885f10ea3b540948849108e21446568db71b9a1d943e78f1f0ec60e041dc873d07621cc42d085c71e8a156c89681050a5614a46f1832d01b200ca06ac98109d601ac007830d0de20d14094889301aa122a2d4ce5306823a6a275c5730aea224a1a2c06b067a01846e683810e7a018c6db805f195a01946ed800f061a00144c083450e6237941dc83f50b5237043b2886110710d1605f80bb1016171a007c06b0de20cf40028981017e02ec03087b510ca15d40948dcd2166241c1c08ed5108e1f641a285c7209a110c00788f0891744944c043458e7a1cc48c683b911aa0c441a242ff84720992007c64b0c82240447b8699001d01ae4c080bf017602b403585c721660bfc0fd84eb10d2275424544eb80c2017c2ba8b510a5e13ac4ea85cb1e861ed22e5c5cb0aea00043b78f43128113ae1c0891303b2383a17fc06b017602fc2e3800105fe202c48c448b90ca224c245886c85ff0dac87e406b80d613ac4c08575017602b43a982ff11a238ac46d878783f607643934753800a1d4c8c68e2b12191d4e4c085750b4602ec05681fb0e4e076449f863b12cd1c9e03280610f0d0bfe4c0857505fe001405d80ad00ca018402f87270ea607ec5a8876f12ee07643c3cda70aae386a3b7c6e91ea51d4e030805f0e7a38ac398893907ee1ba45a88f528e4f1e841dc872706fa0dcc4894727861e260405d80ad00c2017c1f1909503f6483a275c98100d6168c432886910f62754436848b2166224a245c57302171ba482a8f5281b7041483a406b8002260405d80ad00c2017c85984eb1126219443485730dd2059c71589d51092211c0fd887110da1f3c78f80db1ea63e04245803d02161e1c3c68f6d0ede01ac6688789195d13ae0028981017602b4030857509d644d46f2814d1c3a07ec20383f70e6108161028f528def086c13346e58bfa197a331c52f00a918a60c486e1073913ae03280611b9e3aa42a88ea281bb053470e40058de6260406e80050ae61bf44154005800a098436c86fd0dfe26ac79584ea81bb1b6406e90b30b973d0c6ad456d8db61b640c4905107564092275c939130202ec05680611126) (ReplayFast.packedGroup 6 0x8e44a14487810a022412b82510566233c23981b5079e11fe4508ccf12f511ce05b80b508e511f639c86990c6e09541624355a16627f405b80b5010a02240438355141a01dc4cc864d14361f7439c86fb0d3218cc31b86df04aa094436182b30e2e0e84239c3c507c10f1e1598d01119d0e1e36d847e870b18dc04480870746124c81443558c8601dc4cc42c793a6167c4db414f829e00e20bcc74720c1053e005814f02f2286c3ee8e9d1419085e12888b682f3053c06a800b12be27f437f8085011218fc506823f00ba285412f825d06ce0dac15988a112f6233c13b82e51c49053e00589fd0dfe02e405b80b50156022c0438e9d141a091c31b8e630d321cac36e86df1436167432689cb133201dc0a7835f1b723e420a7c08b010a022412f825d06ce0acc45088cf1a9216246ae40d58112021c06a40398112021c0bc803901ab0f5c80a403982f200e40a780250112008c10b86230c4a187c30e800b13fa257c321863f1332286c39c89250c0e28541c382c7070a339419e808b011233fc67d8d0509c20d5c3958ca31a0603cc0d885570b1616b424380d4858f0d5416343878112021c65b838584ee377446743558dfe022c0448387070a33fc8fd8829102e14942c686e313960d548798ca30aaa26b2163c089010e33941c38cb4842f002c50641798072053c05b80230496022c0448179042e3394677847319ea138420a861f058e1a3c4f58a01105e3fb47ba8a070c9a11620bcc179042f189472f4179816e008c125817921d632820bcc0b70046092c1e38cf30e5605e42a88cf082f302246728087196a33ac1c381b101e6022c677847d08da085c3fe879f02f111f6256847d19e112b68598998878f021c65a81b1011633bc20a84e10aae162c2d683c7101d11ce672865919e9114620a84e108e63da422c43c7900e12b213ec08919f109ee01d8e00819f0214044803b078a0ebc17b827b0e260ae201dc089010e0e9a01cc61b029e022404386fb047e033c3ee827d216627f450a8a1b0c9a00ec02e80390e7a09ec1d383c484f70ebc813403993fa0c9c4bd845108ae00e202ec2470c721b7c1ad403b847e28544fe83270fba1bec30d80b9016e02d40558089010e0bb44bd845108ae00e419e824706e218e444a86df06c63e447fc89e503f607646638cb119960f1c662403992be0174045808500f60224043893d061a43ac1dd8c871a4a32f46548cfb09c21054079827b08b21ff43a7803b007235ba22bc089010e1fa2228c97b143602dc055801100460c24467823911420b9466b42ed8112021c1b582ed074f0e941cf405b8586080c01c805a84fb1f7437d90b3010e27f450a890b08a209f44a28375195e0f1213eca1b0c9a186c4bd83a706ce09f21d3c08708a2257c02e808b010a01ec044893d21d60eec6438d25197a32a467d84e1082a03cc13b827b08b2233c3fe822b0e9e00e466d427d862602dc055824720da0c2413440cf847e033c42a8a150116022467c8d1904fa1964690427d819e022c68c808719762154395874310ae272a0dac089010e0e9c83b40cfa16608fc30d814f0116021403d8089010e27f450a85ed04fa1a243958699143619342718cc1191633fc32d8d3b104e06d4273883508ae33bc16182030ee2033406786b688af022c0428089049e094c22b910c89c708fc50a827d0e561d0c4e5861b010a138420a84590ffa200c3bb8f6509c6450c2eb858b191e33cc127825319c23eb468745d7810a021c65a8c7b049e094c6598fad1971138e0458089010e32dc681858b0bad09f604280890c6e093c12982b3119e09f427186590ea3320466a82a119ed138e6488d110542338a13ec08b010a0224645845719fd08fe37d85fd1371053e11f814f010e32fc0448cfd016e02ac3a886fb04fa1c7c39586991a46138c50d83870e2e257c7c2897112f60c2446782e51a151ffe1c38d228ea3021c65f808b1071175e2cc89ca89c7021c65f808919fa006401280111a46468c1c3895e84fb022467e808b1a5e34dc31986590bfa2852103c08b010a144426b414f90aa1bd40448cfd010a256c1bf837906e6081c129824f029e342c1598cdd0536218a103c61b010e32fc0448cfd016e02d4008802319da18e410191430dbe1ebc3ff820719ba08e414c8f0504fa175a103c08919fa080c0438cbf010a322405b80b5053e081c13e83830bad053e05a802106e60dfc09d8cab011233f4055808504a6093c68582b319ba0a6c44f812911663d740a781fb199908fe05b80b5015600840118e5f1d3a2154442837d06fe0dcc09d824b195633b43108d37047e053c66688d903f5053e0a78d32847f022467e8203058602d4010813b1956021c65f808b1a5e02ac11f887311b2348c0fd88810e56333469a81db09c61d42442c855016e02d40108023126e0dfc1b988850276092c4958cab19da0d0409486211a463a8c4d1493790aa02dc05a8021004618fc1bf83730276223c1258937195633b41a081290c42348c4d48ea39a6e1c847794e9d93fa190c31f899914363a6604580850a2619fc26b48398b3220e44e54e5fa166283272dc6831f913956015802906491e6622387991bd5394e37d91529c673d0c21e85311b31387621c84b5203103660c489cf10e203641ce4e198112022c7ec42298bf608a46f54e11a292386482d42b58766)) (q (ReplayFast.packedGroup 6 0x32401780f3090210548504037806e00e404a88371e521c4c3a090f5042f10fc7bc417d8636357a067c27b0c42187c7244095807205f40a78095006e38640448a15141a233c10b827d12be09dc17182eb0cfa1ce436580cf06e20974073861884fb035401b4217807205f40a788cf1c32285401b80d512be09dc10b829b049e09f210bc0850112095c10b43438e721b0a175c095141a00e470c8a15017202dc04486ad14361a2c13dc27b1d0105f604a80370072386405c80b70112021c0be836f1d4e0c0c17b8a15141a257c3568a1b119e09dc3458d051d02095413dc6251c9505f613d8039006e05f404a825105f6233c5068e19142a0224126825b05c609dc06a895e84f700e401b809504a219f48ba425182fa283405b80ab0612286c342822f0c8e186421f899882fb02dc0558085011220dc79487130e2a1c2c1844169876e43b2067ce450c4a39c204ac0371d1e00e201bc039006e02542fa8957019e05a405b80ab0612474412683c682d30f3c01d40cf8bea033c4ab83c4819f17d405b80b507c2255c05b80ab0fba0c2204ac0370072386405b80850112008c125809502d205f4067847304a2096413d82eb05c60d0c14f889f114a138c454434399ba189466942e399fa1894672427b88e602244a9892f12e628044618277077633ea067c039015602dc0b4803702fa033c1844251807200dc04a80b70046092c42a8a0d19d2189468b417d806e05ae256812682d300e434280371c3202e405b80b5010a022404387a912ae08bc17d86df0dae0aec3568f050e2a0f843974095810a022404380950d0a1ea44ab822f04be1b7c36b82bb1e0a1c543868168812b096c12f80b701560254184867d0c261b5c0678f3d02d302dc05a83e10046092c49e897b12be28341dd8430819f19f470c908e812b022404380cf07e20f141d086df1bd500de01c809504a20d5401b83cf06aa05f40da83b9216602dc011824b010a022449e890b119e2834377830d02d2086c12e8eb70f9a1f641a1862522a235fa0b4c0ab010a0044043894304c601e40b4816b034105f604280890d0a11f201bc039012a09441aa827b036a0e0c05b802304960ee470c814f04ca086c859893d1216233c50686ef061a3adc0be87cd05c61f64885808502fa00dc175cc890c4a31fa0becd0b0c4a339a01bc913017202dc045807b0112021c01b861f0c4a33946778cb5194233d414e82bf09c206c435686af05d500de489808b0112021c6978cfd197e33b465582c304060a740d880f3118a3e3c01b87bb09561e8c0be4355816e02d404283e112ca11ca13dc0b7004609441258095077200e40428089036a0f3c48b88df12e60c34377814f04ca22a410d83290f9a1f641a1862519fa322414e8d0a84a3025401c827b078e053c239825108e60f3c4bd88a910aa093c14d42518bea0224043825104ae184c38b83a10f120f3c4bd427b807217d437d863904f609446f5427b8072025405b80b507c617d437d86330d32053c39083e1036a0ee413d868308fd0a6e04280890ea20d5463e829b19050d5614e829f19ad09ee0428089127a242c50d88cf05ca33dc641829f1fa1025601c8e1901160214044808708a20d54859893d142a25ec13d838521d6257c24983bb197a33ec6438d251a1232a413c8277019a02521c2ce19010a0224043839f08ae0e1438b88cf22c6093c67c8c85053a341a13dc97b127a02dc0448023010e2834125827b09c7124c1dd862519d5124e044808719fa1ffc65f447f8bea1bd431c918922c50d5623f8354890f02140448d0088ff1a0c39b885504ba41f2228c085011200ec1e28685075e0ae21aace19142a24f405b8019004a00440448023010e049c4bd814f119e0d54125825122c6474438b8a1b23460b944af83bb04ee39921aac127127a0d5450683c78bea42ea1aac97b0112021c1e383bb04f7257c1d5839e829f02140448810824f0bb4067405b9c9a18947494039816e02ac00880230072053c85989fd127a0d5403c805b141a092c31f8a1b024e114413d897b078e0eec4af81b508ae124a1e3c085011210c412e83c688a3286c05b80b508a20f843c2847288a3286c04280110112008c0da845104721a0423ec3a9057111460da826312860fdc1d290ec824f42cc4fe805b141a18fc50d80b70046092c05a802106aa04ec49e825b06060bec12f897b024e10c41f081b5114238f43128e20824f0eec4af81b5114236b41a08e2080b70d5405a8021027642cc44a893d0116021404480870c3611f422882df04b6095412f83871ca2033c1d1897b12be0eec3f68e971b8a35f47278e3b082a049c02d4451a16627f41aa847d0fba286c30d80b5004204ec49e808b010a0224043847f0532115c159895f04360974128822b06223944067890b12f60ca41dd87d31d2e37e47378e4f103a162422890c30f9511fe49e80850112233c23f895f078a25ec1dd82e51cca3a1412e85ce88ff233c0088023036a00ec1c0823908fd11f605a8011015601e405b8089010e11f42438255070e12b41f08f05061112b61e782f70789121e055801100f202d4010813b08fa286c4fe823f142a17b437d83b9112a24f40458087090e18dc1c386390e561b742ce856f139626b429386f1025212b41e7870f06223fd2256c0b7016a00440448023010e0f840da8f050927) (ReplayFast.packedGroup 6 0x263a049c019010a00940088023021d01b6042808910b100be01790b31aad016e17d823880af1ce4289912e806b1c548ce402f805e02e401280351eba222c2354037874a357a01ac8d90eaa00d401b805b142a25ec50d80b70156022c04480d512be015c036802f0116021401286872032135c24a82491fa5015e88a89cb006e03544af802f006a016c50a8a1b01720094049805713321194326884d13fa18ac4ab409392f6286c05b80ab0112021c467830905ca09dc2c48dee80db233c18482e504ee39a202dc6791ac100de01a802f0172009412484650eaa00da02bc687040d00de4bd893d143600640128011010e1cec88a89cb006e015c1dd895f23461c5c1034057943625ec05b80ab0116021c02b88cf06120b946fa85891d19015e045843d20b500de4bd893d016e02d41dc83e1036a40bc48588cf05ca3f448be88a0806b00bc05c80b7004a11ac50688d9143618fc4fe8e190d5a2132017c035006e00bc02b8a0d1d3a00d401b8367062608cc3c9405786ce215201bc035036a00dc8f1895e806f00d401c803723c625ea01cc1b5128d00de01780b70046092c01a81b521d600dc05a80ab010e0f8c1f0805723c624f41dd829b00b60ddc44a806d007218946e98129029a26b47098ff903f501b601a8377016a02ac042808704660ccc4fe863f143623640fd81a080b724f405b80b5006a06d41f183e1005e008c12590eb011609d47284057816e00d41f1802f0046092c01b8067015628341bc826704d208ac3888308805f00d48f1861b006a06d401b8067010a02244af805b127a015c31b806d01260f14467847312f60eec0648a1504ee00bc6b540c9811602247cc402f805e032404580891cf23e8c73b4093810a0224115906d04a60aca036c6db0dbe18ca02bc03700ce00d402d81b5010a022402b83b304560ba202bd0eb127a257c02b80b70156022c0428089010e0f14467847312f60eec34c8a1b06120b946fa8e651d1635d47468dbf04e609bc2708415019200bc095405b836a257c1b38313048e41b431b8e6304d2099c46786890bd217f416f821b142a0a8c13b88230f7d00d6859809300b625ec1b580350e060f4402e4035a166024c02d897b06d600d41e883b1138100d601b90b3141a01b446780890126016c4bd8fdd12be02e405b808b010a286c31f864713fa266470c8a150d5a1a2c13b8e831ae600d421f8e7a80db024c01b90b300b625ec1b58067010a0bdc3c2896504d2286c4fe82470c7e283202dd0b300b601b417d868105c6053c38a89fd0d861b2c34c8a0d0c86144c4cc406d80b6024c03682470d3218da036c0372166233c02d86af0126022450682710c1238640938251142a0b7c06a895f04ee033c0a486bb00da12042488e7c84e342cc02d80110046228411c88d906aa42cc467808b0112021c138895f04ee379c71682758b12443a138c65702c509468598a0d119e016c3048e190cfa285409382df04a6094413b908f12bd094602d86af006e02240a4806d090239c2036c02f0caa01b43f58772829317bc0428089054a35b43df861f1045049e01b90b3141a386450a85ef00b619f41f180931216019c05a80ab010a022406a895f04ee0d0c344865d0dfe1ce4414882d0d960c1c3f38fd507720efc1de8731024e0f947c0821b054209ac6a983711ff9049e045808500f602247348e671ace120413e405b87c6024c01b90b300ae019c05c80b70156022c0428089010e286c09388cf06120b940a48a0d0c7e27f470c8a150d5a1a2c74a8e931cda37dc6bd805b09c2105413b827104ea0324017812b12be370c1ab9014829300440118703048e441c17f4127a166286c1f18093024e27f431f864d141a26641238e630dba3d0a093c685045e053c8b182508127049c0a48093075643bc71b4093806e42cc0a4897b127a257c1dd80b7016a0f8414e8a1b024e0514485808905d6024c1728445119d024e04280891cca3f446ba911901250bae4bd83bb121602dc055808501120b7c1848fd1076e086c174c68705750a76859814912f60ba414e895f127a0bec46782eb04ee0d564928a1485d70b7c3f6429f810a02240438d4f1be60a7c7be429d85d20bec14e42e9a1660ba40a482eb07520a72175c717127a25ec05b80b512be0f841db83bb1216022c0088089119e121c10d8fc71d6e28543e682771ef63b32174d0b3029225ec49e890b016e02d4008802305c6233c14e895f07c20eec243821b04723adc70c87cd142a3dec78c42e3810a0224882429d8112022c7f688d902c50526490812682770ebc1d283c4824f00dc859893d112a02d4010813b016e049c4bd8381029243b41d5895f07c20eec704814d1b8905261c0897b127a225405a8021027602ac0fd829d05c60eac0cd895f077637140a48d9485c700640128011010e468c4af83bb1b8a04a47fc89ac853b242c49e8895016a008409d830d016e0ee41f083ab0c6204146a5832b04f626b2093c037016a008409d8067016e0214044802307c6049c1d890ed07ee0fe4134824b0c360b8c7388e871afe0afc14e82e885c700dc859808b010a0b8c6e48eab1a890b8e44a8067011602140a88ee0853737f43128dec84fb1384064891e84f71bc4094884483ff149c7e640958de63c4201cc0570116021403d8089010e391c6f68d631cb236cc72b8e2303fe))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc38c90091bd2151c0cd8d93032a2c5c59c819f1df2165c22a84db07e2381a3e5c80314791e0e3c18b4102562cfc3a88b2b0b3e2c8440587cb16151e0e3ff852f100d164637086d9231a16443c1440b86d6102a403c12b1e864692401c7e90fff1d448b242fd8e7a0e9417e440b8e7a102a3fec7c50551163e19f852f0e7223f47ef87170b1e1ff4585458f8a2610f42c747fd8a82111c3278b328fd705dc2cd47e98a5e3caa3f3cf3114791d463a890b316811ea61888f268f3704640ba47518f361d443d48b3e8beb17d46f547a98f5246923e5c64712b62ce23cfc79f0bbd1ea6325917d16651e7e82684bf20891e6e3a884148f2713cc16e47898af62a723a8c751206d1e1685787cb1d991dde3a28f128ea3145c3a8477387ba30e23a8c7450bce19fc2d88289033a3ef20a7c14f1d791d0e34184b5087613623a0c4b90e2619c433786dd0e3e1652388c6ff169d1c3e3a490608e17356436546f581023d6a377c0e903f51bb62b580f515a91b560948dd48817102c39846958cf22542347c3cf08164632150c67705411a2e8fd911d10510bfe17f86348c5f15cc0b34325835206841d58e38853b091c317829d04220c9232cc5eb0dda1b5232acfaf016e3eca319c6fb0b6e1aa4396462d887e2382205c73d081a102c4a7872e884b1094232462b85b63f9a311c7491f09188637d87308c3f3f04398461d809a01240d3461384ee46ba07cc0f91a29181e32e91010711175e1ba83368b9f1d1484345cb8d26167637e87390e5d0fbe33884c705750b1e16383ef0b3a193c3248c6a8b3b0fbc2ce8c728b5b19e48a6459d8c120fbc4df429580560a3c14a82d90559163e39c871909b6134c7aa819f09ee151c36c86dd0b1e15546eb800e8b1b12e47f6458b8cf60a1c1d482ba8b1319fc83445558d261cba2a8c52d0a623d3a273c73905e635da21bd003214e412421b91c289c71a5c34a44ad8892151a255c2f904c912561db81a289271184248c2470c6d121e28b86ca890b107425e44818e2e43c223fc3ab073511f62e28a7088f7022c27b90ce88eb144426d446f839247aa228c1c90315055618d8e2682a310f426d414b9d12052c6c58155194d052e0a8814b192d053e0a784851a6510c655a859f156507d639d80ab03ea031a20acb390c8a2cfa1f8c0ed1dd1043e0ab810e877b14b4460438f9f6a0ca21c2c3b520690dbe33d82870ce10ad6050922505690d8605691b501d613ac26b43578cf21a1c0b143558142112426c43438d0e2b3217fc6df0dae0d6a175c685045e458a16ec2dd21a90ba60e38e1685c70b4c35d8308858f0d843cd838f18390ad604283ab014237fa14fc4b3053d0ace2408002854317dc30b427d81da09f214fc679203d0a763168e7485371cb436b866a84fb0b4c7bf401f8836007a13ad0e3052d09c6074884084df17f4851424b80be039406342178842427a103c1cd027907ae39c915e83cb13dc2c741b5a0b2154a0a7c14f1a5a11ec75c414f88de11d469e413b8dfa049e2968568822f1a0417d82b4821f383c66481511b45032609c80b98e0a15a205bc739129102ae2db8f1a812707942f1401182920042017c52d213900668e8824b04c9004601780ab01920044327808b135e085a008c0c900220bec09340118192022400888e91d3202e2008c8bf13de043c47a8011015600640458089010e024c1b88d4302762532049c8bf13de25b405b80b501160224495813b129a0f8413b83bb22360a7a008c10f0192006400880230f0a0dec181823904d601dc05c81eb0125043e00c810f022e09c2087c1b5129a00641bb80ab016e02d4045808712da043c1b4892b07c243ac1dd8e510b1237e2087c0c904de22fc00c8377036a0da44b6894d016e02d4044802312560f8412583bb1cde23a413b89ee8193052408780c923de006209dc3ab027505361238268827743bc0b140aba01e02aa05cc02f0172262c32489ea821f00bc327865113ed032601789950c96262a055c0ab005e022c0a489af136e193c4bf40ab805e05344e186510c8a25fc8be89bc812700440118785140a0c0c11c88b10275006600c80c9029d006610380ab0192006404280250022008c049810f1209024e04980ab019200bc3288645010a021c09188fb11ca241c64641498d060522049c2750192024a13ac207015600bc482864b11e9081e06480ab040d09ce7698f231d9909c61d685cb007109be04280890d0243ea103c019010a00940088023201e043c475859f11b223ba055c0ab1d3202ac1038251842e403c4bf42178b3e23644c14207815603240178085010e193c807890711b20524163414f810a021c0d040ab8192053c01780ab0ca2192c064898b010a021c483843d1ef1053e0428087120e05262238f78815700bc44780ab0af6160c4d48fdb132902ae0648327016e02ac04280110112008c043890702d221c47bc88c90612111c11c8c92819300bc0a482070192053c4ca86491336281a064d00f0292081c4e1802f13ee193c4ca808b010a10f426a85110191081e0a4900f005e022c042864b0ca21914103814d131610f426a85110b3e274a103c14f1336263a0a7c683042d053601789c30c9626da0a4c0b5015623640fd812b8e8e0ec47ef405b8022008c02d4127876e0b8a067c3b5024618c2064c59f13bd02e6017864f0c82) (q (ReplayFast.packedGroup 6 0x445c4c6454d86ee1ed21e3c00123de264c1e3849f8c96261a1e3d1ef0002264c03280630c8a0f1c4c6445b820a1e621bcc42f20990d06325863f14110cde1928f2a864f0b7c0b8c3b7014a1a1c15e41578c9644244cf414b80c6018470183411b4d047639d91dc80370474032805f0296127c42a801b218a224c08e84431106190444391170c9622320a5d0e50176431405681fb1302006c42a889304c221e4003862f064e21240a587e110d2048c1da81a3066e05dc41c886c82974344432401b88b605c4130806100be043c0a590e502ae04140cc818d00360de43c488e686f30984031805f06f1006e030805f029604140ab801b0706275446888b1123615ec6e68d811bf6344c43f89b31f59006e03180610036234447383591daa0ee481d401b828a018c00d854d1f120cac486830b0e21153603180610fae1f3c42987ef1daa0fa448d83b906b1116e42a811d00c6018487289ab0a9a24e422d8f428a9b02b40a2806100be043c08e80650252371c6e6854d1b9e203c25245a98b5237320b8c06100be048c0a5411d84c2018c030817106b2116c1dc81730e1a0744031805f0a86041408e87b507d21fbc3e786f7065d1c36130885502e205cc0e88d5b237e0184031835907720004032870d020a048c3da88410af625f438290bc8e1b01840318359077200048338f8d12f905ce030805f02e505c6030805f02e205ce0b9810f237d05c642a8d5b0002246437580bb015a018402f8171237e07ec0a5810502461ed41868f510af609244be417183a2000448c806100be05c4082826100c6017c08e87b506f31d4c41f426186f2098442a897684c30984461897484c3098488b896e84c33554130806500be19043e4896884c325dc39f837904c21c321bcc8df12ea445c4b7837911ca19044b448e591be25d484c8d5486f30de44bb48df86f2230c4bb48c98a2226021bcc6f30e6e3bcc1bc48c38c8a25bc37d88c286f30dfc1bc8f11000d231603280630bfa1a7c64d48c380ca018c325910712d122fe1da8588916f0a341d048b3809e475a347c3a5079e468434748b18dd21bac48d485f9466302216cc66b0ce20b6442f42bf8dfa0afc2b540b787be02da32ac6551f5e1672454c0290036218c3ce876891432efc3268b9c8f8f30646388d8518f1164e04387c682ab03dc2c9815508fe062a2e3c8a10b8d229639d90408a7b14f429d802c91431cec397479381d20fe418442c38e76100c2f187930bbd09fe10182c304fd21661d4828710b1227e16a8f5f06b51d5e04487568a4702bc0618522911f0e941cd436d86c60db4103484d909a3bd2445cae115ca18fc56e48858e5e253c398488181da148a2a5c54b14b630242ba8a6890e71cf41e7907a80671ce4019486386ce425a42bc6e10a6214cc78b83848aff296c53a8bf70afe30b240bc6db0dbe18d23d3c0a50d0e36622dac2850c0a3a422d2c1770061119e2cf8a34857f1bf420d881708cd07762969067120242c408641af962600b43028e42806300c41f4406987760c4476990bf0eca21244298147035e03bc5b187e10fea3dc4766838b07ce1e9c04082bf11f2035c03485a503b903262da80c8909b05fc8b04845844608b4016484187d21fbc3f887cf1096411a41cc3bb071520d66cd89e0905f123c842482d8b7a106437e8731038e187a002c0052275208e36d86e104e9205e2e190b686a31b7c36d863506a21cba08dc69f21450436086811b0059204e1f087348f2703ac3c947ff8d2a1ffa408c3b1230d203e0e18ffc900f1a0c4f442258c1208920a1c609028516ce2d987dc8fcf1d246ec45558e721552171c0ed05c5183e2fe892c841b083430744638e02118a007c675001d18ce39d86328f9719dc7f847838dfa36ea274c67509d11d4629688f68c2b0eac6ff45b3a22e486a2d1c3a51e39143e39c850e891f0c748aa44898e923eea078cdab102603c2237c59308dd120e0268f3888f30eac1db8c2088b71b6422d414f88f2053c2478489090634c2247ceb1091e34a20a7c14f1d65163e0908111059510de3418511087e134a0cbc7cb082a2cfc2d98b410ea22cac47e88ff0b3e2c840cb8775167219043248b33161619f44578436832f1d4459585b31682160430a8b170b463b5442888150b3e2c8420a8b3f0e7216842ea8fdf0b1e14bc28087170b26065a30ac751165647dc37e878315fa16cc5a087511656160420a8b3f0e72168c2de87750e622ce41dc86e72079168e2d18b330b662d0430a864f161518563c18afd0ea22cac0ec91ef1479168e3a88b2b0f062bf40ec8a3d0232418c58587e7162e105459f880711fa23fc4aa8b390c2a211c78f906f0ea22cac292852f1e92168c59047e78f062bf43a88b2b03b21f9a403c78315fa1d4459581d9147a16cc5a085731e622c5a30ac5b316821b9c38444158d5e16cc5a088fd11fe10548d2864b1666110c30a8227046a19ca1f9c5a707e516ce39b85b28ba71a0476e45b391fa23fc2e98b330b662c2c4038b3f0cfe190c8038b38832f166c0cb84d6900f16cc58585d30c9a2cca401c3bb0f5116ce2d98f428fff40bc0b145d38ffe10fc2e947ff91fa23fc3ff8b3f0bf71a0c2238f250ff21b742fd85471b06367a3ffc7ff147a111c8b347ff8d061ffc76e8a988fff1d44595878315fa07643578b0b0d060b942cf8b21088e) (ReplayFast.packedGroup 6 0xf5c7fc465f8e6e1ffa31ec60323b50d768b880fb06b918a618a837720d91896134865e8c1b000439d8a108c0f40bc34a82248b53059c5f6458d8cfe1a4c25c858d0b5a06e436b84ed85ae1552201c0010dfe100c1ef84ec8aff09dc303454d87ce09b416f844488171bfc205454b80021bec31988aa892b05dc17281d1092a2ada280c7391dbd129600088d90a2e19fc39c86930d8e12942dc85b7106112be2fe863c894b1a4c39c85e50f621cb437f90ac89470eec7e8449f8cf23ad223fc2f702e1102e00083d1081510a65cb864b1735107e34380a5057510165ae864b16bd0fee5e4864b17950fe6123860e878f034c1e386c08537000433a86930e721b040698925053619ac7d286d70aa90f9617d80d2878f000437f8c391f4a1cb21bec6fb0d3e463c75a4341875618a453f43358a5e417a199c3ab20e10c66518821f14c10afe1eb8e9e85671b8c134c0011f7109862d8873b0f3d055e00085b1222a0b0c0ab41738d3e1b920abc5b12135052e0008334823f152c2bf40d38cea00ca032c6791db5018e33d871880c30a0c0528061083e10a480c406180020eac30a802d072e38ba02fc5fd0d3e19b43898e72803b38a40d4401b8002047c18c400581ea04f2000c001000a0df442a800180360afc000401b887a000600d8001000a017c0f981728037001402f81f30e92356c1d8806501a621ec8044001800a0dd43da800106d624646ad801d05ee2a7c1d8805f0e92006c38c405f9ab6001400e82f700ca260402f837506d6101400091bf153e1ed448c858100373dac00d405f9ab60074002830300ca017c446865110e9017e000801d000a018c02f806107f20fec37c81232246099a030c9811ab61604030806306b2246403180610b510196002806100be436a00ec01d000a018c02f837b04d10076130815700be018c13280650946448c00e843f02961e2a130c157000a018c02f826504d2086c1b580011ab61ed448c8e4121ca034a0abc00500c6017c1ba826882973c0400240e3843605c206ec7491e41034e06985830aee21e2069c8750af625f205ec73d1dbd02ee8438162815b0eac6ce401b8d06261a00cc22b0709001e0ec85d4800b02f4000806500be034c37d910900360014252849f1325001600d806500c2018c06980bd0df618e48b0910901ba0014003800100ca017c3259139130d001e00c8001017602b44c9888d134e052c2bd80e30e4d001606e801b00ca018403180d3000a02f437d863922c217a446291090c6e1a2400c800100be09840038993134e283c2518ed50af612fc4248de51cc23b047638827025220ac32e8f731f35001e06986fb00ca0184031863922c2006c0ab8019017a034c00286fb2212019403186390036037413085010bd2231431b86890002017c76a857b0c9621244278d3f1cc23b044f688270ec2196c00386b684c3223432588828297074400c8261111a076481f898081bb140400d806500c6034c05e86fb0c6e006400080ad00be203c395814b01ba264c25184bf0565052e031806100ca0e1c6a6863922c2442400c833302960d040ab414b9c2a192c0a58926866701844468933134e15ec0948da685670194030806301a6001405e86fb0c72458400d83871a9a0064130805f01ba223449989a703aa15ec094913d1baa37846568ddb0782138415940dd80ca0184031863922c20e1c6a688b1221218dc344815704c2006403083410e12213c3b086b70c960f9444186d5124d006e032806100c6034c00286fb0c7245848598637070e006400d800104c202b402f8997112621844d584a3094a12fc1e384af01ba203c3958b67227a35341c08939066604a46d88dd51bc2376c6d381fd07860f0427081d50ee103768598019112602ec056806100be379423f8d3f03f60372257d0b30032224c13080bb015a11fc3c3898088ff42cc02f8065000225844cb43c78aea23221a0c01900ca017c2bd9139237d034e00280bd2166017c0328001131a128c501843f0682279a05ec0050002019402f911721ae2632003c4e101a5001685984af078e00640008261017a02b4030805f132e224c4fc80050a9a07644c0847f06123afc44b400580be00044cb861b0032018c30682650456189450b847f000a001a312c61b0681183617d8341142d15364fc85eb00be01940008997094a02f405680630a9a1e54132454d93f2232c02f80650002265c25284a3085e098410d860d103e1fd40db8513142d12be032805f0d1a0f1c8598d5a878f19042578645078d12be3208001095e0afc4c3915b0ff112be3208019095e46fc2218882895f006413080bb015a01942a6847f130207ec2c081d9095e44f22a6c001088e261a257c6251c3511fe032805f095d0f1e000806500be264c34689f286ff0eec6c48ecc857f019402f84a28033006c1b8801b000247bc00c837f132d006600d91ef0a9a0f1c8f780bd00be007437b82bf045e0bec00c42bf878e47bc00089190dee19f423f82bf0066264215fc6f700be018c132821b1d6e1f34720800100ca01843869161229e1fe44c685ef1f9a149439c82be8e1b00044be857313021d1428b907e88ff006c8f7800112320f1c37b8261017a007416f825908ee063c14886df0e1a1fbc1f383b9077611fc4a0470da3de000448c83c70dee1f3c22d8f2c8def00044c380010c82))) (q (q (ReplayFast.packedGroup 6 0x1b9c37586e918162d6c5f785fd21b1074e1d5873b04920d34303898b131230445308ab717de2fe424f82e50dd23b54689885303a21fd41f383b9056a2c1c0e98b5b0dfe0c6c61c82c70586199a0e9c2e51daa214c3fa83e7108e3c7c3ec86e91a2607540e98527061a390409483c10c8a08742ad83470b561dc215ac3ab062a048c26f83850352082415a4559961e28c42bd8b00893f3044530857b17dd072e0e583fb87f62f120e5c007039630745338019161a1014603858103b20c9c5ae83d7015a10a2193ce410dd6086c1938d12892b10e401641cb800e072c24a849f075640bc2ab87f90c761c8c45a45578c963d5a2a8ceb71e5a086c08283e0893f0eac6088c011b0e127c5ad831b07ae22d4455449f861a3b4c72086eb1ea2214c10d81050fea0f8224ac007080b1cec817434d8a5e22ea0e5c0070396006441a43498e76181a0e5cb0700330c5400c4007a166001a034c7371dbd01161ee88a4800f004402280690ab2072c1a683fb106a0c3c163800702323cc4202885f1e5614bc1a444058c96301c5fa862f1092214c3e787f50652086c10f83e11571001e003811f0b7a10141a4885e880b192c5338581180d001e41a83fb0df6001c36e852d0a6215448c18381080a18ac1dd8e9a800f168424a8c1d10be29a479f8006892b0c3c3258543020a04842c78f510ede1bac5fa8b5d048e118c44344298b3e2ff21a6c2c71822300421481191e622fbc2b9834d05863caa214cb0718022f146078c11058e16846c38a61000e04142a186dd0a5a15441a6400783b23e2441987d50d6a205400344278972127a212cb4515463dac578406980d20b1c161848f1b06107e2a1811113ba00b2018c177077200c21f0d0831e1205c2192d1ad1609077e136844481df300c2cf8bfa80d301a408c83250db214bc29980ef0a621b7479882c72306091405086f6825f3b647af873481df03bc57581df025d0d366088c0f178a2fbc5ad8b0702ce0eec42488530fc21fd424a43498b3e2ffa192cf2b00d102d605a8b0e85d30edc20f412f8e2a187a077c16f0c3e0ba439840698ab201141c08339064a1b74370852f0a5a14cc298811f027e373456582c700d2048406fc6f7048a460a034c045023e0b1c30d8ea90672365c07780df0d3e46048f48ea11d4a04bc2ab80690395037e39a872d16de1c543ac80de80d301a45fb43398df60b1a192c543024204442ac8381053a120c016821101cb099c0728262853b20242a040e581ca01e20e2cb750389072e2148b9c814f048c43140458e76092406780a70b6e16c42dc81cb022204840c58011008a0b1c37d88a50b1e1cbc063829d064a18e214ec2450dee0a72022c0a70b7216dc02283dd0ea61cec0d585e6864b3be421342c38dba15420e5c74d0396004416188a5058d0b0e05382490b7216dc3a980c7058e150c36e85330a620c948c18097048a00b2125c2630496099a0e5c0a70b6e1ca4395804504921cec16382470c6e0d4421240458396029c2dc873b082e18ac1f080b10089072e053872b0e5216dc39d8417019e09241c0834d0692109431b82c6816b087c55d40a78e76029c31082c6814f1cec0538d1b0169029e008873b05861cec20b80cf014e09241c081cb0f52070417480411b1e0ce453440b580221cec38c8417016a033c3d482c38dfe0b0c39647a987021ea205ac0b50182030c0e381c11126133c48347a987c202c416d804585a201123acc1c7234d033e06785598246215c2a140a78e76105c5cb8c11181e2f1453087a9014e2c1a20bcd71023207b4100c549099a179a053c30f04922fbc3748989130a1cec76a857b1092211c4298f510f9e1f8478f87f5020a041c0848f81092a0ee41dd8b5b0dfe1cc42d085b117f2149c00485590ab6080420b8f8b0eb206dc05344958aa60fa424a83e68f5309245f78b970e76048c1da87190f5229846b888c389a215223d4c12318223b5442387d90f520eec46147a98f52230e4318b5a8cab1e0c32a48b1980222ae2cf8bf8912f00ec40fc30110f51dd63ba85b9103d1fae25487ea8a8b1ce48434001800215123abc0010ead164e00085928a7b000429e468f80021a3a161c0010585077600081dc835f00040d744838002120a42bc00110ad22160008884908b0004422410d800204322c7c0010b1d1c2e000870a8bf700042fd4831800220c223dc00108f503e600080f89127000482142cb80020b2a446c00115291e36000878c83eb00040fa44e38002138a32ac0010ca90ad600082b4842f000410b44eb800213aa13ec00104f90b7600082dc910f000452f40d980020362441c00120912176000885c90f700047d04879800222aa43ac00112a91db6000876c90db000468f4673800219ca434c001237521960008dc090c300047d7485580023f0a427c0011f65185600086149083000452e483f80022db21e5c001079520ae0008af8903f00044dd431780020c5a0d5c001035520060008b128ff300044e747c9800234aa3dac0011e2d1ec600091968f3f00048d1479d80023fa23cbc0011cb51e5600090a48f170004860478780021e5a0fbc00103ed1d4e00090388e4f0004811471180022002386c0010f391be60008fa4818f0004063450d80021432016c00100591bde0008ed08dcb305c64a8b5e8dab19d42d94143875608f42e781428d1b) (ReplayFast.packedGroup 6 0x2c3c08c8b9d061e167c5ff852f0b1a151c86f8c1a81e3001c39c803101de105c53440938e72024c08f40bb83d602ea077c0f101de001c39c80bb03d6001a078c0ef01e2049c00380ef006221dc320877514c5049e077803101e2298208fc77b03e9024e2dc809281e30eac0ea40ef800e03bc5e289630c82050c5e340ef81e2047c00381270c82094408c8f4501de050e33f85b2824f047c0038739082d03c608f810b00622c1c0938ab7172e262c0038739082e04647988c0117de15cc317859f0ede21244298bf90f9e1f843fa852f0b1a3e046c18547244630341bf8d4704ee2d6c0bb8fd50dfe20041b8859b077e227c26380f11ad1049e2808006823f042c01880071496047c2808a1e823f28c443b8a61000e0c647c086410f9a298c7bd87dd0b660ee433a8fd504ee2992085c143000d035634986c08063035400387390286174c085803101770eac05d40318e72174c0188bcb157602d45878c09173a3e0418781d90b3e1f4c3af8bff104a0ee40f0858d1872306c344803384ee47ea018c7390ba6047c0188127067a20b41928f6b113600cc2c085ed1809049e39c85d3006206542968127043e19043fb80331052419c29682510e720444090827b105a122c706819109521a244ec8c1284f70d1407781918e721a641a8888c824f1ce42e980310dfa2bdc582832515ce07642c68e0d0b7a106433f8719032e3b64398819104ee049c1a78e04832b1ce45ca859f0c822e4c5cc86991c1900c637e8aa915262ad455181d90b3e00c4559411f828a1ce42e9811f04f60a940ca87ef10923b5432085a917e21f741dc8f37178106563e7882712221ce42e983250a5e16347a2867f0e32065c0ca82770f0212a42cd42a595e22e545c8821f0b3e1ba443f9055172509ee5498ab515622a8c2cf876f20aa2aca085c145000e03540a18739178a300458382b503b2167c5fc87ff09822e5c5ad86ff021600c62de841900621cc2085c2b51822042c5f740d5898a001c86e80d5067a0a94003823d04920e9c55d8b0f03c22fdc75d830d04f50e9e06a82a5000e08f41248145074e15ec2ac84a515622fcc2f6889a874f035419e82a5000e08f41248ed3084a212442387e10fb20e9c2018aa91ed62bda201c8031d9a2ac413b8bf2874f129400340d5854a001c11e8145049203541d384a5000e094420142a5800e05141248bc518222c1c24f8bef054a0c3409490dd0eca0eec5cb44038dfe02ac39c84030b7216c433f85170512026c4278773018d0e9e5738a9b168a0e9c10f8e34854b001c11e82490e72262c6088ab717de2d6c76a86ff080619fc28b858921ba129442480ab0b7216c42408b97181a1f04046809b04ee0a944279020898b22fc00344c1978a30446008b9703b23592019c0110dfa1ce434986750b96421c019872d0df2282a0a1c7391e9503561d58143098a1bfc06a91710ef6060426044c596be15ec5aa44c188061c9c30644318df6451a1fbc6fb0d1d0e9e5af8a431daa2d5219cc52d11190ad66088d8718010a7629385870ab5079634f81e484030bbc17c80c680f301e413241e5855a119411f41e1973a2f2c1dd8b5e80871c54397403b8df61a7c39a4007800e010c0f08873079e00ec39e80bd0ffe1a543f385e7101a16dc28c887a83c31cf40f987fe83a707bc0f08ef10eae06241d341cb8b86031a021c0071dde010a080c1010395010e00383b10e7a1c6405e8679003a044410080430db214bc29f82b50db207bc0e981e51dd613520e9c73d1c561cc439683c509a22182021c3390402001c0218871003a046409181110e7a0fdc0e985bd091638ac14e8b750acd0fde003801d024208040218871076243b4088873d0e32150421c84c5005a08440e581c9031616fc23283f70e5e103c1698301018d0fde39582c70596326a0e5c1cb0e61010e19c8007003a010c0c681ef0222048c21481210e7a02f47e283f70832150421c84310b86130426f897f0b3e260a26fc02d110a084413244c187a211cc43044319c56057c2b443f7800e00740908123017a3f140c682010232044421483b10e7a1c6433c83e3023e150421c84c50b3610c477880c51dfa13fc108872f07ee1e4c42144318e7a04bc39883d30f26324c2184201800e007409083b10e7a1c6433c80850332026c26086d90dba14b429886f709be0804397840f23020b4c49888da8403001c430872b09f6080416344df8e7a1cb443c84d18d520b1a260c3b10e7a1c64268854088530ec439e87190cf207cc1a6887109822dbc0c584290b721882260c5b11f0e1304822442996de062c06080c307f716e43568732869b1d5404d84cf1ec616dc2dc80c710c20bc470f401d8a860ec439e87190a5e14cc461801d034d0b0e1d8840a856b21c45b781010e610876398919f0e5d08061228c9a83a72dbc4a4818a839741145b74095831621c2003c00703961cdc3ff80950397001c1d581cb03a607540b18335040210a4603420183a6001c1d581cb03aa058c19a85571161075608c873b03da08040d441d3800e0eac0e581190c6202940d381851e561524298844900c2211417441cb800e072c0e98c0f0692058c603859f066a2ff20e9c3fb000e072c1d581d302c638dc19a81d5023e1bf429690670a82360c088843904d21ec437141d582c6155c6088a61156e300417281d91a26)) (q (ReplayFast.packedGroup 6 0x15ec54040678b0215cc5394047965a167c08a8b228013001c32580471856318c5d786e902ce17b4187876f1092041400486630a4e310a023c5bb000e192c008804700ce167c08a8c2280cf1ba40b3884910a61f3c3fa859f1e6e0ee4033821b10fe3e040828663174d011e5278a730ede04142cf866314f1007e381824706e2007c00885bb00ee099c422814d0212038415883091dce02bc08c8336800f001c124804682631cec18d83d71cba0d8c2dc80fb027a0e8c013909282131c0c16882d305fd007e18f8130800f001c023873b0e0e0b1c21e85111e8612742ef85312001001e0238633000e30cc37489f113ea1c0c30d824700ba0fe459a8c6f02ae312c2938175151205b42bd8ed5176a3d4c424830f020a042408380090bd217c42f98e630e96007c410846508da194a0bac73b057e105a0abc0470e06055a003c651008e00443198045000e051e3a9873b0c1a178c2dc850c808f011c62d82a50c8a315c03980470022051c1618bd4828f011c61386e918b6191462b805d164e1c0c12382a503ee31648f78a7d0af63b54424884710a61f3c3f08f1f0fea051c5d5816d86360eac8b883d702bb03ec1b141479f023e2410d81050cc630fc1f08ad1036e351c0a3829c80df0f5c0564047814e011a02ec70306d20ed4189801110c622a41b38769048e1c341ad835f08c62c6a023c047166a01bc0238c6b0e0e0b1c02e8a8918d61b9c2c0815d176a3d4c082859f1e8a312a02ec04700ba15cc0b6405d808e01745ee8077023236ba0b6cf3118650176373870910921f3c03b837102ba2ed47a98f81020a01720aec3ab22e206248f3406f808e01bc2b9857d056a30cc1288c0e80df011c59a80110586091c023801117ba01bc231852d091e04ce6c1882a80e700441a7406f808e01bc5448c330dd23b5442987f50b3e3cdc62583b90a5e02b45da8f3f1ea501be123801106e201cc619806f15922ba40f48817070e13f416e407386e2091c381801102ce212442987cf0fea0afc5da8f810436098c13382df00e60f9c1dc8f9f06b2205c09981358d561aa40634047814e011a08ac43d0a5e123c2a380e39b0604440164047808e03861d88011081501be1238703002204d43c6811500de05b2023c3510c8a011c1ff8b3117b20384542858103b2038c61780ed8e0e3f6c16340e38c8a1ba43178d1310920b7c17287cf01c62b62070c64506e23cc461785730e0e0b1c03b86e90c5e1dbc42481050f9e3e0402ec21b04d60b7c68981d102e9011e1a8865100221c0c123800707f20c941df82b500ba011c5c68afb17b603845e6831908c2124c36e86df0d5611f406380ed1a9a1cac2b740ed80ea124c34483190c021b7c2f486dd08c20c3c2dd82470e06004409b82cb02ba099413882f901da2ab4250910302ee38fa0aec21701d3120c2a340e18ede167c082866317a1011e32882b5000e0c9412383510022011c1dc83df07ba031c0708a3903b20fa43f8884b0c5e06ea070c07502ba086c13282df01c203a41f387ef0fe21f3c3f0884b0c5e1c24367832b020a06840bb85531fb62e820aed0c9074e07440ec82e5149a289c7be83b7013234e2023c651056a001c1a88047147207640ae806703773f6c58a415d87f216ec008825d04b2057458a831908c2124c36e86010d56235423e84450f920834250415d8dd2344c89082e5152e413c21e8845044604960888000808f1944003832507f2091c3818011024a0c6423084930dba1b7c30086ab08fa3534063813700ea0b2c0ae826504fa011a0aec011042e1f242504125837604945378ba103b210f40ae82df05ca05c455f415d9066167c0829075183d04960338a4d0ede04140ef40678c5e21443b186e90b76091c00881d91a260b7c132806700e2057440081251a99077e2cf866314ed06ee1238651043609640dd8a6f174230c40ec8f810fa61f5c3e7882510a61fbc38483ed036e1b343588abf03be19720ddc6e90c5e21fc424884710a2214c3e78f1f0ec61fd41948f810da60c2c4a58a4d1a9a07641738f3702120494689855b02ba0b840dd83f280bb1944003832507f2091c008833d00ba053413383b907be0f743c382df219a086c06382f9068a0dec5c64345874e2bd420a8a97147209dc1a243bf8ca247bc00343a79d9e0f9a071c0e31f01017612383590e060d6c535805d002216ec2308801027a01c406080af029a099c422830886f72bec5568bdb04ee0a8c8188fd486a319141a883ab063619440088247000e0fe4192916f22e21e3c2dd837a856b1c1c00882b50b0215cc537834f869e0c621bdc16307fa061442280c700ea12aa1a8c3d7015a167c623434f8b1e419a1a2c1d91c090cf619285bb048e1c0c038807510020d6c1af83dd1ffd0c9622f86a909210c6612391cc854b300413dc65118b50946230890083ef316c32283f918ad078616f81e083eb0dec0fb41e1877203c20eac1230bad065618181918cfe121a093c4bb0cd5047e1db901082170bdc078c74903e641ea077c6a10d46031a018d0b3006102d61dd857e812717043d081c7067d00c6018812b000d00c605a80ef182200c453480070e72042c58780bb1332092413080f117ee2ffc04981050a4e1bfc37d86e4821702d407780310fa229a2078c5430db2024a05ac0ef182200c4534800701e2042c6048501016a) (ReplayFast.packedGroup 6 0x24637486eb16c9006e37486eb16d1004e009868105f6006c39c86ca8037144c00440138012004c33f850e8027002439c8013060a0b12009c0090156004c8f7801b012102ae008851d0c1a1a7417986c48123002407381630121006e003870700221bf429686550156006c6c180df07023f1417982db04c5037e06f80aa81d3094c10c401b802214b405580df07b2006a06fc6fd01d1006e29686fd0022402483384350226006c37687b50422125c132826710623fbc06f40e9818e3ffc06fc5c50ad102ae39c8949109e1672009c67d002243dc2218013014f1b748d8888280973cc4020c70108c214b43769066803b028422040198a2610f44d7880b0155002600e80190e0e0b1c004823322ed007600480a70062002400c8041076a192432780070cfe423c7f18b7d02f200742be804a8083001c1d98681022e08ac17d8ecb057a099413183770081029e33f844720ca473c08980e88013002403bc1b90061002600c80110c9e192400482910bf62cc2004c0190c921944004864f037231aa004c01900ee08f4324864f000e0edc7f18b7d0dd6002438488490f9e1924327800716fa0bec73f817080ef00442fd807701da19243278019150a160c324864f0032001c5be874524220644181801c80ef00442fd81630c92193c00c800700122df4095801c80970424053401d8c92193c00c8ad918d22ecc17080768033266c018864f0ca2039c00c801d009615dc17582491865012e00e82eb003a006407386510c9e001c5bf87b717ba3b4c42387d9076e012c54480df1866200c2028bb4803b039c328864f03b6266c0ea801d000e194407380190c9e00445bf83ab0096037c619810d062a048c42b83850a8e3c3c0c282310f3904360038b7f151204a476988470fb205843838011166a0e041868e411e4e0d1c10d83b9047618cc39d8621114a203412540dfa0ce3cd408287fb1669012e0088f31021a07b47958119035214c406f804b0a910756073864f0ca207540edc5770b06266c6198f311511075607380070c9e194400e899b03a9037e00886d901bd07566378b7f15b62ed41708bdc803b006407386510c9e00440ea8583003a0e944cd81f51511075600c80e70ca2193c003899b16fe00740ea8b3503e6188c1d286eb223e04141a681a8803b0064073801d022210a200cc99b01ce1944327861b000e31bc5bf82a50afa0c6414c80bd17ba076c5da827915120764192801916690c962be832684f315f476988530fea21243e786290aa22cd20edced310a61fd442387d90dd60eec1398d65215e0f9c13c914303b63c1a18cc64f01ce0a942be8651000e2dfc6378adb06322f74170816317690c6607386510c9e0a942be800716fe1bac0b18bb5003a04140918f53166900262be85830c9e00247988a7c832b1d1c0ca42ff87560b9e3418fbc828f0b7c344814685c309dc139420781ea081a003c00705c2089c00882350dee2302157c527055d0b868bb800685a717e421d90a885971bfc1ad836d1c550ad6024804d03510ac642081a8839b07341b141bb8a7206ea14ec3dd0d3a42d2128c44304a10a46148864516110a465868649167506e634181b884e3111c3e542518d06423210bc54111c214c40fbc53303ed08363a48eda840b1a140b241f7846a089c01640ab9e161272009c013089a02ac074cf250022184436e86d701d107a629680c883bf0a4416787a483771c147b741539a3a365c0a98e0e8373111c84640ab8022186421d879680bb146c28580c6800f0044003805d008f1d1437f80ab008e068637f83df0b721cc2076c745016f04640f684170a921afc2f3407797b219245e2405d81da001c39c81a100ba029c03b8030814f193c3de405d800e068439c80ed00ba01de05d807701231ce42e980110a26015c33f89af087a3f7c162912b1db2024426d84a1033e096c12a854721d2000203bc7390ba6029c37f8011016e1e0c2968f31201220c46c184351f8a20ac121826500ee01d4427405d800e1ce407680310c9e19242be80a701762cc45d9805d185e1dbc2cf81051e8a311a0d0c739002219d434983c680bb19fc2738739002202dc3c1883100ba031a0bac1b90cdd05b629786e282cf1c5c7b341579b0600b20a6c3dd018d051e38b8c9c82870edc15d411588921522086c6010dba17fc0868542821300443a2867f0a2e40dc3858fa681db001c073c011028503863a2867f1dfd02b63a2819080ef1b14073826480bb146c365404790620642004c57d0c9e432a003c00701da0022003c0070c9e00c4039800980ba001c05680070c960174320800902c230dc38382c700ee2a342bd8047177200441d5831b0dfe1cec3c783c90a1a183203bc05d0e0e0b1c004837100ee07b43cd404782ce212442387cf008d017600480070c9e00c40088633008a051a023cf5309963e0430590c68013001c320864b001230dc62f8011008e2a3402e82c317c10176003805d015b029c569405d800e190432585731daa167c62788530fea1ba438382c71e6e0ee429780ad040a2ee2023c0070c82192c0048c5f0c9619043f4859f189d0026003864f001200c200fc3650ef9002600f801105860174003864b00ce091c38183f902da00245e78aff17ca2e3c37481670bda2124423843d2025002602e80070c96019c2dd80110012011a033c0671856)))) (q (q (q (ReplayFast.packedGroup 6 0xc20ac67907a5104e8f7803088070fac41543ff8cf212cc27984d287f7048490343f58dee0aca004c5b900110fce2df84b087df16fc3548e7286f70ab4851828d005903be0778679214619ac1fe837a821b1d540f9874907623d8c244854b0a120432198c3ef0c29071e198800e813b015c01840138cf20ea4143858b0146027416780850f62036c0e3801306ea12cc33743ef851a036a02bc69300ad0c063f58780829b1cec08386ff06ea1cb461c85b702990bc633a90e6822f19043258ddf022e3dac56f416b86020bc40b580c687db1cec7f041bb805206ea08dc5fd02350fae29889dc82631a3409843d187ea225a0e9c4ff03a50b2e0678942856318c4158407387a20b2a025c07300950186044806082ab07240aa43e98d3e04721eece5515810f561d585d882bb0eac8b740b78e7602da0adc31b02ba0e7209ec6dd02b6151a02ac055027902562de8e2a801307cc004809482031b6408043d38e7a3b6a1e6c28d10550f262de91c6878f1ff43e943bf8d2601aa1dac1c9018d0ece23b8002875b026466f43a79582416a0a7c14f094200c21d1c28507dd0e1e210837685270ee485a416780ba059a129c3870dc504be76c82931ebe04bc0608252870f086437b436786ce2b0a1c2c3df02990dee25980c686ef3bec80643758d4e1a94063436d8e7a0f4c8204369897241742cc86dd0e3e16b21b3c3670b0215cc5104367944a15ec55e43658d2619d47f6866b0dae0cc21b1c7cb00050d8639e80c101860f541fd435f8d620a8a1adc85b10050d46563859f15a10d3e04d84d8839719fc39c8693124a01740e543458896185a198c739066213b4193433d8aea2f5a193c7390d260c9c2aa430b861631c219bc64318c10cc676c8f5f0e5d03e652883bb149103d601680f901ea15a2195c43d0ce5060e2e08182864f3f9c396412784ce02241348127005908de879823680bf1bec34f85fd0c6a17f434f86fb05aa017c336862b231d0c5e37d869f062d0c9618883bb0ec90c6633c8fbc862f17f485182d50c69071e1cd81c707410c5627181ca861330a4184430b976e09dc56e42c99882136214ac603052a0b22182d0c30f8d0c0e288867909b50b8631f8a90807300e4328864f15110b6e47485fd09d21a441f540af818202bc18442cf8c060b2625b8ff2854b167c63342978b3e314200fc5030ba9003600f837500190a467858ad5005214aa017c5fd005d09e627e8cc2821b2184086403995221934545400d80720032133c66d0cde022c1344265855645fa131c4ef1101094e06285c6801b0eb4006425182522dea125c1291ba2372c3598dbc842f110c10b40a78292111c05341018a660402120c5830aee29ba0c6d06720123f5c6d485af097e063211ec17105d20b3c13a42378916106425a8187005908ce0b8844522920d0c104808900a210742758615115e35420ebc6ff03ad08c62f48ba28457086c15341fd8f32111c1148237000107d604480850575076e37e81d78e721cc20e5c8310d8d06460c88c270afa2fba0d0c3310eb906462bb803082c341e44058f43087a14442988ac482b70484088888282a7452441f8342828317140e5410382821eac0df815281fb04fc0a080fd0205056611791768297202c71941138a2e4882084c0eb101d041e39d81a081ef026c1b040df829217ea06dd1a110d102ae3d5813f00ab14cc2a3403d8b0600f2029c68719a1010615e82bb05de0a5a01ec57714a9006e0508052801b00342a08d830a86044c21c819080270f6c1ec878a801b0dd41d686e10a6614c40a5400983e639ac07b88708007006c00191ef0011000e00880070012000c325800d0c8a2df4009805515da0bd40258b650dd2444c297843d02b6360c2a3810502223d44016830b1ca5004e0208108801b00248f781f50036000c325800900aa076c0ea843d001a29f451c859f0ff6036c53b400d8012000c3258645003607d402a81db087a1bac0ea870910a21d8c4238f1f08da004c00881610b3e037c094800d020a044409087fb02b2377c89085cd0a5e056c2af802d089e02ac729400d8252167c375854720ea14948908c49136a26c42ad89d70aba39043fd85a70be617c422c803d020e003206fcb1501be307a0b0c6eb0e12211c59389cd13a23164613830d1c821fec01e810702c1075640c83cc831b06342f041618fb204a4793834703fa0b2412087af0e9e17c4294875c82b717fc22e84330a7610b206cc3111a4d006e1288008800700248f780130012001c0fa81b900062de45c38a47022e2dfc2c085ed0096006c02a8aef0e122124423859f087a404c5b88b4b02c60d5c1d5863b03121fe40529149127e069406c851503f5000e0dc81f50026002402a8003000e010483381611bbe075408285810ff5000e004843d0dd6004c0fa80670e1221443b188471e3e1f6442488270f9e01540dc80030ff639047a0810513ae41d430591e718b5000e00980670dd600242368197147e2cb459a8b190b3e19042f68129164641d4082815902b6075c2e6855f0ab61b4c79383470592104c00184e10cb5015600880090246215c02a41f585ea00220edcfdb001107566f18a8883230c5c0a541798e7a0f3c310416198b6190462f4117800e2dfc3208b82821b4074207410996ca15ec52240ed820a41e206fd075020a1fea055c245070d) (ReplayFast.packedGroup 6 0x1904170430182121d1c775429d8fba11cc2d94147862209dc2f787ed028e02d20cdc19b1c810a5e151911d0f85088e23d8711068507460d3826d1a81068e7c487cd1ef60c3c1db82e902e209b416f838d106605dc0e8901082eb0eec093416f8a7a2c44016416783a236920aac33502c504ce11190808217086c1d940e39062059a007c00317ce2e241dd8bbc801b00345dd800f01c6042c0b140e3801e318400680e31775042e0078c61001a2eec2cf833518a1038e1d58a0d014a167c62881890a5e1fe470e83a1050604ca007c00f0e7600345dd83ab1dda068a007c00d080a2eea006c00f001a2f8c0718b850776033c0938b3c81c7003c1c18687014a0edc08586ff141a3ef4630859f18a2038c70e852f1b0608f44008376824f049c0828f890f9a1f3c7bd87ef0a9a3f52093c0a5076e420c0d381d10b49042e007867b076e3ef46308127052d003e0678b3d001a2f8c57081b918da276c7c087d30f9e1f143b087ef001e31dc1728ec9036e0a8c15484a307ce09b40e88c75011a2e141dc810b0d121adc16385d102a23182085c6ff18721cd4389871502de19bc0aa81a4801f033c59e81b918da276c7c087cd1ef62b8439c800f021631d413b844b0a9e3f52085c00f053a1bfc39c83830d2619d42aa81750e5a0f7c27b81ca801f033c59e81b918da276c7c087cd1ef62b841c1800d17c62e14766847104da31d400786750dae139c19340d98d0e1f2400e8152801b02f400640658e920e943d9400d8866003457080d90f9a3dec032800d0e922b8463a81a302162eea06cc3c718da116c75d8b84801b3184506859f18a20b640068c610b3e314422d8b8518ea058c5dd80d9047231b206ccae104ee2cf4186852f0bda276c83987e310520c0406c445b941a0b0a225cae104ee2cf44ed868a8867033c59e43c787620b9a085c30f04ee351c1c481770772042a0d1d17b044a31b2085c0f103e60ec40d18105034a023416f874902162b843d98c6d043e0f1c1974393965a18fc593436f8e7e19f483e433788662cda196c02d10020e4a17dc3a5063600dc205428f82421bda028d0b3183a00c400186771e4a11dc3e58051132a089c41542398e7a20ea00bc44b0542005a109c2131f1106862f6821f065a2aac0d087cc845309dc6c68f888413116c7c441df897e1f2a0ddc3a922dd066e10d85f4808745bc1eb804282d318cc0838045018d054639d85110bce0bd483c819b1dd9044e86686c280bb001c033404980ba1d140b483ab10fa054402880490225017610482290cea0174273828e80bb08a41fe83ab041202240dd805d03be060430e81508453058c5bb41df9fc611e406941bb8cfe082406a81de82d3082414790cd16ee1a5c33a86c282a30824067823881eb415c36f836e81c702943a1852f03fa08a40714079843e0c3c6b740538a220542017ca2904ee2942013c02f019e2cbc2968541085e419c08283bd18ba360c1f58fdb1e56009c5bd830d019e2cbc0298ad71556217c19b8c650cfe05a2029c9e505f6217a017c11120cd009e0678b2f0a5a15042179067020a0ef462e8d8307d63f6c4f2870510021184013848d037603d42b5802f048e35340e784fb18ca3ea410d821f15ae0edc100805300f1118638280cf165e14b42a0842f20ce04141de8c5d1b060fac4f2802d08c22b5c4228463a1c60ba2230c21f08c10bee17d884502e111864f281af1f52319222ec1c103861e8222cc6bb0ed906f60d481bd034d113e53689fe8037048400d4437955a479456842d39b6a28a2126c24d057106f60de86ee833b1cec2888437087e0b9c16988070f9606747c38ef70bc907de0fb88c086bb0c6c1ae444d875245c2149cf7b0d120a4c7ea44418d3e12ba21dc6e1063a0caa208c7130e2e1042209c31d082510d609088b30a8d01963a480648657360c195411587d604544154433968618fc59e442d8c062132214c31b07ae40b2209c2230b690cde19b8c088037112400d4211848e3e4a039c31d004e1bfc108807287f712cc0ba43a38a4219fc04d828884cf099c33884f905b90bc6044808505710056141801484d71ce434982f10aaa1cb40e7805c80cf09ac280806685630464158426b80ce1ce4908806704d6105c0018365097e15040e3c6d90dba071a1b4c3ab0cf244ac16d833081df078c0f880ee862b19e406a42db8cf210e425b84d284d7000c33c80d500cd05a66b088e9079a0b6a06ac73901a903be33c8715033a135c04584b30629019e03380030cf203bc1db83eb02d23b948a483432256022c41582230c0a0e8a0b4c3eb076e05a484183fb022220ac4228187850a0ba2077c00300ce19e4077811787563ef2077c0030e0e03bc18b8609058d03be03380030cf210f483c8475033e3ef2033c0670c12000c3278031002210a2033c6090c9e00c4325818700ce105c00186090e0e19e406781170bfa061c1c0864f0062004421e841d061209ac1b483ab01de06041ed8eb50c3a12dc3cf4369862e000a135c43d059609ac12280710ce50d5625b802c830f18243278412824f12e433c8edd06aa41141b487410e3e061c142812688530fac21e8f4320f2049409082e9050a1bda092c223045a04944224425a01e0b6208ac12102290b6633c852f066a12e46c1905d20a6061c13485ad0e4a0b6220ec5151ea9019e7ed8066882f)) (q (ReplayFast.packedGroup 6 0x4440c982b309060a140a140c9876e3cc4124806d0cf60f4c8ce8041014602c437e852d086a032408882b30906061a064cf3104920714511813a81830edc798824900da19ec1e9919d0082028c05886fd0a5a05c46c180b99df620aa058c0cf0535028e03682870cf6092437e8fdb076e14b400982cf0a8a3bec82590f5105501b637e852d00da452c6c1823d1df608da036c5011e6209247ed80bd00da29b42278687014a135c242914880db01b405180b10a02092437e8fdb0a5a148c841811f088a05c40888483031610e41cc83a68163140412486fd1fb614b405183f104c61592051c6fd1e6201042968687014a0a4426b406d9e6209241db80bd2339016e7cb82bc8043008c01082b2809f00b43d88b5080833f6c02d804f02b2010403687050a5a390c77d83870856416a02dc04f045a1c14027852d1df6016c010840280b70edc28f868700820ce47ce82f10d7a43d42ee90ec809f3f6c29685430d0e013c80483b703ea0104382852d0ad602e420d817f0b1e390a027c3b703ea0104382852d026e4024027842108c600b2026c3731f7d0106036831b063a0c7c020805b0d0e3de4026802d0846416a02dc04101460c7c18e831b0dbe01b429686871ef201340168537023e12d417b404181620c7418f8041010a1252020c0a3063614b402080c9031a126a020c31d00da0c6c189831f076e14b47ed868701fa052402090f500b60bc2058c31d063601b402640a380da0c6c18e80b1009b0edc2968687014612b4026804081630edc28f831f063a02c42ee815281631c4c1db80b110020bc42048e36816323b438980b108020c7401280cd0e8e0c7c18d806d0e0a0edc2968199057209d406289ff02a502c618e802503ba053c389831b00da0edc11788ed033202c406081390382208c1268358816307ec37780b1079908be18d806d0e0a14b411e414f863e0c7418d806d0e0a0edc29684071c6e00b411e83e5063a00940ee80cd04ba0d2c18f87050a5a20fc211856f060208bc0a7406d80da1b7c18e831f0ea219ec1aa8671011200b41f2c43920b50d56045835485ef0c7c18d845114e2062a036c06d20cd0ace8ce802c80db390c3028603022219ec1db806d056600b47de8e36856714b4478406d8e0a044417b83b70a5a01b409082b2807300e405a43cd90460ae200ac01502c50a3e2a4854121d20a3a1e5c06904260dba00fc571003d0efe31a8e30875b3e240cd42e185c22a34542864b00190b4642780c70e5e0b4436343938a5a1bb206dc185059e1a54134867901b61c843364063876e018a1c0c64301690dbe859830686c7033c1c0430786c606e4526410b860e042c75b436380ba294216bc3b71f7902d605a8a6504e200c214fc21b1bd5052e792882a816b0a7c32b8877019e01a401882d714a61cdc41b8a43061a052c028867d10da21d40ac868914c6287c2f780b5211e292a0a5c2d714a60a7c0188737106e290c067806906c6086c1178a1f05ca128c0a58a4a86c745dc01842d79dde0a7e32b800314d109ae16b826a83cb1e440aa40ff853e079201bc03701fd0cae2fe842c83630edc1d6417b836205ea021c6ff008507f60a481fc860b02b45a1429f8d420a7a166c089079909de304830482631bfc09841d383e6074a0a5c3ab0f6600c2035c06b08ed04ce1668b2d06562ca413b88ef0d0e0bac593864d160a02947a1811502961b841428132865709dc1958b2f0c8a000c1f28b2c865709dc19587ad06c62cb4323843f16090d8e117836e86571bcc79d8392859b140413b426b8aaa3d34135427784ee42cc597427784ee2ca41668641164d0b3613b8b29000617dc6f580490c8a2cb2024c049077d09de4cd805d164d06ce1d8873d1022103c0e18134819b14b4195403f843e17b418782771f02206c6b787d30f9a00fc3e288251ef61ae4151865d0cc23f5406682cd09ca06cc3ad429384ee3e2411482930f990a6e72a863c806700cc6528bea833711040cd836321a62eac859829a86c7000c219419ba1662ec41e58363172a11045a3819b0c922eb20cdc0cf03362bca220d0b3000e2ec21e5c3cb086742cc5d843cb86c62e542bb83bd173d0d8e5d590b31762193c5ca429b80ce2ec213cc6450c920142128c3750c49085e0198c5283f3094461641df8b3e2a0a0abc14d000611b404e414d88860d8a089c4fb04f101a603490b31482053451c811302ad0536001814d084e190451d414d946a019c2cf8a37029a1c1c0ef414d90ce1bfc0a680b30a321cec33c895102a23b7416d82490c8211942208a3a8127024c0a641e7907a14bc83a819320b9077e0018a4082af1944518411390ce085a035c675022601aa07fc3cb111d03f61f5815681c70a0406c40e183f2079c1b68633018d03563d580ff01f902b6056805d166902b62238362812714647aa4069947e038403480d5148101a651580930cfe219c37985b3147602b406981971be228bc32f8069211628b40a38a1c8127024c070cf29000e2902049c0d51482038404940d58cfe019c0018a3901aa077c14d4093946e19fc433873908b21b0434d88310126119a070c7450a2e19fc7ca80e110ce3ef434d80e308ba0fb20e8c3b7014a074417443379bbe0cda1d0c3d702b50e3640190f908e10dde2c284bc864f020c26e85048623158c8268f0285c30b846db8a8a85c3) (ReplayFast.packedGroup 6 0x18c51440839492033c034808306de01f452c873d015a2a4475d863f0f9a00347bd869f0df61cbc1dc8fd504da046a041c07d14b21cf40568a91079e18fc218800c80ff3e041b7407d80fa29ec0ef807f076e024c1108a9080ff024c548807f01be2a2a03fc07f044a012451480cf00d201fc54785ed01262a44448836f005e00fc1e582290d12020a049c07f151e033c0348093151602d451482d305ca0a5c1128306816b01f453d86870b3e0b5c541409382b201fc54780cf00d228a417280b506de024c14b40b580fa29ec2cf82ff1505024e341821b22c618b40068647016901fe03f80ad01820ee4548807d14f6024c545863f001a167c1f489a4812702b403f80c101f201f453d8679112a111c2cf809315050306548836f019e01a40938a2905ca0f9c3f787cf01823e04082821b0f320b4a056c2710cf2225454585b300ae0e040064083877242d407c408187560c6203fc679075601f453d859f1f7a2a0a03ec07d21562a2a03ec0cf00d201f41b78609112a202c826842f00fe3b7c51482d900f22a3a03fc739007101f6130863b0ff21ffc391866480f7266c006406b810a241c7bc40498106001c0a3808300d601ec32286510676012403e817322fa22b203ec04900f6020c322833b0c9601ac0a381731179012603d808302a6012442486450676194432587ef028e0b941f383b900fa00c41f48b5913a218bc4d0407d8106054c03f807b019e01f404090330f8619440a3810b21a6238a03fc06b028e053c4948889113a020c024884900fe248c317891d00f6054c0a181d91e6221aa03fc147029e24a433b811700d501ee03d81f500f6037c49a407b8106051c03d833b0c9202b404e806b028e22240a380d300fe015c45640d3828e033c18a851311c501fe041807f076502b6041807b067619040a380cf13ea02b405f8477118e01fe10d813880f7020c024806b0fb6051c03d807f019e05cc34f860f015a231c11d8245027633644fa83b90cee17d411a87791932185203fc14700f61b52035c08302a601fc02487ef028e034c1f383b902ca256439c86930fba01ac19d864112950596041815300fe051c1f1864b0c8a252c19d82eb00bd034e0a3815301060b7c069895905ca192c45180bf129501fe02487db028e020c0a9808102ca1bac85787ed04760b7c03f80cf01a6183c0e0890280ff0204041815302ca01fc40d821b1d9a1f8c08580490dd61fb416f87db215e08ec0a383e30e0e034c30782cb058d059606788d3010201fc40d821b01060ecc0fa4049819e061c10d804902ca004c0a3416582ca061c10d87e101060ecc033818e830f061c0e2814700921f3c44481bc838b01242148146830f020c00387e10f9e054c03f81c48093033c0e980490f82020c0c3822b118e192c45e422b82a601f404090331206087c4fa41878f82061a0e9c7c1028e17dc6f5821b019e061e0c387cf0106226475b8007113907160e988390ece07120e9c8d71d6e243a024c0490fc2051c11581d307561512115c05d010501260a385f7009237aa0dec08300ce06f20fec67909660ffc33541f58106019c49441dd820a07f20e9c0cf031d04e603e80810271071606788d28383191419d41bd92523adc479418f8ed623ca0c3c07d01020a9a0a9c153082e020a0b2c0070105054e041800702ca2454041800300fa02040a988a7027625ac2fb810b0f860a7c1534153829e05644b5414f80ce020a0a3c003010504ee03e808116c104e67db8eb6810742cc09c87bf1ef604ec4ae83ab01061cec173860713f504e68598147119a04e44bc807d010240cc50c80df13f61ae40a741479ff6020e85989e3030e42cc0a3893b010601bc4ae4083827242cc4bc80cf1212020c466807f01021d9c0a9881b0fc2041410d87ef07c1020e85989e3030e42cc09c897900fe020c03e8081019e24240de895d0ece206c3f2821b043e1f1441289fb2066286423b818f2112284a0dec29902a9051e859814f2166278c03d8147119a06f44ae859f139202943c88e1d03120484088804e837b42cc09c817512f1051e09c90b312f201fc04081bd12ba1fb440d82e50436087c50c89fb23a211dc19d8a13028e3f8a0dec2992166278c0b1859f066a27220a1c07d0102050a0c6d057050e0c8c1cf83db04a1059606788dc828740cc90f81b682733bbc0c688cd037a284c09c816513f6071403f808300fa02043878623121225746a387e50f8a20940a182a7046219820c6c1c5038105960e281bd142604e40c68165119906360c6814e838b06f450981390e921c5c06789090a3e1ecc466818d13f506f60a781c5119a01f40408679037a0e944ae87670fca1f1435c89fb028608ac15041c58da204e20e0c3af037b3b8c09c418d80fa02042ed413b8ece053a09cc13902763bbc0c3c59f1391054e82c8766829f033c484413b9dde04ea0a1c07d01021ae422389fa8277033c484813b12ba1d9c3f287c500fa020411c89fb0d7202f4466413b8e7a0e941e785910792062453f856d20a2060c1cf872f0eae074c33482fc82733bbc4f141378af604a419240cd8cf2134c26d80a106a9032633f8f82818301a47c4836e81630eb409940a3814a0b248a4406d876e0924036867b1e620f4c06080a3014a06f2051c0c9076e3cc4124806d0cf60f4c8ce8041014602c437e852d0242))) (q (q (ReplayFast.packedGroup 6 0x5a045c4170e0e02046c883630532000c04586fd017e419c1c98f61056e057c18881db1d3602bc54340bf8dfa14b4833854107260cac2b4811108360224371817f01fa085408d408b8dd6105c38380cf0102364438488530fea21243f0836301161e2458a8c271c8247fc1bf8c3321ba2e82045c4f501b102060678249016e022c58a8069026e020457a408b8dd601dc12480030e76018c05b82410e12211c3ec826100260c340458a27157e149c79380bf07720fa456c408b80ee092420b80030e76018c05b82411c821bac38488530fea21243f0884704c2004c1bf808b01022e8408b8527017e2eca040c0810005022e39d869506dd005e2cf8013a166005c07c80df0006249404580130daa311a009c0f90c9e004a045c0f90c92004a00bc017000603e200bc0f9000e022c00b8c4b00ce03e208bc3f900bd022e07c86510025005e33b85f70116386400b82270295042e2838e0a80c3018420f40f9802603e486e810b18a903e60678b2500262ea4187811718aa1ce406f85010cfe313456783d3043e2f4c7c087d30f9a1f3c4128f7b0fde190c00686fb01f200cc62941178026042e0dc810a80fb01f40d1410b8c9a3132081c643001903e608d86fb0cf2358413587dc81eb319c2ba8c3c81e3191c328800c81db07dc6f540d9828a040a045c23506890226044808b1fe5034e33c83750cd20d3a065c321116d027e0018085850e0eac33d80850576216417c822d013e03d4045818c813f0a1c1d5867b010a0aec116885905f2021c06540858756021404c809f031a032e0c2818104a1030633c86a507f5010e1868042817f3c7c3ec830d03fe04a41a386270ab902d62f585ef18e102b661e863f186902a627c80a680ff07cc3aa873d01e202742db807e814f033c1ee84bc813b0ec483d840d05da207a049c43d09a9020e37f83df039a1cc203ec105014d01761d5833080a304cc6328ad7052e066a024d1d502b500ee560842109b100c602480a88027004c01d803121663152018c03103720272018c1b9003200c201dc03b01be0534028403b8062055c01d403f90620b1201dc05d1895004e01d81590076004c0188151006202f4041864b17a200fc0368c1e807f01f41d48c3f136e18bc42488530f9e1fd42a88b6b07ae10a48b7831b089a005401f407d987e2e940368c1f0ae603b43b7403f850201f2009c03b017a42cc5ff803b010600fc5e980930436004c5d480ed0345029e0e887df07c1024e0538f8101260a1c5d440a7817e313432b8bd305321f343ec8f7b0c7e00341fc8b5902e62dcc6128ba90de21e1201fd0b317fe00fc01d40939f023adc5d481bb16e501f63c7818501b100fe34380a51c6500ee8598093014e00ec5ff803f21a606740b14043871e3b2201fd0b3159e2f4c17289c5014e020c626821f007e2dcc75d916d0c7e1f4c3e783b907860f0400687c5104a1d843f78ec9055206dc13680cb00861a2434f86b718a617b432d85d1064d010e37d872f023a1c4c6868162807f2b3c10f82e507ae00fc0218c3904da1cec7648c450f8a1fcc31f91c9001a0afc03e403f8c7e003415f82470d3e1aac09881628077024c0538083015a00fc01d814d0c96000c34f8645188d00ee003864b000605345e88b6b05ca19146238b59047e183c60f845f04de08ec13680b50772047401d8c3f206645a431740b59e66336201dc08d0df60df401d811d0e5e11bc7788715034900fe04186af12fe00c45e182e5000e000c13c83b316ae19dc2fb8bfb0436089c11a8fd10df61a7c75a823f07721cd464c803f1df102b6559864b029a2b1a053d0b30106029c05a80ad159e31345d48bd3043e0b9425182970c7e2dcc62983f9001902d68598083014e02b432580070006191402f8c46815b18b410d814d159e2ea45e982e5052e434c62940a7a166020c5ff8ab317862e4c17280a70436128c0038b56814f005c0184093810642cc11c8093189a000c32280a7188d024e049841716e60c3456789cb0e7a3aec31f87d30f9a00344128f7b0df6029c629803317520f3c1fb918d0b461cbc27f81c907a206ca053c6fb0e7a1a7c307872f04de0f3c16a40938af21a241b586ff0d1e192c5678ba9043e3e0431f87d3001a20944b382168107033c8598b251606033c3258645163a45f458f4017802e029c6f5407f8e6609f42f240658e7a0db41f780c6809713c41da403f8ac2217201cc26118b900be03e8a59047200fc067806900fa296405e8a290e7a00bc0418a8f112a2a2c1d887ff06de0c3c17080390096102c83c8a751492041437881a0807f01f40958a58805f0124032807d14b2020c54780cf00d2224423f8a2900fe2a2c01f802e80ff01f41e38a58805f033c034807d14b2020c032847f14522a3c54582d3044a0cbc1b7802f0fa61f3418787c51ef60a8c0f0838880cb01f452c8065032a2a4203dc35f04510196357806500fa29643a4808302c200e201fc225007e0dba032c21b00fa296403d807f0fa61f343e28f7b00ca07740678069061e020c547807d14b228a415181e117d501fe10d80cf00d201fc0678069043601f452c8eb705f6292203dc21b019e01a44ce807d14b2081403e8a5900f60196032830680f728a44148083151e037c548861300f5020e0418a8b00fa08e452c408380fa296444a83b1081601f452c873d0106) (ReplayFast.packedGroup 6 0x7c0b7811102cd00fe0288015176e00f45ef80390b0a27f456e8055061600fc7f2805280ab27f416c403f807200545db8add00a200f45ef858513fa0c2c01f805398e6008c172852f000215046c187ed239201dc21c8b81151603c44008ed6807f2b7401e8bdf002a2edc0678b3718e21c5438b85c10b7e30d44fe85b3007e00342348077016a115402983bb170241541494053807230d403b85711d5a01460678b37002a2edc4fe83b9006e1c8c76f82d9061641541094037802a2edc0678b37067e05dc82a81b4802b18ec00a8261006e1c8c76f4015804227f41d58261006e06243328341002a0e7c370832307fa41440c185bf018e02640d883330d92452201ec0cf00a202f401e40518b9200e201ec03d02aa2eda01ec9fd007a14bc6c1809500e6100a01ec00100ee04ac63983830a5e0ec459b89fd05b21cf40c183f302d60c2c01e81ef1022026c1dc81a9020a084a01ec9fd00ca191c00640378042058a015d0b90e7a1ffc4fe83cf074a0c64015836100fd00ae1e7873d02f218cc07085b9013900963f287610ba21ada011c0130046033c59b40238fde1f3c5db90551f1100860108335002500862c286950e7644fa00ec4491055006632680768017000403b400584c2004a000d0b30001000e2cf81328003054421e85490006015c0018021004600ac21e8001050a04941744001800a10f48b380030cf20f4c20e80210046048408882691fb602ac000880b00260c2400581b9005e0d8c18b8037001a37346de80ad01ea0d9c172833c80170004091843d22ce04144058013000a3f6c03381b903aa0244384801d1091000e0dc843d00421504005819f1fca00144058001004200ac21e8fdb22ce1e9c00185410db2002c012819f0332064c04d812f0dc21b7401780230156004c00c8713099e00f40288053081e2184089849c80a7096407440518822043c12d8255043100f61b1803d006f00dc0174019800a202c0008021005610f47ed91670006150436c800b004a06640c9802f0156004c1e984d306c6043c24c8931001a02b400c8129007b20146d040258992029c77b80a907a60314061881280171b6401580230002202c002843d1b321c4c00580931dee02a4396400b8e2e1c4c36c800110163f6c28a850700161dfc10e82dd0e59008621e80211ef20452010c121087a459c00080050e2e1a1c08a8025078a008201bc59f03f100762cf87cf01610006405803d00a210f41ab841d1ef21ffc2a388ed0dba14cc00e8001006e02940b1805d0e420dea01bcf79075606a46cc805d051a099a00ec43d0a8e1b844768357083a0eac8b3801d0142481c2838d99034e06042c981fb051600da028c43d007a0d5c7bc880b022a048421e83571ef20eac01580511b320a3406d80ca80a30eac05281930196058a01ec3ab087a0bd483c8511060604440668193019500665c5863f1701002e38c8391099e04044834005800e10f401e8f791fb600648b3810b001641e428880530a82045421d8199000a090c2f08051040e073c6a6400b819e006421e916703ce002c7ed803d1ef2042c20e90d30a8241e408a843b0dba001408282430826015428983f9070a020c068871501f606fc0d2808d098619c4136833711163c3489f4055887a00f400c810b07f201461f5843d1fb611ac24e4019803210f440583eb0f4e002c17a880b0026033c02a9079037204142cf913f18ca2b5c633813300a2066a02ac43d1c220bd40b1403d901600f2028c5ed1f121f4c3e2821f00f500f633c800b0e26058401e8683227e00f433c800b0026033c343871302c219fc152859f15ae04cc4f287ff043e0b0c02882e517ad00f633c8002800b3f6c21e80050db214c4299805500e200f4008832c80ab14c402a86e10dba1b647ed843d000a016428385111c62091c10880d1077e0dac3ca81fb02ba04d471c806a80b310f42534055887a01d428a84a6807b1b8436e86d91fb610f41b8800506d60974038807504be095c0688171007a07f4044879504a500f621e82f503f6058c71c8f5f00d60a3a002c00500a900c62238149027a03b416d82ad059e148c06940178372019c20b801700ee00c45ea80030b3e004c213864917b100c620b801716a6033c57d830d000601dc12480b7179a295c01e81290c922f644e383e8802f105c0018077002e00c439d80630e76000c34a80588063005c03b865116fe1ce401880bb169100c603b8417002e00c41c180598006192402f8b7c806314043288b7e802f105c38380030cae01dc37580810116005c1dd806903221c2413983251aca2124423885304da01640d687e10fb21fd41c590af07ce03cc160820304fe035c08d87b90f761bd47b887a302f6027c0a2812d0062114c157409f886e1404163406980da3cc421b8d91217d005e045808100d201b45688aa52296005a034c08b01021bac20b8707019e064438488490f9e027c082811102323cb409f8363162a1e24034409f8dd61c2442987f510921f3c04f8aa50aa22bd204fc09f03ca0d42045c0810dd6105c001829901163cc408c81910e1221243f080af0e72249405d8365038e150426380bf0336167c16c8012817f0eec6b28d79071502be040800300ee0a6413d859f084a004a045c0810dd6033c6c887091092214c3f087f5011601a453e87fb1c8204141bf836f03ca)) (q (ReplayFast.packedGroup 6 0x8c10f859f00a6017c0218050804700740b18055002500361d58fbd003a058c1e98073001a001c8698030801b003400e8163002601cc2cf863f00a5004e1d58e3700ee005c00980cb086a01f4415401b803a0eac7de815d07fa05f40b1828d22e2061437f831b07ea01dc3c783d70ea2006c0118c9f01020da2011c6a506ea025c158401b87563ef48b8801d02c60574146817d030a1bfc18d83f50ea20f5c032835d04ae093c00d401d803a1a1c0528edf0e3a008c0438185072e0e540164023875602940d3811f1fee1a1c00e83db07b20f3c0118e37004a0444063820b01ed008e08f83ab014a069c00e83cf1fee0464536401d8096007415584570049007602582830502115c02786570d0e02940b8802b00461bf401d801d0b8600a40a0403b814a1a1c14184570756047c15a839900761852014c71101ee135c0148376804705c401583ab1fee0a0422b804f0cae008c00e8223038602cc047401d803a08ca011c17107560a0c22b82b500c100761d58ff70d0e0a0c140845700e603ac03a8023003a028a03ac07307560e7436d873510aa0004291402b8d0e0a0c1408457075601dc1ce811f0c3a0c8c07b82230055012e22283ab07361b6c1cf818108ae0bbc10082f900961cd427c827d0685012e02584f70685013e0428008805b0ba401d8844805700ac0168075009d003e006800f000d0206278808e80ff16140c540138b36004a03ec4bb002501ee2d7801280ef062400940758a76004a011c0870045012e043804a80cb1bfc1d04059860a000403b81b90c9a001a02ac59f00b101160678009000e0154022803300c901ce85980728067087c7c087d30f9a20947bd830f006501ce073800b801a002c0dc80068017190c0054047861e0c3402340718b7a004a037c6f106b500562cf842f209a004a003c007002900be003802e801b001c0064027800e009a035c007117101a6003885e80cf001c4504065800e242a031c0071879017e0038bd680bb001c5f4405b800e2b9202cc00715ad015e0038aae80ab001c4674053800e319a028c00716f501260038aa6808f001c5a64045800e257a01fc007154100f60038b8a806f001c112917b0029003e32180768013001c007800917ce00fc01b81b9007a005433f8001053a040c03b400f800e00245f3803f019e065c63c803d15c600dc0dc8b89001e45b400a403d800e00245f3803f177a033c0cb803702ea2e22004c0070e7a0ec40048c65007e2ef4067819704723b7c7f2801515c6087c7c087d30b3e2074000801306f209da004c007001200f411c8be6807b001c00480df18f23fec57180cf032e00fc5de83e305ca00f45c4800f09460f9c10d87ef0f9e0822004c0071ff62b8c01f8bbd019e065c00a821f1f021f343eb87d90012011402481ed03c607c4023802e8093001c00485170cfe3f9439d8261142a1ddc1f685b707460a24168819f0e99011e00382610026033c0cb8bbd061e28544328c3b0a4e200c32c8b8902d20032022c007001206545f34009800e00fc06781971ff62b8c00a821f04c231e40228be7041a04341a68008808b001c0678197007e2ef417284a3006e2e2201fc047008a00fa023c2ff000e402c022c2610312058c08f800700de09840b181eb18f201148a58c3b031207940038b890e7a09840af833f0232170438f802f02120d8c377824a808b09843ff403f807e001c805403f800e0d2400a403d807a00de0dc8007177a00fc01b83b9000e000403b80150c8600343ee87c6807f001c50a8001008e1f1a01ec007075601bc009859f18ca1cec1738607002900de0038c65019e065c37f8a15061e167c00981270a5e2b8c2a08d83085e111c21c80151002087c0b683290bd221ba016c597002500ae4578012802f14bc00940078002001c00b402585d20a0c08a401d88720072011c181030a02941db8687088a016c07140218b2a004a00fc633008a041c13081690ea606ac016401580462edc010801502c609240678b3700462edc0108015003e00941d58163006e0f545c0830d17be2b740158c7305ca00bc4fe8c3501aa04a46de803f077200f436c86db1b060e6c000820f04ca039201fcf331e4d00f639d872f110a0b8c2f3403786c61bfc18d83d70d1a0122015c02321ba2eda00ac015227e008c2028bb68047008c7fd8383003e00ac01b8117007300041634037805631cc0118249186a2b741c18015004a00bc00f8bdf13fa31c41c68b81020e000403b80f10c6605a428c81f1005b026c24083528057008c1248c3515ba0094017801f17be27f40158c71071a011c5c0402b80460e0c34985cf0e76145c06480ef05e60fb406081ca804b02dc011c015227d007e39e83b11dda1c6401e802b003e07cc086834d0b720d4a00fc03d227d005600a8535007a2f7c0678b370b0a452c2de841900722edc0bb801f0772076c639806d1e622b74017802323fd007e79f81b4802b014400a8bb7007a2f7c01c80cf166e161400f803707762e040eb86ff18e61cd4344802d15ba015401182e518e20cfc0db8177004a351a016c01f002a2edc01e8bdf006e0eec5c086ff115e033c59b89fd0a5e411403e8d83096a3bec016401f807e168400a8bb7007a2f7c01c8c35019e2cdc4fe80a51dbe140403e871b18e6086c7c087d50a5e00042a08d831c3a205477d8077108a) (ReplayFast.packedGroup 4 0x10b3037200040398038800300040398007001a000c00c806280071bec000800d000a000c07f800880073b7c39d8073000e195c001859f000201a2001cedf0e7601cc000868721ea000c00b85411b0608f421c80b8800b000c0008073000e0c5c0078009000a019c00c806900b6005403c4005800e000c0398317001217b400786fb00021cec00280b70a4e00bc022801f008e002c01980668017002c02b804900de00fa005c00b017a10544cd8007044a01cc05e84150012033c39e800100161bec003806700320164019805a801f01cc0678058801b01cc85983bd0002003c38080070032003429680cf060a00f4036806b0fee1f8c001801900b6033c182831700ce002401984710e7a0172006c3bd009a0924000800d20ce04840888f3100061c14020852d00e6004414a867921ea06ba008c001002600440074013806a0112008c1210b1e0fac443400da012419c08880030022048429680131b72106c415800d0002009c2cf882f0041004e038906700060444006859f004d00361d8900903d21f9c0f980dd00f6133403f81a48007000c389801d0cf200da001c01b003a0eac7de816300e6033c1e9800d1a1a1bec75a869f0006434c60a84231df21d441664003803a058c0098003003a001c13681630026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28094 : (runProg 6 (evenMask 217) (s28094,get4 s28094 0) p28094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),Z4696,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1646,Z5687,Z1646,Z1646⟩,⟨(R u121 Z2548 121),(R Z7413 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4024,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z4886,Z1051,Z1051⟩,⟨(R u52 Z1828 52),Z6719,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2813 126),Z7672,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4302,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z5354,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2030,(R Z6825 u108 108),Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨(R u78 Z628 78),Z4486,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1443,Z5497,Z1443,Z1443⟩,⟨Z2261,(R (R Z6997 u28 28) u108 108),Z2261,Z2261⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z4775,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),Z5792,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2620 52),(R Z7491 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4198,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6751,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2863,(R (R Z7750 u28 28) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4340,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u121 Z1279 121),Z5393,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R Z6847 u28 28),Z2076,Z2076⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4599,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1498 u125 125),Z5553,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R Z7178 u28 28),Z2401,Z2401⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4797,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1751 102),Z5819,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2668 52),(R Z7548 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4235,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5282,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1953 102),Z6773,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2925 u116 116),(R Z7827 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z544,Z4374,Z544,Z544⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6880 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z739 71),Z4638,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z5589,Z1558,Z1558⟩,⟨(R u127 Z2443 127),(R Z7244 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),Z4843,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,Z5845,Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7627 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4266,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,Z5305,Z1191,Z1191⟩,⟨(R u7 Z1990 7),Z6803,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z575,Z4422,Z575,Z575⟩,⟨Z1392,Z5473,Z1392,Z1392⟩,⟨Z2232,Z6959,Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u78 Z787 78),Z4666,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1600,Z5644,Z1600,Z1600⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7279 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1652,Z5691,Z1652,Z1652⟩,⟨Z2560,(R Z7444 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z4891,Z1060,Z1060⟩,⟨Z1833,Z6724,Z1833,Z1833⟩,⟨Z2825,(R (R Z7693 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z454,Z4307,Z454,Z454⟩,⟨Z1232,Z5358,Z1232,Z1232⟩,⟨(R u102 Z2058 102),Z6830,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z635 78),Z4491,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5504,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z7021,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4782,Z897,Z897⟩,⟨(R u65 Z1703 65),Z5798,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7503,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z4204,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5235,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,⟨(R u127 Z2868 127),(R (R Z7763 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z503,Z4347,Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6856,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4612,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 Z1535 126),Z5564,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,Z7202,Z2408,Z2408⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4811,Z958,Z958⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5824,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 Z2674 52),Z7571,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4244,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5287,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1960 102),(R Z6783 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z2929 u116 116)⟩,⟨⟨Z548,Z4398,Z548,Z548⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6918,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,Z5595,Z1580,Z1580⟩,⟨Z2454,(R Z7251 u28 28),Z2454,Z2454⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3990,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4847,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1816,Z5853,Z1816,Z1816⟩,⟨Z2761,Z7637,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4282,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5319,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6808 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z586,Z4446,Z586,Z586⟩,⟨Z1423,Z5478,Z1423,Z1423⟩,⟨(R Z2238 u108 108),(R Z6972 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨(R u78 Z795 78),Z4675,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5650,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7309,Z2507,Z2507⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,Z5696,Z1658,Z1658⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7450 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4041,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1072,Z4901,Z1072,Z1072⟩,⟨(R u52 Z1837 52),Z6730,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2852,(R Z7714 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4316,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2067 102),Z6838,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z681 78),Z4498,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1481,Z5523,Z1481,Z1481⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4787,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1735 u38 38),Z5803,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,Z7511,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨(R u102 Z1899 102),Z6764,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u52 Z2885 52),Z7798,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z522,Z4356,Z522,Z522⟩,⟨Z1326,Z5403,Z1326,Z1326⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6864,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z716 7),Z4625,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5570,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u127 Z2430 127),(R Z7211 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z4824,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,Z5830,Z1767,Z1767⟩,⟨(R u52 Z2683 52),(R Z7591 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4254,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1969 102),Z6790,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z2946 57)⟩,⟨⟨Z555,Z4403,Z555,Z555⟩,⟨Z1378,Z5435,Z1378,Z1378⟩,⟨Z2198,Z6925,Z2198,Z2198⟩,Z3320⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨(R u127 Z1586 127),Z5626,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u46 Z2469 46),(R Z7256 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3566⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3998,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1027,Z4872,Z1027,Z1027⟩,⟨Z1820,Z5858,Z1820,Z1820⟩,⟨(R Z2770 u125 125),(R Z7645 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),Z5328,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R Z6814 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z596 u108 108),Z4451,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),Z5485,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2247,(R Z6978 u108 108),Z2247,Z2247⟩,Z3357⟩,⟨⟨(R u78 Z799 78),Z4681,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1634,Z5675,Z1634,Z1634⟩,⟨(R u57 Z2524 57),(R Z7333 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,Z4723,Z859,Z859⟩,⟨(R u1 Z1678 1),Z5702,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7469,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u78 Z287 78),Z4191,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨Z1851,Z6741,Z1851,Z1851⟩,⟨(R u127 Z2856 127),(R Z7735 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4322,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1271 121),Z5387,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2071 102),(R Z6842 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u78 Z689 78),Z4508,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1490,Z5527,Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),Z7145,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z4793,Z915,Z915⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5811,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2663 u116 116),(R Z7518 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,Z5255,Z1126,Z1126⟩,⟨(R u102 Z1905 102),Z6768,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,(R Z7808 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨(R Z1339 u122 122),Z5408,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2125 121),(R Z6870 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z723 7),Z4630,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R u127 Z2437 127),Z7227,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z4836,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,Z5839,Z1788,Z1788⟩,⟨Z2735,Z7599,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4260,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5298,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6796 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z569 u28 28),Z4411,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨Z2210,(R Z6949 u28 28),Z2210,Z2210⟩,Z3325⟩,⟨⟨Z777,Z4658,Z777,Z777⟩,⟨(R u127 Z1594 127),Z5638,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2489,Z7273,Z2489,Z2489⟩,Z3572⟩⟩,⟨⟨⟨Z189,Z4014,Z189,Z189⟩,⟨Z1038,Z4880,Z1038,Z1038⟩,⟨(R u52 Z1824 52),Z5869,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7654,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4295,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5345,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z6819 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z620 u14 14),Z4463,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1435 84),Z5491,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2251,(R Z6988 u108 108),Z2251,Z2251⟩,Z3375⟩,⟨⟨Z804,Z4686,Z804,Z804⟩,⟨Z1640,Z5681,Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z7353 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4698,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,Z5688,Z1649,Z1649⟩,⟨(R u121 Z2550 121),(R Z7419 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4026,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z4887,Z1054,Z1054⟩,⟨Z1829,Z6720,Z1829,Z1829⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7677,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z436,Z4303,Z436,Z436⟩,⟨(R u84 Z1226 84),Z5355,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,Z6826,Z2047,Z2047⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z629 78),Z4488,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨Z2262,Z7009,Z2262,Z2262⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z4776,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),Z5793,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2621 52),Z7492,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u102 Z292 102),Z4199,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5223,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6752,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2864,(R Z7751 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4343,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1280 121),Z5394,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2081,Z6849,Z2081,Z2081⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4600,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1499 u125 125),Z5556,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,(R Z7192 u28 28),Z2402,Z2402⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4801,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1752 106),Z5820,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2669 52),Z7567,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1954 102),(R Z6775 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2926 u116 116),(R Z7829 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z545,Z4386,Z545,Z545⟩,⟨(R Z1363 u28 28),Z5415,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6905,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z740 71),Z4640,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z5590,Z1559,Z1559⟩,⟨(R u127 Z2444 127),Z7247,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4844,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨Z2748,(R Z7633 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z365 71),Z4267,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z6805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z578,Z4424,Z578,Z578⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2233,Z6962,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u78 Z788 78),Z4667,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7283 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,Z5693,Z1654,Z1654⟩,⟨(R u52 Z2564 52),(R Z7446 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4036,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨(R u52 Z1834 52),Z6725,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2826,Z7698,Z2826,Z2826⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4308,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1235,Z5359,Z1235,Z1235⟩,⟨(R u102 Z2059 102),Z6832,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨Z651,Z4492,Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),Z5506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R Z7043 u28 28),Z2310,Z2310⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4784,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z5799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7505,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z4206,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5239,Z1103,Z1103⟩,⟨Z1885,Z6757,Z1885,Z1885⟩,⟨(R u127 Z2869 127),(R (R Z7765 u28 28) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z514,Z4348,Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5399,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z6858,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5566,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2412,Z7203,Z2412,Z2412⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z4814,Z969,Z969⟩,⟨(R u102 Z1757 102),Z5825,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2677 52),Z7577,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5288,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1962 102),Z6784,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2930 u116 116)⟩,⟨⟨Z550,Z4399,Z550,Z550⟩,⟨Z1370,Z5428,Z1370,Z1370⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,Z5596,Z1581,Z1581⟩,⟨(R u46 Z2456 46),(R Z7252 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3546⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,⟨(R (R u84 Z1022 84) u116 116),Z4868,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R Z2766 u125 125),(R Z7639 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4284,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),Z5320,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),Z6809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z589,Z4447,Z589,Z589⟩,⟨(R u84 Z1425 84),Z5482,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2239 u108 108),Z6973,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3352⟩,⟨⟨(R u78 Z796 78),Z4676,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5672,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z7320,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5698,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7454,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z4042,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1073,Z5196,Z1073,Z1073⟩,⟨(R u52 Z1838 52),Z6731,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u127 Z2853 127),Z7717,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u106 Z476 106),Z4318,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2068 102),(R Z6839 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u78 Z683 78),Z4502,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1484,Z5524,Z1484,Z1484⟩,⟨Z2336,(R Z7078 u108 108),Z2336,Z2336⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4790,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1739 102),Z5804,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2660 u116 116),(R Z7512 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4220,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5250,Z1123,Z1123⟩,⟨(R u102 Z1900 102),Z6765,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2888,(R Z7799 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z525,Z4358,Z525,Z525⟩,⟨Z1328,Z5404,Z1328,Z1328⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6865 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z719 7),Z4626,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z5572,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2433 127),Z7218,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨(R u84 Z1001 84),Z4826,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1770,Z5833,Z1770,Z1770⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z7593 u28 28) u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4255,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6793,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z557,Z4404,Z557,Z557⟩,⟨Z1379,Z5437,Z1379,Z1379⟩,⟨Z2200,Z6934,Z2200,Z2200⟩,Z3321⟩,⟨⟨Z764,Z4652,Z764,Z764⟩,⟨(R u127 Z1588 127),Z5630,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2472,Z7258,Z2472,Z2472⟩,Z3568⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4000,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1028,Z4873,Z1028,Z1028⟩,⟨(R u52 Z1821 52),Z5860,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2771 u125 125),(R Z7646 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z5333,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2013 71),Z6815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z597 u108 108),Z4452,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),Z5486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2248,Z6981,Z2248,Z2248⟩,Z3359⟩,⟨⟨(R u78 Z800 78),Z4682,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1635,Z5676,Z1635,Z1635⟩,⟨(R u57 Z2525 57),Z7334,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5703,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7470 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4192,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨(R u127 Z2859 127),(R (R Z7737 u28 28) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u106 Z481 106),Z4334,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1274 121),Z5390,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2072 102),(R Z6843 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u78 Z690 78),Z4590,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1495 u125 125),Z5529,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7153,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4794,Z917,Z917⟩,⟨(R u102 Z1744 102),Z5812,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2664 u116 116),(R Z7522 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4228,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,Z5256,Z1127,Z1127⟩,⟨Z1914,(R Z6769 u28 28),Z1914,Z1914⟩,⟨Z2914,(R Z7819 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z540,Z4363,Z540,Z540⟩,⟨(R Z1340 u122 122),Z5409,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2126 121),Z6871,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5579,Z1554,Z1554⟩,⟨Z2438,Z7231,Z2438,Z2438⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z4840,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,Z5840,Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z7605,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4262,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5300,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6797,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z570 u28 28),Z4412,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,Z5448,Z1389,Z1389⟩,⟨Z2212,Z6950,Z2212,Z2212⟩,Z3326⟩,⟨⟨Z778,Z4660,Z778,Z778⟩,⟨(R u127 Z1595 127),Z5639,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2490,(R Z7274 u108 108),Z2490,Z2490⟩,Z3574⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,⟨Z1041,Z4881,Z1041,Z1041⟩,⟨Z1825,Z6715,Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z7666,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5346,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2021 71),Z6820,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z621 u14 14),Z4464,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1437 84),Z5492,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2252,Z6991,Z2252,Z2252⟩,Z3378⟩,⟨⟨Z809,Z4687,Z809,Z809⟩,⟨Z1641,Z5682,Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4699,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1650,Z5689,Z1650,Z1650⟩,⟨(R u121 Z2551 121),(R Z7424 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4028,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z4889,Z1056,Z1056⟩,⟨Z1831,(R Z6721 u28 28),Z1831,Z1831⟩,⟨(R u126 Z2816 126),(R Z7688 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,Z4304,Z440,Z440⟩,⟨(R u84 Z1227 84),Z5356,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2052 u38 38),Z6828,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u78 Z631 78),Z4489,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1459,Z5501,Z1459,Z1459⟩,⟨Z2295,Z7016,Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z4777,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),Z7501,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4200,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5229,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6753,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u127 Z2865 127),(R (R Z7755 u28 28) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z493,Z4344,Z493,Z493⟩,⟨Z1282,Z5395,Z1282,Z1282⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4602,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1530 126),Z5560,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2403,Z7195,Z2403,Z2403⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z4807,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,Z5821,Z1754,Z1754⟩,⟨(R u52 Z2671 52),(R Z7568 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4240,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5285,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1956 102),Z6780,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2927 u116 116),Z7831,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z546,Z4392,Z546,Z546⟩,⟨(R Z1364 u28 28),Z5419,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6907 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z742 71),Z4641,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z5592,Z1564,Z1564⟩,⟨(R u127 Z2446 127),(R Z7248 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4845,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1813,Z5848,Z1813,Z1813⟩,⟨Z2749,Z7634,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z366 71),Z4268,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z6806,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨Z583,Z4434,Z583,Z583⟩,⟨Z1421,Z5475,Z1421,Z1421⟩,⟨(R Z2236 u108 108),Z6964,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3339⟩,⟨⟨Z791,Z4668,Z791,Z791⟩,⟨Z1614,Z5647,Z1614,Z1614⟩,⟨(R Z2504 u110 110),(R Z7287 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,Z5694,Z1655,Z1655⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7448 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4038,Z247,Z247⟩,⟨Z1067,Z4895,Z1067,Z1067⟩,⟨(R u52 Z1835 52),(R Z6727 u108 108),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2850 u63 63),Z7699,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u106 Z470 106),Z4314,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1239 57),Z5360,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R Z6835 u108 108),Z2061,Z2061⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u78 Z679 78),Z4494,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5515,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,(R Z7049 u108 108),Z2313,Z2313⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z4785,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2652,Z7506,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z4207,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,Z5241,Z1104,Z1104⟩,⟨(R Z1893 u38 38),(R Z6760 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2874,(R Z7778 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z515,Z4350,Z515,Z515⟩,⟨(R (R Z1312 u28 28) u58 58),Z5400,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6859 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),Z4616,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z5567,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2427 u63 63),(R Z7205 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4820,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u106 Z1758 106),Z5826,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2678 52),Z7587,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5289,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1963 102),Z6786,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2939 57)⟩,⟨⟨Z551,Z4400,Z551,Z551⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨Z2194,Z6921,Z2194,Z2194⟩,Z3318⟩,⟨⟨(R u71 Z749 71),Z4649,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,Z5619,Z1582,Z1582⟩,⟨(R u46 Z2458 46),(R (R Z7253 u28 28) u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3563⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3994,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,Z4869,Z1023,Z1023⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R Z2767 u125 125),Z7642,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4286,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),Z5321,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z593,Z4448,Z593,Z593⟩,⟨Z1426,Z5483,Z1426,Z1426⟩,⟨(R Z2240 u108 108),Z6975,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨(R u78 Z797 78),Z4678,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5673,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z7323,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5699,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7457 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4044,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1074,Z5201,Z1074,Z1074⟩,⟨Z1845,Z6733,Z1845,Z1845⟩,⟨Z2854,Z7722,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z477 78),Z4319,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1268 121),Z5384,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2069 102),(R Z6840 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z684 78),Z4504,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1485,Z5525,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7128 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4791,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1740 106),Z5805,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2661 u116 116),Z7513,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4222,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,Z5251,Z1124,Z1124⟩,⟨(R u102 Z1902 102),Z6766,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u52 Z2897 52),Z7800,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z529,Z4359,Z529,Z529⟩,⟨(R Z1336 u122 122),Z5405,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2121 121),Z6866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z720 7),Z4627,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5574,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2434,Z7220,Z2434,Z2434⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u84 Z1002 84),Z4829,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,Z5835,Z1773,Z1773⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7594 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4258,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5295,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6794,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z561,Z4406,Z561,Z561⟩,⟨Z1381,Z5445,Z1381,Z1381⟩,⟨Z2204,Z6939,Z2204,Z2204⟩,Z3322⟩,⟨⟨Z775,Z4654,Z775,Z775⟩,⟨(R u127 Z1589 127),Z5632,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2479 u64 64),(R Z7261 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3569⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4002,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1030,Z4874,Z1030,Z1030⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R u126 Z2800 126),(R (R Z7648 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4292,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5334,Z1217,Z1217⟩,⟨(R u71 Z2016 71),Z6817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z598 u108 108),Z4458,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1431 84),Z5488,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2249,Z6983,Z2249,Z2249⟩,Z3372⟩,⟨⟨Z802,Z4683,Z802,Z802⟩,⟨Z1637,Z5677,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7344,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z4768,Z869,Z869⟩,⟨(R u65 Z1692 65),Z5705,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2616 52),(R Z7483 u108 108),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u102 Z289 102),Z4195,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6744 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u127 Z2860 127),(R Z7740 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u106 Z482 106),Z4335,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),Z5391,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2073,(R (R Z6844 u28 28) u108 108),Z2073,Z2073⟩,(R u127 Z3244 127)⟩,⟨⟨(R u78 Z692 78),Z4594,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7154 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z4795,Z928,Z928⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5814,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,Z5278,Z1128,Z1128⟩,⟨Z1923,Z6770,Z1923,Z1923⟩,⟨Z2920,(R Z7823 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z541,Z4364,Z541,Z541⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z6874 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z733 71),Z4632,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1555,Z5582,Z1555,Z1555⟩,⟨(R u127 Z2439 127),(R Z7238 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),Z4841,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1794,Z5841,Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),Z7613,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z571 u28 28),Z4415,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,Z5451,Z1390,Z1390⟩,⟨Z2213,Z6953,Z2213,Z2213⟩,Z3327⟩,⟨⟨(R Z780 u14 14),Z4662,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u127 Z1597 127),Z5640,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2500,Z7275,Z2500,Z2500⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4020,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4883,Z1044,Z1044⟩,⟨(R u52 Z1826 52),Z6717,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2809 126),Z7668,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5348,Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z6822,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z625,Z4478,Z625,Z625⟩,⟨(R u84 Z1438 84),Z5494,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2259,(R Z6992 u28 28),Z2259,Z2259⟩,Z3382⟩,⟨⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1642,Z5684,Z1642,Z1642⟩,⟨(R u121 Z2544 121),Z7363,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4700,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1651,Z5690,Z1651,Z1651⟩,⟨Z2556,Z7437,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4030,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z4890,Z1058,Z1058⟩,⟨(R u52 Z1832 52),Z6722,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7690 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z443,Z4306,Z443,Z443⟩,⟨Z1228,Z5357,Z1228,Z1228⟩,⟨(R u102 Z2057 102),(R Z6829 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3071⟩,⟨⟨(R u78 Z632 78),Z4490,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1461,Z5503,Z1461,Z1461⟩,⟨(R u46 Z2299 46),(R Z7018 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4778,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),Z5796,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R Z7502 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z4203,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5233,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6754 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u127 Z2866 127),(R (R Z7759 u28 28) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z496,Z4346,Z496,Z496⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6852 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4610,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 Z1533 126),Z5563,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2406,(R Z7198 u108 108),Z2406,Z2406⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z4810,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5823,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 Z2672 52),Z7569,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4243,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5286,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1957 102),Z6781,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2928,(R Z7837 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z547,Z4396,Z547,Z547⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6910,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u63 63),Z5593,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2449,(R Z7250 u28 28),Z2449,Z2449⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z4846,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,Z5850,Z1814,Z1814⟩,⟨Z2758,Z7636,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4278,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1202,Z5315,Z1202,Z1202⟩,⟨(R u7 Z1995 7),Z6807,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z584,Z4438,Z584,Z584⟩,⟨(R u84 Z1422 84),Z5477,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2237 u108 108),Z6971,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3341⟩,⟨⟨Z794,Z4674,Z794,Z794⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5648,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7308,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4710,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,Z5695,Z1656,Z1656⟩,⟨Z2596,(R (R Z7449 u28 28) u108 108),Z2596,Z2596⟩⟩,⟨⟨(R Z268 u14 14),Z4040,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1070,Z4899,Z1070,Z1070⟩,⟨Z1836,Z6728,Z1836,Z1836⟩,⟨(R Z2851 u63 63),Z7713,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u78 Z472 78),Z4315,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),Z5361,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2062,Z6836,Z2062,Z2062⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u78 Z680 78),Z4496,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1476,Z5518,Z1476,Z1476⟩,⟨Z2332,(R Z7072 u28 28),Z2332,Z2332⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4786,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨Z2657,(R Z7508 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z4208,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨(R Z1894 u38 38),Z6761,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,Z7797,Z2878,Z2878⟩⟩,⟨⟨Z519,Z4352,Z519,Z519⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5401,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6863,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z714 7),Z4622,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),Z5569,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,Z7208,Z2428,Z2428⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z4823,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R u52 Z2680 52),(R Z7588 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1966 102),(R Z6789 u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z2941 57)⟩,⟨⟨Z553,Z4402,Z553,Z553⟩,⟨Z1373,Z5431,Z1373,Z1373⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1583 127),Z5622,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2461,(R Z7254 u28 28),Z2461,Z2461⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3996,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1025,Z4870,Z1025,Z1025⟩,⟨Z1819,Z5857,Z1819,Z1819⟩,⟨(R Z2769 u125 125),(R Z7643 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z5324,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z594 u108 108),Z4450,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1427,Z5484,Z1427,Z1427⟩,⟨Z2241,Z6976,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u78 Z798 78),Z4680,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1633,Z5674,Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z7332,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4722,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),Z5700,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2611 u122 122),Z7461,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u78 Z284 78),Z4190,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1075,Z5202,Z1075,Z1075⟩,⟨Z1848,(R Z6738 u28 28),Z1848,Z1848⟩,⟨Z2855,(R Z7734 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z478 78),Z4320,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),Z5386,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2070 102),(R Z6841 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u78 Z686 78),Z4506,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7133 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z4792,Z909,Z909⟩,⟨Z1741,Z5808,Z1741,Z1741⟩,⟨(R Z2662 u116 116),Z7516,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5252,Z1125,Z1125⟩,⟨(R u102 Z1903 102),Z6767,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7802,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4360,Z535,Z535⟩,⟨(R Z1337 u122 122),Z5406,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2123 121),Z6868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z722 7),Z4628,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5575,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u127 Z2435 127),(R Z7223 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z4832,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,Z5838,Z1787,Z1787⟩,⟨Z2719,Z7598,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4259,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6795,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z4410,Z564,Z564⟩,⟨Z1384,Z5446,Z1384,Z1384⟩,⟨Z2207,Z6947,Z2207,Z2207⟩,Z3323⟩,⟨⟨Z776,Z4655,Z776,Z776⟩,⟨(R u127 Z1592 127),Z5636,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2488,Z7265,Z2488,Z2488⟩,Z3570⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4004,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,Z4877,Z1032,Z1032⟩,⟨Z1823,Z5866,Z1823,Z1823⟩,⟨(R u126 Z2803 126),Z7653,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),Z6818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨(R u84 Z1434 84),Z5490,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2250,Z6985,Z2250,Z2250⟩,Z3373⟩,⟨⟨Z803,Z4684,Z803,Z803⟩,⟨Z1638,Z5678,Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7352,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4772,Z882,Z882⟩,⟨(R u65 Z1694 65),Z5790,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2619 52),Z7489,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u78 Z290 78),Z4196,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R Z1866 u108 108),Z6745,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2862 127),(R Z7749 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z483 78),Z4338,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1277 121),Z5392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,(R Z6845 u28 28),Z2074,Z2074⟩,(R u127 Z3245 127)⟩,⟨⟨(R u78 Z695 78),Z4598,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1497 u125 125),Z5552,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7176,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z4796,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1750 102),Z5817,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2667 52),(R (R Z7527 u28 28) u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5279,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1951 102),Z6772,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2924,Z7824,Z2924,Z2924⟩⟩,⟨⟨Z543,Z4370,Z543,Z543⟩,⟨Z1355,Z5412,Z1355,Z1355⟩,⟨(R u106 Z2171 106),(R Z6878 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z736 71),Z4634,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1556,Z5584,Z1556,Z1556⟩,⟨(R u127 Z2441 127),Z7239,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z4842,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1797,Z5844,Z1797,Z1797⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7614 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4264,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨(R u7 Z1984 7),(R Z6802 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z573,Z4416,Z573,Z573⟩,⟨Z1391,Z5452,Z1391,Z1391⟩,⟨Z2214,(R Z6955 u108 108),Z2214,Z2214⟩,Z3333⟩,⟨⟨(R u78 Z785 78),Z4664,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u127 Z1598 127),Z5641,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7277,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4885,Z1046,Z1046⟩,⟨Z1827,Z6718,Z1827,Z1827⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7669 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z5349,Z1223,Z1223⟩,⟨(R u71 Z2023 71),Z6823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u78 Z626 78),Z4484,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1440 84),Z5496,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2260,(R Z6994 u28 28),Z2260,Z2260⟩,Z3384⟩,⟨⟨(R u1 Z817 1),Z4695,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1643,Z5685,Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z7401 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28094 ok28094)
