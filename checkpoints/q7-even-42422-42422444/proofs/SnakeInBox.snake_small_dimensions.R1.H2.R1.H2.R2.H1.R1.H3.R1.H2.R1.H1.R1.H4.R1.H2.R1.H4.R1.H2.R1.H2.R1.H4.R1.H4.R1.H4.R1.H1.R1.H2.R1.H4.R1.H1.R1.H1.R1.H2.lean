import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26702 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 981896874993221672) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 117661435084876) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 666607513789169672) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 8264952076524132401176) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8412553061706957799468) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8634103164865969160278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958565) (lf 8781397859094644441110) (lf 958565) (lf 958565))) (node (node (lf 117659959222418) (lf 1008892084880736284) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094124085) (lf 8633995059783214399540) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 8486511165991677591580) (lf 6375596059) (lf 6375596059)) (node (lf 15503909063) (lf 9150548930943806783542) (lf 15503909063) (lf 15503909063)) (node (lf 65427989127207) (lf 1130522264866586662) (lf 65427989127207) (lf 65427989127207)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 1008923970718318632) (lf 129204227498147) (lf 129204227498147)) (node (lf 131956429430988) (lf 8634112166567665778764) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194343) (lf 6494001586253917896712) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 8412553050711841521688) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 8634031084182186917932) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 123159932829786) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 8781650062872800903194) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507029) (lf 9150359765465805717532) (lf 119307280507029) (lf 119307280507029)) (node (lf 17181425840) (lf 9150548929844295155764) (lf 17181425840) (lf 17181425840)) (node (lf 12986944728738600517712) (lf 1130488178797658132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260685)) (node (node (lf 12013838499) (lf 837764092583575592) (lf 12013838499) (lf 12013838499)) (node (lf 15638143185) (lf 128655075131446) (lf 15638143185) (lf 15638143185)) (node (lf 9076870068535266164902) (lf 1130534359763107882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357))) (node (node (node (lf 73735) (lf 7895909108658213191704) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 15033172008) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 8412697198885266473044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789224625) (lf 8191327221019652587528) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108525670547) (lf 8486466127796380549144) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 123156845821996) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398212635) (lf 9150639026026098540640) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 8560289139485441769508) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 9150404801462079504412) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 8855473082258443518004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1130525562327777302) (lf 15504023779) (lf 15504023779)) (lf 3391773)) (node (node (lf 99517413499013) (lf 1008905279020367912) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 117660227125306) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257893) (lf 1130534361105285182) (lf 15638257893) (lf 15638257893)) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 1116976278524985368) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564839) (lf 7822230229749414133804) (lf 1564839) (lf 1564839)) (node (lf 9003002018649834291348) (lf 126458065109076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 8781695091172493295628) (lf 679987) (lf 679987))) (node (node (lf 7822230220957885309060) (lf 8855473066865280729112) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606761) (lf 8486322028001467220020) (lf 8120606761) (lf 8120606761)) (node (lf 6241869901) (lf 9150666050922397696102) (lf 6241869901) (lf 6241869901)) (node (lf 2056429) (lf 8560199068592405823526) (lf 2056429) (lf 2056429))) (node (node (lf 85837127663781805736280084) (lf 8043735265026314502172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 8855355989767643299894) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 138001997414432) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244331)) (node (node (lf 127005875298467) (lf 1080963973643681832) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 9150666026733141884986) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234498218) (lf 1130525566220091472) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 1080976068271767592) (lf 7046832169) (lf 7046832169)) (node (lf 7449862223) (lf 8855419052257054507084) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 6493929528659879837704) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 9150395792063801491480) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 102266124582956) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 9150621006130030886998) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 1080949679992406044) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 8043735278220454035508) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034775) (lf 1130484879725854732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 8855464061865049227292) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564253893) (lf 9150566945342316298294) (lf 14564253893) (lf 14564253893)) (node (lf 65428391780391) (lf 1044926381270302758) (lf 65428391780391) (lf 65428391780391)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 12080021511) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578930204834) (lf 1080981565829988392) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933395) (lf 8855491109851092566092) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 8191102041038283653128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801122323) (lf 8486421091800106762264) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751380) (lf 8265105209906579554348) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272277) (lf 9150639022727563657306) (lf 15101272277) (lf 15101272277)) (node (lf 1117028512710705334) (lf 1071984262045827104) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 972861642219094152) (lf 7822230220953321111580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5570601027) (lf 8855419039062914973748) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564942032) (lf 1130534358286712852) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260687)) (node (node (lf 15235080355) (lf 1026915279751708712) (lf 15235080355) (lf 15235080355)) (node (lf 972891882010476680) (lf 7822338323837052616762) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66527500755045) (lf 1130517867491098672) (lf 66527500755045) (lf 66527500755045)) (lf 3375445))) (node (node (node (lf 1122313) (lf 774702701744554008) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 15301640232) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 8412724220483030745172) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 6272568601973985820684) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 125355869110316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357961290) (lf 136354475212896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056427) (lf 7305703377987562766374) (lf 2056427) (lf 2056427))) (node (node (lf 119859250954395) (lf 8486340029205837201436) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042086981) (lf 128654940913716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 1130494776270176282) (lf 15772475619) (lf 15772475619)) (lf 3178785)) (node (node (lf 810742502000967812) (lf 1080962874132037672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128656552321218) (lf 8486511182484352008250) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175145189) (lf 1130525565414785092) (lf 16175145189) (lf 16175145189)) (lf 3408225))) (node (node (node (lf 81000834017453136398098442) (lf 7527046284777389129752) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 8633886968994110799916) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 8560036929110215540756) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 128653061865496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058061467672) (lf 100067638165556) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510321693) (lf 131957099724906) (lf 6510321693) (lf 6510321693)) (node (lf 2105565) (lf 8781587019075087368230) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230805) (lf 8855392004271011168284) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 8043735279319965663286) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 138003608223776) (lf 130307766132901) (lf 130307766132901)) (lf 3457325)) (node (node (lf 2751782949) (lf 954865381221548072) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 8043735291414593568844) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1130531064717836382) (lf 1941613) (lf 1941613)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 8486511192379956658252) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 1044909887320227848) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 7822239225953552613400) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8633995055385167888428) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 128657222615126) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7674728322658879438870) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 6715389547731715719196) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179320012849182) (lf 8634031088580233429044) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123160269373654) (lf 1130493675819008012) (lf 123160269373654) (lf 123160269373654)) (node (lf 3383707) (lf 8781695125257353756746) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 15638077639) (lf 8855446061760190873654) (lf 15638077639) (lf 15638077639)) (node (lf 135805726957799) (lf 1130507971483648042) (lf 135805726957799) (lf 135805726957799)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 1080989262411497483) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1026940568519524392) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 136353133035596) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 7969786148149640167432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 8265096191712208519192) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309043) (lf 8634058105779951190060) (lf 4228309043) (lf 4228309043)) (node (lf 16711950553) (lf 136354072559706) (lf 16711950553) (lf 16711950553)) (node (lf 8121032793) (lf 8560036937906308562980) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029725442067) (lf 8855247889082935050268) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 8486511179185817124916) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130494776001740822) (lf 7181475939) (lf 7181475939)) (lf 3195157)) (node (node (lf 29140078338083) (lf 1116987273641295912) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044953874766004360) (lf 8265096210403906191418) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500754985) (lf 1130534360165761072) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 9740061028098951421958) (lf 918817891967893528) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1062946280693858444) (lf 15435874344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726246480931749908) (lf 9150593983432754987092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 6125012663782550487052) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 8412724187497681911832) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 128654404042796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 8855491123045232099428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007677) (lf 8781442903887011250214) (lf 1007677) (lf 1007677))) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 7822257256844736544822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772442787) (lf 1130512368456482842) (lf 15772442787) (lf 15772442787)) (lf 3424547)) (node (node (lf 8412526040113556504708) (lf 918834384642424872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 1130522267014070342) (lf 61030211084331) (lf 61030211084331)) (lf 3375461))) (node (node (node (lf 94568470126724) (lf 8412490000317058220056) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369155862660448272) (lf 6863008545114027376684) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 118211661586583) (lf 8855419057754612645974) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 1044917583901622294) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 774704900767809564) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 8855274923874838855732) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 137999045009434) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 8781695105466144456742) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 8634031089679745056822) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1044925281758674980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565)) (node (node (lf 26940786663433) (lf 1026922976333217832) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 8634031101774372962380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 5460866824533992112136) (lf 7315742765) (lf 7315742765)) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 10994736881380117200906) (lf 1053958868151468072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101206733) (lf 123158993305676) (lf 15101206733) (lf 15101206733)) (node (lf 1648379043718709326) (lf 8191093033839028895752) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 10403111059) (lf 8855256894083166552088) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 8412724223781565628506) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 747682203089240090) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 8412490002516081475612) (lf 5972893717) (lf 5972893717)) (node (lf 17248542897) (lf 8043744285419708792884) (lf 17248542897) (lf 17248542897)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8781695128555888640080) (lf 3293449) (lf 3293449))) (node (node (lf 6644097059) (lf 131951865233436) (lf 6644097059) (lf 6644097059)) (node (lf 14027366537) (lf 125356540198966) (lf 14027366537) (lf 14027366537)) (node (lf 9076870068535266394310) (lf 1130517867088445482) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 702645107438092312) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1035951066443415592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 8855401042256591503444) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 7453367386077380771848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86321931657363) (lf 9150539907251877609496) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691307031) (lf 8412724198492798189612) (lf 3691307031) (lf 3691307031)) (node (lf 9150593986187843240088) (lf 125359358771296) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1153058410315284712) (lf 8781442902787499622436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 123157382692916) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 1130512368188047382) (lf 6913024067) (lf 6913024067)) (lf 3277079)) (node (node (lf 55528894341157) (lf 918833285130780712) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 8855392020763685584954) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642281) (lf 1130517868430622782) (lf 66528037642281) (lf 66528037642281)) (lf 3424599))) (node (node (node (lf 221195) (lf 1008889885857480728) (lf 221195) (lf 221195)) (node (lf 1958065) (lf 16107044904) (lf 1958065) (lf 1958065)) (node (lf 9003002018649834406084) (lf 9150611997831264501844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007699) (lf 8560036924712169029644) (lf 1007699) (lf 1007699))) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691323417) (lf 7527091336166825705524) (lf 3691323417) (lf 3691323417)) (node (lf 9224371956382669815962) (lf 131956697071716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 892989) (lf 8560145025396877279270) (lf 892989) (lf 892989))) (node (node (lf 33537051025429) (lf 8855355975473992138780) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971973) (lf 137999849668640) (lf 59930430971973) (lf 59930430971973)) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 1008906378532012072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 8634112156672061128762) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 1130522267282505802) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506533))) (node (node (node (lf 918828892453707908) (lf 94568200896536) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 8855256905078282829868) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 100065759912082) (lf 918820090991149084) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015911211163) (lf 7896125296833490157620) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 138003608412254) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8560145030894435418160) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 8855419025868775440412) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 8265105215404137693238) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 57727112241161) (lf 1116994970222805032) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 8265105227498765598796) (lf 5436465223) (lf 5436465223)) (node (lf 7315693645) (lf 7453115184498247565320) (lf 7315693645) (lf 7315693645)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 1008918473160097832) (lf 7046766629) (lf 7046766629)) (node (lf 7449731147) (lf 8265123241897275113548) (lf 7449731147) (lf 7449731147)) (node (lf 15906726093) (lf 7969660047360073564168) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 8412526029114077249560) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 8486340038001930223660) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 8855464093750886432854) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 8560081966206000955414) (lf 958549) (lf 958549))) (node (node (lf 1253401) (lf 1026906483658653724) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 8855355988668131672116) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1130522262853320712) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 8781695121958818873412) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 8855446047466539712540) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 117659958689846) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 999890384593862694) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 136347495235591) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 1026938369496236072) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 8855473095452583051340) (lf 1728595) (lf 1728595)) (node (lf 16040943847) (lf 7010510420318724866056) (lf 16040943847) (lf 16040943847))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 8855392013067104190508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885015) (lf 125358956118106) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 999889283538255904) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122707067016) (lf 94568469331996) (lf 84122707067016) (lf 84122707067016)) (node (lf 2097328) (lf 117659824472116) (lf 2097328) (lf 2097328)) (node (lf 12986944728738600517664) (lf 137998641659924) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162383)) (node (node (lf 15235063971) (lf 918828887084204072) (lf 15235063971) (lf 15235063971)) (node (lf 15638077577) (lf 9150666024534118629430) (lf 15638077577) (lf 15638077577)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125))) (node (node (node (lf 188423) (lf 8486204919017992585240) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1035953265466703912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8634058127770183745620) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 8781695088973470040072) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283283) (lf 8634040080386325397528) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 8634103141776224976940) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 128657893703776) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007723) (lf 8781695104366632828964) (lf 1007723) (lf 1007723))) (node (node (lf 120409073868947) (lf 100066027552796) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 126455917625396) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 1130534358420930582) (lf 15772459235) (lf 15772459235)) (lf 3440925)) (node (node (lf 125906229502117) (lf 1026919677798285352) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314784459) (lf 8265123232001670463546) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145191) (lf 1130512371275055172) (lf 16175145191) (lf 16175145191)) (lf 3490139))) (node (node (node (lf 80999653353768227677749252) (lf 10200875032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958055) (lf 7896017206044386557996) (lf 1958055) (lf 1958055)) (node (lf 1761367) (lf 8855491114249139077204) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 675621310113693716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 8633895980591412068404) (lf 8120606745) (lf 8120606745)) (node (lf 6241869853) (lf 131956831289446) (lf 6241869853) (lf 6241869853)) (node (lf 2056413) (lf 8781559997477323096102) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663780156267462668) (lf 8265096193911231774748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 9150503894947532996662) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304034852) (lf 138002265882656) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375405)) (node (node (lf 15503646887) (lf 1116992771199516712) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114897932) (lf 131953878499386) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1130534362313244752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 1117004865827602472) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 7969669054559328321544) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 126458199326806) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007253) (lf 8560145016600784257046) (lf 2007253) (lf 2007253))) (node (node (lf 2214797335) (lf 1116978477548240924) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 8265096207105371308084) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034719) (lf 1130488178260787212) (lf 53332690034719) (lf 53332690034719)) (node (lf 3449251) (lf 8781587036667273412678) (lf 3449251) (lf 3449251))) (node (node (lf 10625473221738958618640) (lf 9150611967044938924060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637995717) (lf 119858981978166) (lf 15637995717) (lf 15637995717)) (node (lf 61029808136231) (lf 1130531060959739942) (lf 61029808136231) (lf 61029808136231)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 12080021515) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1117010363385823272) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 9150639015030982262860) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 8560036922513145774088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 8633995044390051610648) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 9150548925446248644652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885013) (lf 128657491050586) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 6494001601647080685604) (lf 2039929) (lf 2039929))) (node (node (lf 118757524684936) (lf 8043591149838238384156) (lf 118757524684936) (lf 118757524684936)) (node (lf 5033746499) (lf 9150566944242804670516) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430691536) (lf 137998775877654) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3293455)) (node (node (lf 15235113123) (lf 1035922479140667432) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476048404616) (lf 8265060181606887161914) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 57731273498665) (lf 1130522265537675312) (lf 57731273498665) (lf 57731273498665)) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 810731499300388888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 1053968763756265512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132995510293) (lf 8486511196778003169364) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 7231799293808627335180) (lf 974965) (lf 974965))) (node (node (lf 99516071190661) (lf 8634058094784834912280) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 8855473077860397006892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 8855473108646722584676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056411) (lf 7969786164642314584102) (lf 2056411) (lf 2056411))) (node (node (lf 981886983818403986) (lf 8855274910680699322396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412128261) (lf 9150666023434607001652) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (lf 3211553)) (node (node (lf 1026919682631049378) (lf 1116991671687872552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128657491853515) (lf 8634085135074296856634) (lf 128657491853515) (lf 128657491853515)) (node (lf 16712016101) (lf 1130534361507938372) (lf 16712016101) (lf 16712016101)) (lf 3440993))) (node (node (node (lf 95118293049477) (lf 7822194189957278826520) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 8855247897879028072492) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 131955623329876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 8191264177221939052564) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 9150666008041444212760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 7822257255745224917044) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 136355146301546) (lf 6241820749) (lf 6241820749)) (node (lf 1941725) (lf 8191327237512327004198) (lf 1941725) (lf 1941725))) (node (node (lf 86321998758028) (lf 9150539909450900865052) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 138004682096672) (lf 128108474179749) (lf 128108474179749)) (lf 3522861)) (node (node (lf 22542605918217) (lf 963872580610506792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 8265096220299510841420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194667) (lf 1071978764957499486) (lf 7584194667) (lf 7584194667)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 1008922871206674472) (lf 58826892337187) (lf 58826892337187)) (node (lf 101553901350691461298487312) (lf 8634085144969901506636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 7896026202248525037592) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8855355984270085161004) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 9150666042126304673878) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 7674755344256643710998) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 6862963500321660567580) (lf 5972893719) (lf 5972893719)) (node (lf 12819325111) (lf 8855392017465150701620) (lf 12819325111) (lf 12819325111)) (node (lf 15034212570) (lf 1130494775330652172) (lf 15034212570) (lf 15034212570)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 9150638988642703196188) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 123157516910646) (lf 14027382921) (lf 14027382921)) (node (lf 131407277777095) (lf 1130511270018580522) (lf 131407277777095) (lf 131407277777095)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 1080983764853276712) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916739) (lf 8265105231896812109908) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992464) (lf 8560081958509419560968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801122309) (lf 8412670144302153367576) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405335) (lf 8855419034664868462636) (lf 3691405335) (lf 3691405335)) (node (lf 15101272217) (lf 8634103170363527299168) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 8781397866791225835556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 8634085131775761973300) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130496975025029142) (lf 6778806339) (lf 6778806339)) (lf 3277077)) (node (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8412670162993851039802) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1130511271360757822) (lf 66528037642341) (lf 66528037642341)) (lf 3539285))) (node (node (node (lf 10268778629) (lf 954846689523728408) (lf 10268778629) (lf 10268778629)) (node (lf 1450155) (lf 1080992560946429992) (lf 1450155) (lf 1450155)) (node (lf 102762974726248130400518164) (lf 123159530176596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974947) (lf 747674506507845644) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 8634085116382599184408) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 9150666019036560490540) (lf 3691421737) (lf 3691421737)) (node (lf 9224371956933029675162) (lf 9150639028225121796196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 958557) (lf 7305766428382346068006) (lf 958557) (lf 958557))) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 8264979114614571089974) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 1130514567479771162) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1026919682631049348) (lf 954863182198259752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 8486529196882861523002) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459)) (lf 3391845))) (node (node (node (lf 112160656171140) (lf 8633850929201975492632) (lf 112160656171140) (lf 112160656171140)) (node (lf 1450157) (lf 7527091331768779194412) (lf 1450157) (lf 1450157)) (node (lf 122609976533143) (lf 9150566962934502342742) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8560027923010472411158) (lf 2056403) (lf 2056403))) (node (node (lf 118207768879251) (lf 810733698323644444) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 9150422829054728552500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 138000118751274) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 8560262121186212380714) (lf 2105593) (lf 2105593))) (node (node (lf 120956816359564) (lf 8265123215508996046876) (lf 120956816359564) (lf 120956816359564)) (node (lf 56630687883331) (lf 8855392018564662329398) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003056068993060733092) (lf 1130496976098770982) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473717)) (node (node (lf 57727649128487) (lf 1035930175722176552) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 8855392030659290234956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 5682227753418909384712) (lf 7584194661) (lf 7584194661)) (lf 3457393)))) (node (node (node (node (lf 106663500726404) (lf 3473789) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550774955) (lf 1080980466318344232) (lf 12550774955) (lf 12550774955)) (node (lf 16174948557) (lf 8634103159368411021388) (lf 16174948557) (lf 16174948557)) (node (lf 1648379043718676558) (lf 8560027915313891016712) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 12013723795) (lf 9150404799263056248856) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 8043735273822407524396) (lf 3557187605) (lf 3557187605)) (node (lf 14564384981) (lf 8486511200076538052698) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 8560036932408750424090) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797321) (lf 8486276978811053899804) (lf 2214797321) (lf 2214797321)) (node (lf 1556656) (lf 8265105214304626065460) (lf 1556656) (lf 1556656)) (node (lf 53332690018385) (lf 1130512367516958732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 8560289168072744091736) (lf 3178765) (lf 3178765))) (node (node (lf 87650737709102135901454371) (lf 136349911810076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638143173) (lf 8634112154473037873206) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266394278) (lf 1130522265135022122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 6346382606463792283672) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 1053965465221333032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 8634085127377715462188) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 8191210142822503530532) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957989897410068490) (lf 7822239228152575868956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8855464075059188760628) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1130514567211335702) (lf 6913024035) (lf 6913024035)) (lf 3293463)) (node (node (lf 99517413499043) (lf 954862082686615592) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 9150539925943575281722) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 1130522266477199422) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359067))) (node (node (node (lf 352267) (lf 1035911484024356888) (lf 352267) (lf 352267)) (node (lf 1400999) (lf 16643981352) (lf 1400999) (lf 1400999)) (node (lf 9003002018649834406036) (lf 125358553464916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007667) (lf 8781397853597086302220) (lf 1007667) (lf 1007667))) (node (node (lf 7822122132367603810436) (lf 8634103130781108699160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623145) (lf 7896026217641687826484) (lf 8120623145) (lf 8120623145)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (node (lf 761917) (lf 8191237165519779430438) (lf 761917) (lf 761917))) (node (node (lf 33537051025421) (lf 9150503880653881835548) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840311491) (lf 8265060179407863906358) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971941) (lf 138000118136864) (lf 59930430971941) (lf 59930430971941)) (lf 3408169)) (node (node (lf 10847144912192706764806) (lf 1026920777309929512) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388872717) (lf 126456320278586) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288167125515646877738) (lf 1130525565817438282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539301))) (node (node (node (lf 9961593097067841011718) (lf 7822230218754297856024) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 117657945956498) (lf 954848888546983964) (lf 117657945956498) (lf 117657945956498)) (node (lf 1126004372998078634) (lf 8043699249423435006004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 7969930285327948841008) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 8486466144289054965814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273482279) (lf 1130512369261789222) (lf 57731273482279) (lf 57731273482279)) (lf 3277113)) (node (node (lf 3288670245) (lf 12482723880) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 8634040108973627719756) (lf 6376005711) (lf 6376005711)) (node (lf 7315693613) (lf 7674476113383164837896) (lf 7315693613) (lf 7315693613)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 1026932871938015272) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 8412697194487219961932) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 675614713043927048) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 8633886957998994522136) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 8855274919476792344620) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348821) (lf 125358687682646) (lf 53332287348821) (lf 53332287348821)) (node (lf 958517) (lf 7305766419586253045782) (lf 958517) (lf 958517))) (node (node (lf 13745439023113) (lf 1035913683047612444) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 112162266251316) (lf 4094124061) (lf 4094124061)) (node (lf 8265136760400524181660) (lf 1130525561388253192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293443) (lf 8560199086184591867974) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 126458200121538) (lf 8265123229802647207990) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029808365639) (lf 1130525563401519142) (lf 61029808365639) (lf 61029808365639)) (lf 3244351))) (node (node (node (lf 1409392645) (lf 136347495235595) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 1035945568885194792) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 7453232278088559411208) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29139004465171) (lf 7822338305145354944536) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 9150539918246993887276) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 126458467762266) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 1044926379994693664) (lf 16577781943) (lf 16577781943))) (node (node (lf 972861642219094152) (lf 6862999529118679597084) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 8265123228703135580212) (lf 1597507) (lf 1597507)) (node (lf 12986944727638820388896) (lf 1130496974890811412) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211535)) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 15638143113) (lf 131953610063926) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 1130512369932877872) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 319495) (lf 8633778871607937433624) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1080989262411497512) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 9150566961834990714964) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014896) (lf 6124985642184786214924) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86321931657349) (lf 8855401009271242670104) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 8855464070661142249516) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 9150666047623862812768) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 8560054953404329705510) (lf 1007707) (lf 1007707))) (node (node (lf 102265051635858) (lf 7822257242551085383708) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734412128323) (lf 8855491096656953032756) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 137999044313114) (lf 15369789635) (lf 15369789635)) (lf 3490077)) (node (node (lf 125905692565637) (lf 1035926877187244072) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 119859250413626) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712016103) (lf 1130514570298343492) (lf 16712016103) (lf 16712016103)) (lf 3277151))) (node (node (node (lf 81000833945388945089052676) (lf 6715389545532692463640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958079) (lf 8264952087519248678956) (lf 1958079) (lf 1958079)) (node (lf 65427317907527) (lf 9150639019429028773972) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056437) (lf 6125012668180596998164) (lf 2056437) (lf 2056437))) (node (node (lf 47832447000599) (lf 8855491081263790243864) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120508441) (lf 8855256909476329340980) (lf 8120508441) (lf 8120508441)) (node (lf 6510321749) (lf 136354877866086) (lf 6510321749) (lf 6510321749)) (node (lf 2105589) (lf 8191291208715307974694) (lf 2105589) (lf 2105589))) (node (node (lf 85837127663781805736230924) (lf 8412670146501176623132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295801989) (lf 112162400469046) (lf 14295801989) (lf 14295801989)) (node (lf 128108474425509) (lf 138002668584992) (lf 128108474425509) (lf 128108474425509)) (lf 3391789)) (node (node (lf 126456052375714) (lf 12214255656) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082885) (lf 136351925076026) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224435015574619766954) (lf 1071975466422616152) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 13690830888) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192781) (lf 119860458373196) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 8559964864919107715080) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 6863008534118911098904) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 8855491115348650704982) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007221) (lf 8781505945485701529622) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233367) (lf 10469310492) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 137998104789004) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3482023) (lf 8781695123058330501190) (lf 3482023) (lf 3482023))) (node (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 8412724203990356328502) (lf 13356277897) (lf 13356277897)) (node (lf 108203214782563847118798886) (lf 1130534359494672422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 12214255623) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 14362001448) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 128656551526476) (lf 6107586579) (lf 6107586579)) (node (lf 62129856913457) (lf 8781397851398063046664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 112160387203096) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566636692) (lf 117659287601196) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368537) (lf 9150666044325327929434) (lf 14564368537) (lf 14564368537)) (node (lf 8121147497) (lf 7969741127546529169444) (lf 8121147497) (lf 8121147497))) (node (node (lf 118757524668552) (lf 8264952078723155656732) (lf 118757524668552) (lf 118757524668552)) (node (lf 5570617411) (lf 119858847760436) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1130493676490096662) (lf 1859683) (lf 1859683)) (lf 3326223)) (node (node (lf 8338730055520019054755) (lf 1053936877918584872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874094915720) (lf 9150503897146556252218) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642343) (lf 1130525564072607792) (lf 66528037642343) (lf 66528037642343)) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 819738698689347608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 1080990361923141672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 8634085149367948017748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 7453160222693544607756) (lf 958563) (lf 958563))) (node (node (lf 117108257235077) (lf 9150566928849641881624) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 8855491092258906521644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357895706) (lf 9150621013826612281444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056379) (lf 8191147093527231856678) (lf 2056379) (lf 2056379))) (node (node (lf 119859250946194) (lf 9150422815860589019164) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042021381) (lf 131953475846196) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (lf 3244321)) (node (node (lf 1026915284114751620) (lf 12080021544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173263995074) (lf 8855446063959214129210) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16712081641) (lf 1130514570432561222) (lf 16712081641) (lf 16712081641)) (lf 3490145))) (node (node (node (lf 112710479093893) (lf 7895981166252251250712) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227708629008) (lf 9150395803058917769260) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881991) (lf 136353669906516) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 8191327227616722354196) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 131951596797976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399003) (lf 8264979113515059462196) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 136355548954736) (lf 6241820701) (lf 6241820701)) (node (lf 1153058959936815324) (lf 8560262118987189125158) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 120956816408724) (lf 116558702215196) (lf 120956816408724) (lf 120956816408724)) (node (lf 125907840311429) (lf 8412670160794827784246) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 1130496975964553252) (lf 130307497435301) (lf 130307497435301)) (lf 3178801)) (node (node (lf 57727112241189) (lf 981886979388424232) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 8412670172889455689804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 1130534363252768862) (lf 7315742821) (lf 7315742821)) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1026937269984591912) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 8855446073854818779212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 131955757547606) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147447) (lf 8191327228716233981974) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 7822194192156302082076) (lf 2214797333) (lf 2214797333)) (node (lf 1564859) (lf 9150539922645040398388) (lf 1564859) (lf 1564859)) (node (lf 15034212566) (lf 1130496974353940492) (lf 15034212566) (lf 15034212566)) (node (lf 3211529) (lf 8560262142076933308496) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 128653330300956) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 8486529194683838267446) (lf 15638143175) (lf 15638143175)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 8412679184486756958292) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 8781442887394336833544) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83417800140907063963435012) (lf 8634031073187070640152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228309031) (lf 9150566939844758159404) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930329) (lf 8855464099248444571744) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956185305) (lf 7969786163542802956324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738740763) (lf 98966515908636) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 8855446060660679245876) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 1130500273559961622) (lf 6778806307) (lf 6778806307)) (lf 3162391)) (node (node (lf 55528357437477) (lf 819754091852234792) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 8486457139288823463994) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227497) (lf 1130512370872401982) (lf 62129454227497) (lf 62129454227497)) (lf 3359063))) (node (node (node (lf 10201669764) (lf 963853888912687128) (lf 10201669764) (lf 10201669764)) (node (lf 1450151) (lf 15704342568) (lf 1450151) (lf 1450151)) (node (lf 121510599237781) (lf 8634103163766457532500) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 7231862344203410636812) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 8855446045267516456984) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421721) (lf 131952938975276) (lf 3691421721) (lf 3691421721)) (node (lf 9224371956933029609626) (lf 128658162139236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 958525) (lf 7969849215037097885734) (lf 958525) (lf 958525))) (node (node (lf 33537319477275) (lf 8412634117704157593628) (lf 33537319477275) (lf 33537319477275)) (node (lf 14295802051) (lf 8633913996089433210934) (lf 14295802051) (lf 14295802051)) (node (lf 59930430972003) (lf 1130525562596212762) (lf 59930430972003) (lf 59930430972003)) (lf 3227943)) (node (node (lf 56628540153895) (lf 963870381587218472) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140427) (lf 9150611983537613340730) (lf 51132727140427) (lf 51132727140427)) (node (lf 58830516477995) (lf 1130534361642156102) (lf 58830516477995) (lf 58830516477995)) (lf 3424613))) (node (node (node (lf 112161729912964) (lf 8855211858086892765208) (lf 112161729912964) (lf 112161729912964)) (node (lf 16174686381) (lf 8264961094718503436332) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 119861129461846) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 6494001593950499291158) (lf 2056371) (lf 2056371))) (node (node (lf 118209782161559) (lf 819740897712603164) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178115550791936065562) (lf 102266661453876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 138001997799494) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 8781623050071129653290) (lf 2105585) (lf 2105585))) (node (node (lf 2214846491) (lf 8412697168098940895260) (lf 2214846491) (lf 2214846491)) (node (lf 12027664488512300269574) (lf 9150539923744552026166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 1130500274633703462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506485)) (node (node (lf 2751782921) (lf 1053944574500093992) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898083468) (lf 9150539935839179931724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 630578716770140168) (lf 7584194637) (lf 7584194637)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1117009263874179112) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353741) (lf 8855464088253328293964) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090855) (lf 8781388844198808289288) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 8265096202707324796972) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 8855446081551400173658) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130791) (lf 8781559990880253329434) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 8633850931400998748188) (lf 48930482233353) (lf 48930482233353)) (node (lf 17181425840) (lf 8486466143189543338036) (lf 17181425840) (lf 17181425840)) (node (lf 53332690018337) (lf 1130525561656688652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 8781695132953935151192) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 810742494416699432) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 8855473083357955145782) (lf 14564237449) (lf 14564237449)) (node (lf 8781695141208057757862) (lf 1130525563669954602) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 6715317487938654404632) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1080987063388209192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 117661971955796) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 7674755336560062316552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235091) (lf 8265105198911463276568) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8855446056262632734764) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 126458870415456) (lf 52233044189259) (lf 52233044189259)) (node (lf 1121531563521933528) (lf 8560145024297365651492) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 102814874558611) (lf 8264961085922410414108) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 9150611980239078457396) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130517865746268182) (lf 7181459523) (lf 7181459523)) (lf 3195163)) (node (node (lf 125905692565667) (lf 963869282075574312) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 116560715481146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 1130525565012131902) (lf 132506789404901) (lf 132506789404901)) (lf 3391835))) (node (node (node (lf 614411) (lf 1053925882802274328) (lf 614411) (lf 614411)) (node (lf 1564843) (lf 6862999537914772619308) (lf 1564843) (lf 1564843)) (node (lf 9002984002601856041108) (lf 8634112170965712289876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 7822230218758660702340) (lf 9150611964845915668504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 8043600170231632674868) (lf 8120623129) (lf 8120623129)) (node (lf 6510321755) (lf 8855491124144743727206) (lf 6510321755) (lf 6510321755)) (node (lf 14020074998952721350716) (lf 8560172046994641551398) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143888187405) (lf 112160655638556) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 8486421108292781178934) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 138000520839200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162411)) (node (node (lf 10847144912192639614982) (lf 1035927976698888232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947140) (lf 8855491099955487916090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 129207851638955) (lf 1130531063375659082) (lf 129207851638955) (lf 129207851638955)) (lf 3359079))) (node (node (node (lf 1140957193) (lf 7896017195049270280216) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 123159664394326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 8191102048734865047574) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386017198226) (lf 963856087935942684) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1126004372998078618) (lf 8265060178308352278580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304989) (lf 137997836353544) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 8560262124484747264048) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 8634040096878999814198) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 1130514568285077542) (lf 61029942616135) (lf 61029942616135)) (lf 3359035)) (node (node (lf 26940786647049) (lf 954875276826345512) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 8855401037858544992332) (lf 7449747535) (lf 7449747535)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005)) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 1053954470104891432) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 8634058123372137234508) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 6124994647185017716744) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 8855247886883911794712) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 9150422824656682041388) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 8634112172065223917654) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053))) (node (node (lf 1677910037) (lf 1053928081825529884) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 14027382981) (lf 8634058111277509328950) (lf 14027382981) (lf 14027382981)) (node (lf 61029808365607) (lf 1103509463195516966) (lf 61029808365607) (lf 61029808365607)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 327687) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 1053959967663112232) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 126457528238156) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 7896125281440327368728) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566751396) (lf 116559775957036) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043033) (lf 8855491117547673960538) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577650871) (lf 1044943972181000224) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757524684948) (lf 7527082315773431414812) (lf 118757524684948) (lf 118757524684948)) (node (lf 5033730115) (lf 8634058110177997701172) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1130514567077117972) (lf 123710025179345) (lf 123710025179345)) (lf 3244303)) (node (node (lf 12013854883) (lf 963864884028997672) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766020804) (lf 136351656640566) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 62129454243941) (lf 1130514568956166192) (lf 62129454243941) (lf 62129454243941)) (lf 3244369))) (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1117018059967332392) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 119860995244116) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 6051207673089068548108) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339658901) (lf 9150548914451132366872) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 9150611975841031946284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 50033349713947) (lf 131956428636256) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 8781415882289246978086) (lf 1007675) (lf 1007675))) (node (node (lf 119857237680274) (lf 8412553052910864777244) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042021443) (lf 9150639001836842729524) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1130493676758532122) (lf 15369789603) (lf 15369789603)) (lf 3522845)) (node (node (lf 125906229436549) (lf 1053941275965161512) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860459299010) (lf 8412724206189379584058) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803301) (lf 1130517868833275972) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))) (node (node (node (lf 81000834017446539126980612) (lf 6862963498122637312024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731369638) (lf 8486313016404165951532) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232641372183) (lf 128657088397396) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 747678904554356756) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 9150638986443679940632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405152774043533336) (lf 9150404814656219037748) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321741) (lf 9150666053121420951658) (lf 6510321741) (lf 6510321741)) (node (lf 2105581) (lf 8560226090190170095654) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 7896161326730020814902) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 138003205521440) (lf 125909316706469) (lf 125909316706469)) (lf 3440941)) (node (node (lf 26940786663461) (lf 918836583665713192) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 7896161338824648720460) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444022773874507946) (lf 1130534362850115672) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 963886874261880872) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12396644407632502292496) (lf 8412724216084984234060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676909) (lf 693629111553441800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 7527091320773662916632) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8412634126500250615852) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 9150639020528540401750) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 7453367393773962166294) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 6641602571436743295004) (lf 1677910025) (lf 1677910025)) (node (lf 174826577149982) (lf 8486457135990288580660) (lf 174826577149982) (lf 174826577149982)) (node (lf 12913148743045081579550) (lf 738667312957390860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3514795) (lf 8781650089261079969866) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884619280) (lf 8855473069064303984668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335815) (lf 8634085132875273601078) (lf 14564335815) (lf 14564335815)) (node (lf 128108608643271) (lf 1130500274902138922) (lf 128108608643271) (lf 128108608643271)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 1080989262411497479) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 1008926169741606952) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 9150666036628746534988) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 8560054936911655288840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509573) (lf 7896161310237346398232) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 131956025983066) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121147481) (lf 8191102056431446442020) (lf 8121147481) (lf 8121147481))) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 8412724202890844700724) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 747680009770287126) (lf 6913040483) (lf 6913040483)) (lf 3178773)) (node (node (lf 1351717) (lf 1080958476085461032) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 112162668904506) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243881) (lf 1130531061630828592) (lf 62129454243881) (lf 62129454243881)) (lf 3473749))) (node (node (node (lf 9740061023700435124228) (lf 837753097467265048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1117019159478976552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 7674521151578461880332) (lf 958547) (lf 958547))) (node (node (lf 117110136316053) (lf 119856968712216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 9150638997438796218412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584816600607743361050) (lf 126459138850916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 136351522422836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442819) (lf 1130511268944838682) (lf 15772442819) (lf 15772442819)) (lf 3277089)) (node (node (lf 1026919682161262724) (lf 837769590141796392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128657491845314) (lf 9150593969139103825978) (lf 128657491845314) (lf 128657491845314)) (node (lf 1117024664621465828) (lf 1130517868967493702) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 8264916047727113371672) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 8412697199984778100822) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 8781695095570539806740) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 136349643374616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 8486340042399976734772) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241755165) (lf 137998105485324) (lf 6241755165) (lf 6241755165)) (node (lf 17249018097) (lf 8560289140584953397286) (lf 17249018097) (lf 17249018097))) (node (node (lf 120956816408716) (lf 8265105201110486532124) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182341) (lf 8486457137089800208438) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 1130512369127571492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569)) (node (node (lf 3288670247) (lf 1008908577555300392) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 8486457149184428113996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 1130534363923857512) (lf 7315742797) (lf 7315742797)) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 10994520700901422022666) (lf 1035944469373550632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12396716473473078755344) (lf 9150593979034708475980) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929895) (lf 7969732104954111623176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 8412535036313332006936) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 112161729380396) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 136353804124246) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798679) (lf 8781695096670051434518) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893641) (lf 8264916049926136627228) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 116560312827956) (lf 1564855) (lf 1564855)) (node (lf 14967062742) (lf 1130500272888872972) (lf 14967062742) (lf 14967062742)) (node (lf 3227913) (lf 8781623070961850581072) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 9150666010240467468316) (lf 3422871587) (lf 3422871587)) (node (lf 15637995657) (lf 8855464076158700388406) (lf 15637995657) (lf 15637995657)) (node (lf 135805189808295) (lf 1130514568553513002) (lf 135805189808295) (lf 135805189808295)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 14630469672) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 8634040113371674230868) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 8560145008904202862600) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980732527781374738436) (lf 8855392002071987912728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309015) (lf 119858310889516) (lf 4228309015) (lf 4228309015)) (node (lf 16711884953) (lf 9150612004428334268512) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 8560081973902582349860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85231410240267290920763402) (lf 6863008536317934354460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 9150593965840568942644) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (lf 3227927)) (node (node (lf 55528894308389) (lf 837768490630152232) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 8634031091878768312378) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 1130514569895690302) (lf 66527500738601) (lf 66527500738601)) (lf 3408215))) (node (node (node (lf 106507) (lf 981868287690604568) (lf 106507) (lf 106507)) (node (lf 1564849) (lf 1117024657037197352) (lf 1564849) (lf 1564849)) (node (lf 121510330671253) (lf 8855464092651374805076) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007715) (lf 8191093036038052151308) (lf 1007715) (lf 1007715))) (node (node (lf 117110136283269) (lf 9150593950447406153752) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 136350985551916) (lf 8120623157) (lf 8120623157)) (node (lf 9224362949183415074970) (lf 9150666049822886068324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 893021) (lf 8191210143922015158310) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 8633995046589074866204) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 102266795671606) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264581) (lf 1130534358689366042) (lf 57731139264581) (lf 57731139264581)) (lf 3260711)) (node (node (lf 10846928731713944436742) (lf 981884780365135912) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388921869) (lf 125356808634426) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 1130517869235929162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457381))) (node (node (node (lf 112161730035853) (lf 9150359763266782461976) (lf 112161730035853) (lf 112161730035853)) (node (lf 1974449) (lf 8633895976193365557292) (lf 1974449) (lf 1974449)) (node (lf 9076798002144061571270) (lf 8412724221582542372950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 7010510428015306260502) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 837755296490520604) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 7822338320538517733428) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 138002266234954) (lf 14832853149) (lf 14832853149)) (node (lf 2105569) (lf 8781695107665167712298) (lf 2105569) (lf 2105569))) (node (node (lf 2214846487) (lf 8634058096983858167836) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 1130507971215212582) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869)) (node (node (lf 7046766631) (lf 1080966172666970152) (lf 7046766631) (lf 7046766631)) (node (lf 5436465227) (lf 116561923440716) (lf 5436465227) (lf 5436465227)) (node (lf 7584194605) (lf 7231754255613330292744) (lf 7584194605) (lf 7584194605)) (lf 3506545)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 14227767336) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079633) (lf 125358016593996) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 6272640657369000624136) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 7527109335172172431384) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 8412670155297269645356) (lf 4094074901) (lf 4094074901)) (node (lf 119311441764505) (lf 9150593986731289870426) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130775) (lf 8191327230915257237530) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 8855211860285916020764) (lf 84122774184073) (lf 84122774184073)) (node (lf 2097342) (lf 8634040095779488186420) (lf 2097342) (lf 2097342)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801)) (lf 3244301)) (node (node (lf 11476967587) (lf 819749693805658152) (lf 11476967587) (lf 11476967587)) (node (lf 15637979273) (lf 126456051843126) (lf 15637979273) (lf 15637979273)) (node (lf 9076843046387410583718) (lf 1130531061228175402) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440973))) (node (node (node (lf 13221798021) (lf 6862891440528599253016) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1117015860944044072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314385) (lf 8560199052099731406856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626131) (lf 8412679151501408124952) (lf 99516339626131) (lf 99516339626131)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 52233044189211) (lf 8855491120846208843872) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410180968664) (lf 8191237164420267802660) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120407060603027) (lf 8633895967397272535068) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 125356405981236) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1130522263792844822) (lf 7181459491) (lf 7181459491)) (lf 3244315)) (node (node (lf 125906229436579) (lf 981883680853491752) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 9150548933142830039098) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 1130531062570352702) (lf 136904835916005) (lf 136904835916005)) (lf 3440987))) (node (node (node (lf 1155085) (lf 1080947480969150488) (lf 1155085) (lf 1155085)) (node (lf 1958059) (lf 7527082324569524437036) (lf 1958059) (lf 1958059)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 7969930265536739541004) (lf 811059) (lf 811059))) (node (node (lf 7822230220957683957892) (lf 125354526933016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557105689) (lf 8412535051706494795828) (lf 3557105689) (lf 3557105689)) (node (lf 6241869909) (lf 128658296356966) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 7453376409769309945894) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 7896161312436369653788) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295867589) (lf 8633995060882726027318) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280612) (lf 138001460477984) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195179)) (node (node (lf 12282290339) (lf 1053942375476805672) (lf 12282290339) (lf 12282290339)) (node (lf 100344827939109294114947084) (lf 128655343566906) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234498250) (lf 1130534361910591562) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408231))) (node (node (node (lf 2214731789) (lf 8043591147639215128600) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 7822257251347178405932) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 8486529212276024311894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991349) (lf 8560036930209727168534) (lf 991349) (lf 991349))) (node (node (lf 117659959230615) (lf 981870486713860124) (lf 117659959230615) (lf 117659959230615)) (node (lf 1126002723126591642) (lf 8412634130898297126964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 1130494775062216712) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 8781623053369664536624) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 8855401025763917086774) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 1130517866820010022) (lf 61029942616103) (lf 61029942616103)) (lf 3440955)) (node (node (lf 57727649128485) (lf 963882476215304232) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 9150548943038434689100) (lf 5302214727) (lf 5302214727)) (node (lf 16175177963) (lf 5682263782215928414216) (lf 16175177963) (lf 16175177963)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p26702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40541e583cf07a20c9419883f500be3eac12f8d149f5701640438faaa02b097c6cb50139bda119c6a14f939a3a3e7c6f04d1f9a3e3e7c6f14d199b7a36e468c84c51f2534566ce8d151b3213147cf8d96a02337546b0872d07fa054c1f3500f8d961b34806c2f117893fee17886c90d9a3fea805cd43080634ea804cfb308063682803c04120011fce36586c90fe5401636586c91b6a36f47ae84c51b6d400e7d984c51b39400603d87290fd61e1c187446588ca3ce2690c4b51a42355a7ffc5d307793ff61768f389ff7174c5ef43b985e20024005813b077208627fcc20b0df7010437d41779eba376a084c10902ed1cb63968dd507fe377a7c9cf9f1b6d09c603d8f9304e1164e6d785931b492f0e1788bc29f873f0c6ed4ff780f61c8c4078713009d3fd615f82bb1e711c1e38381d89fe7174c6554ff184d20c827e0c30d1a451fee40b87fb0cc53e8e02081eb0042012a39dc109010607c400347198082013220ac51f0829001e02087190f8e1d640eb800700063e8a38cc0410e321cec7e04401881210027f7cda3057a34d23dec19f0f793fb61298d729fd7067c0e44fdb86ae3d0a3dec6c90d9a08fc114410d821a1ef27e6c03b033a07227decfdd0e3d3ed626e842b0a12132a3a6cf85012605ca0bbc041010605dc0c580e71f7a1d3225ac4b5062e3fa26b3c79306ed34fe1228fcc99fb1b744028817102904360868d2b023a33ea086c111021a33f23decd3f1ace0424681470f86560dd235dc70f0f6112d625a8fda8ccb205c3de44b59f6a1b2425a82db19d512d636486cb19563ed433286750cd21b7c36682d905a61aec4748b49094e12d41548c910a22330c05d80c70a12052c6aa48079012201a3d5c8170f553fa636f831e8edf08643b0875f100220443aa876f1f8e15e413886270c493f9e6db84031b813516011804e9a471b7c18e4d219a96174c6a94d0981263e1211ac2351a4234240a88d0a9a4305740a98d20846b348c6a281571a1908b611a822d1a293ece36586c91b2e3d746ca4f978d923e5c7d98a549fcb1b2c36483cb07ce0f4400e80649fc706542c581dc9fc320043aa4d6d820a039a11ac235046235b27efc74d1fbb200438b4d118d961b2420184071afa3d746bd40ef808601ec7dd80ee8efb20843be43e78d961b247ae83cb1a360f9c6e7422d845a34427edc6c917413f666be858b1b993efe7df80668e3b204438e4f959f2a09ba7ebcd7f1f3e344a7eac6cb0d9235246a9858b1eba354279cc6630dba3ce43fc4fd39b9e11cc6f04fd18abe3e863318fa10fa13f3e30b8caa9f9b00dc0384fcb82ea054c7e4c07b00ca1c8c407871a9f7300b403847998d9a2f6a396c403080e3732384c79900f61c2439647018e021c9c03d46fb80f61c8c39386fb0e021c4c3c98fb9009d3f1e0ca81d89f3f1b2c3648f9e88e71b2c2394fc58b160dda239c4730a2d3f0e7ae8dd29f83012c00080e69f7f1c74408876e9f7b200439b4fbb8e6e20043934fb9800a0dda7dbc05900b6352a7dac6c914a93ece366821513f53e5e0228f969f6305f40734faf84ba09327d6c6df06453eae1fc8047030201ec39187270df61c043d28793081e14241ba4f918112062c03d8f910e913ea636686cb02913e9e36f8fa584ae0c8a7d1c0e700961d2e39a880f0e251cc60c580b50e9620443984fa190421fe27cfc3e707953e7613082cc8fcb205c3f247078eb201ec383872a83a71b343658f988397072c00881d29f3706540eb4f99813205327cbc26d1f2b01ec7c9c76d1f23203c3914f8f806a01c2200c6cb0d92101420087f39baa3d746ef470d8e1a1fca7c6c0131f1700640e44f878dc619cc3328f869f13102c1f54f8786c611627c2c6cd0d9605327c1c38b1bdd3e0635380f505220b2a0d4c68b06be13fc22c41a7834e06a433e470f8e1e20327bfc0f50599058609981609efb031c7bdc68d050e0aa27bcc6a11edd3dde7a8801a9eeb148c34184250f961eb42274f73818e1a1c14482a89ea71a2c217849f0a02032422d47718dba3d4c3b84f718d3e128c7b7c6f31edb1a1c35d47fd8ffa198a7b5c7430f5b20243d64f698f521eee41087ba8b9b1a1c2e686b68f6b198c3df88090ff91c463d4870b90421ed2216c8090ee10ca634d848d01ca11aa015c6dd10262064388870b0f761f743ea84c90aba157c32a8329005616340c9842c9ecf13fc306836907d510b6213842d069e00343c5880f0df13d9630184f507860faa7b1c6890ade1bac22c4f618342067c17f4f5f85fa097417f4f5d866e0f3a153c68d054d3d6e04880d885ff1b3417f47958f2a1fac39c4f5985120a9a7abc6810ac63d5636e87d51ea7202440c4f518342068c33e4f4f8d920f3a7a6c69f0a213d2e32182590c913d2604b84408d7f1bcc35f441387ee104a7a3c09101b53d1627d83f4896312c435f447f817606ec00d447988fe19b423c4667887210ec33d8667054e3d0e0e381bf00353d0628186ec9e7f138436283b50bde3cf62648f3b8dba1eec79cc82110253cde40287d3902e1f4a79ac2391e671b743b487f510353cc636284e1076a133a797c4dd09953cb633b866d1e57167c794c2630b3131e67948c4f090e31e2794c48b092230e2793c433086a006a792c4ad110d3c8e2f88a529e43137436285090856132278fc5f509ce0f72359c67f0d65) (q (ReplayFast.packedGroup 6 0xbb436586c9079e0cc41928f5d0802060402c804100f61c8c393880f10021c4c3c9826f04ae08b4380858b1aea35e40118207009d09be09a82ed008240147e28d7684cf1b2c36483cb07a219a47ae86710b460844200818100b20104366830d05e2099c137807b00fa021c1f38d1f17b6162c7eb426f8cd219c42d181810d921b3439487eb0f0e09bc1888bdb17be185c5f1901713f607546bd8d7f0afa19046c5426f8e521fac3c386191b1908b66bd826f1b4901a6034822d04b609846c8422d826a01a4176840103020164116825d04a640146bb8da30b1602140f886fa85db3e9c6e0422d80d2364480182330d961b2412b83cb079e0f441928fab0b0101a611981350802060402c80410d961b8436483cb079e0f4400c8013064a0cc4034825b04aa400c6c98d8f1f56008c0428d1500f6017c391824d101e1c6c3c5806706a208b42a981cc80d308cc36586c9079e0064366832f04a608a40348085010e08d67e48f9f1b5101a611581350cd21b2436582331eba19c42d183cf0662005c1e584bf098610040c08059025e010437186cd0ce601ec3918729101e1fac3898787098a11942058f9f00d22f7c1888bdb055e185c5f1841d17a214245e0848108ee03e4090816f046a253a034c059008201ec391880f0e361b2436583cb07a21b0409982ef05da01a47f28d1319de345c2c581f10ba9119637186df0dc21b2436683f50c8e01bc232813317be2f6c30b8be288cb1b2423244c5808236346d88dcb03e23512197c2330d961b241e7832507960f4409a90031b423eac197807d1a2911964cc89950c2e2642197c135080201640c0804100f61cac3e387ed0e4e20043c986690d921b2c1198f5d0ce2168c25f84c30d821b348018cf31ae6162c66f8bdb0c360bbc17685eb008215ec1bc832f08c908ce26281350802060402c82331b2e18ec6db826104ae161c2c4463b898a08cc6cb81350802060402c804105e218ec12a8da7010a400231dc4c50466365c1788d7d056a0c3433a86690d9a0b245ab4233826a1314200818100b2010412e825b04a636dc6be8da7010a01ec39487eb0f0e08cc30cc2b5062108ce09a840100b2060402084c504a6369c042825b1afa07c46ef825d1b6e08cc67b84bf09861b0417782ed0baa15fc7ec83911bb9175603d872b0f8e1fb439388010eaa1c1c0ed861b03320afc3148f388b0f020c6b14233826a131425f84c30802060402c80411bae021c03d87290fd61e1c2c38d97046636dc13082570b1335f46d3826f83e23e5a119c4c51bae377c36f86e10d9a0bc4119825504dd161e20080590302375c043804100f61cac3e387ed1bbe33dc36086df0dc21b3412e825b04a636dc6be86471b4e18bc0f8861917c6186c7ca82ef05da16242c385f11e7109be3238da70c5e2f8a119c2f103020c4426282b51af904d602c80410d961b2409a826f04663d7412f83cf1ba636741988dc9004617546f08f9f1a3a01f412c82631b5a3614118819503e2085c0278fdd0ec1175602c8041010e0fe412c826304ca36b46c28dbd03e205fc7fb423384de04d402c80410d92376c119825904c6099412f8dad1b0a36f46ce8085032a07c40bf85d51ba618ec1db876e8c77010403d8723101e0e1c3898d451b91175636483ff0e0e15e42c186250c7637a2119c26f1bb613042638cf9026a016402086c10d92378404383f704b2098c132825f1b5a36146de8d9d03e206540bf870700f615e439287270c4a204440086270ebe1d547ca82191f3608cc11785d51fe915ee0208376861f05d46b4426f80b21b2c3648181098a0964131826504de0c3c8028db71b4635dc1e780850f0a0c943808dbf0af218ec312430f84de102c12f826304b212fc26184c5030204d402c86cb0d9215ec7ae83cb1f3e0f3c19285811f92106c02086c90c4a15e43808d7b1b4a07c41874701808210143808d669f93021403e8d169acf01046b34581898a060402c80411a2a363c7d98d7300fa007420281f11fed15ee12f826304b201043608cf71b2e369c6be8085032a07c4187863b1bba1e146e683871b8a008c0278713101e1d4c3ae8fc703ae085c2c0857b057608cc1178f388f0b021420285831ff10c3e0ca86c90c4a15e40ec875510021e14187426f84ca131436586c904de40146db8db907960f3c1e883251f5509be1318259097e130c2628181026a016402086cb0d923f241378f5d07960f3c1e8832506623f2c2bc86250c4e405c6bf8da91b9e371c0f88085080a008c7fb501783020164020808707f601ec391880f0f4a10427e5c18100b23f2c6bf8da91b9e07c404284050df53f2e0c080590082021c1fd8fab1af636940ca81f10e0d09be02086c10d9233dc6eb8da71afa021c1fd819503e201ec38387230e4a1c9c2bc880f10222004312876d0ebe1d54313826f0432075c2f8822f0a6e3fd27e4c4c504be3f2c7d94135826a3f241328dbc9f930bc412f8d9c826b405c09a8265200904d680b84c5026604d402c80410d961b2420290190816099468c8db700fa00741e583d11f91406626290170dc61b2c37086c920320f2c1e783d1064a0cc41fa805f04ca3eac68c501984ca36da80bc2f1202e097c801501785e23f2e20284c500b2010436586c9202e102c12f8d971ab634541e58083003a0f447e55017898a1b8c36586e10d92) (ReplayFast.packedGroup 6 0x4bc37186cd0fe60ff41f3805f202205bc4a74067804201a40038003080e0fe403382630d961b241e783310a260f2c12c8419008235fc6d48dc703e2008c0278713101e1d4c0eb40678d961b24034851300a30f2c20c8de280431b2c03480070a26146428b84630d920f3c198832507960f447ae800302fe0164020807b0e461c9c40788010e361e943c987370042370c0118051032209546d2840f07ce08c40334051800e1b2c3648069079e0cc47ae851307960f44192851708c6000c02c817f008201ec391880f0f4a1c9c40087930042370c011872510221bf438d8519032a0034098840f1fc9001e0bf806900821b2c00385170a26118c28c805102123734239846d1a763764047811101d21cd44078749031e358a084c0690006001c02886cb0a26146428b82f102fe012420183b70212098c396826d08e611b409ac735101e35ac0868749031d042636486cd061a19d43348fc104b21cb40848d8d08e60af41688b5480a31b2c289851902fe01041b883ff07f21cb46eb85271ac6376412c8263023a369c6be81f100a23f7c0c74007800605fc034805900821b2c03d872710021cdc00381351ff637342398d3b0a2e023c231846d01d204446ec4135800e01640bf804100f61c9c400873700d21b2c28b846304da098c0c88135001637342398d3a84db1b2c28b846300823754084846d011e03a40888de6826b1b2c03485130a32145c231800300b205fc020807b0e4e200439b872510221d7c391880f0f4a0bc428386c90322065410c83b50016042412c81350c4a189c209841f03b73f4c69e4135808215e438381f103f2164a084cdd508e6350a005c17f00b204d2003c00300b205fc020807b0e4e20043c9872510220bc403485070d961b040038ffb19ee145c23183750ebe1cf402c800900160cb409b8219042e138c18585d11e79001e084800704c6377a084c109000601640bf804100f61c9c4008755000e35f46d381f103af0ad47cd4109800e09646ef4007800601640bf804100f61c9c40087930e4a20443af873d00d20ee4187400382fe01a402c86cb0d921b3400183b31eba0f2c1e783d100320cc4003810904b6097c11482530456075c3f98d7b1b4a370c1fe81f100460f9c7df826c83af101c1fc8dcb1a3e13140118fbd00cd042636586c90a260f2c1d98fb307f210646cc40078d96145c23186c9079e0c947ae8041000e096c129807b0e4e20043c9802103b635ea010c04106e9001e36586c9079e0c941d980411f661c24187400382fe01a400381090006101c3968403201211cc12d900b1a220af46b1873b04a6369a001c17f00d2016402086cb00f61c9c40087930e6e000c12d8d97062236542398d330a2e023c231846d01d204446cd4003821201a41378253000601a40bf8059008201ec39388010e6e00840c8c0410d9635ec2398d310a2e023c231846d01d204446c04021808201ec39388010e6e1c8c407876d061a1b2c36486cd0a2e118c0ed847308da09c40f88021045208ac13640218e4e20043aa8723101e1c4c0208191033e075c15e80211a5909c60208fef1b5634d408880ec83b71c9c40087550e46203c3b6871300821b243668da503e209b41158229002a06440cf81d71ade0abc15e8fa31a72040c07c400380b205fc020807b0e4e20043aa87930e46203c389837104e235f47ec8da703e207640ed800b00060abc15e837b009634ec23182ee84e30164020807b0e4e20043c986cb065609c2137c05902fe010403d872710021e4c3658d971ae609bc6ca8473065e34ca137c0410d960cac2c5826f06f504260348007061a19d433486c90d9a36846ef825b1b1a107439683b708e60b446a1808f057a35ac5aa8133021110766d0825b1b1a05fc02c80410d9601ec39388010f260c446ea84731a860cbe28b808f057a118c077431186560c3e02086cb04e30dd4137c4630a2d08d61298da0800f098c365851702fe096411a826f08e611b412f8d731b36363c699811103e20af4003426f84de0ffc80a423582fe0164020807b0e4e20043c9823504de1b2c28b846302fe0164239825f1ae604d4699426f84be365211ac6cb0a2e118c020870f202908b6236852a826b023c15e80ee80d31b2c364813500d208b47ae8dd304e20cbc1888dbd061e37b411a840700b201040ca82570b1609bc3834311865e01640bf82f106210cbe03e80871f250c4636486cb1eba37b46e98407200d0bbe08180fe84e304d40348ded0d921b2c1168f5d1ba6101c02c8d9d04b636142c582ef04ba36f40bf827085df01a46ce808504a636b2138c25b1b0a1b243658f5d1ba6094c37d826f83e236b2116c069045a020c6b442678722166a119c58b17b108b609a80691bda376c1168dbd04ba36742e98233046b09846c2423380d21b2412b8dad03e22952116c13500d237b4116825b1ff63672116c13500d237b4201805902fe010403d872510221d7c6c2822d1b3a174c1788195043108b60348d85026a37b4201805902fe010426084c719f2094c6d681f104e218bc314862d1bc237a411683911ba508b6201805902fe01ec39388010eaa1e4c33886690d820dc4195858b0b461c1c1bd81db0f32065c0cc869b1ff901a67d6825500d10086010804e80d301a4119813504ce08b4042807d010e346412b8234845b04d4119806904ce))) (q (q (ReplayFast.packedGroup 6 0xaec2148fd0800f1b2c002851708c6144c1b882590cd219cc00381d30221001e1b8872d000201046ab8d491aa600842c5832b0f7a0dec6a38797032607ac3e3875903b1001633482590ce20dc42d1800100821b2c3648003000e0ecc1e78017064a3e146ab8fd5080e0ddc419879310021c9c03d807d000a3e7c68540078cd2096433883710b46000425a86750ce61cb401581d305a21204129800700b6013c2e98fd91bb6002469d404f8d961b340a6808b03a600040018d432026363415e80ef009b020c6b5402b84a600860008d208013119c64540078cd219c41b885a30012001a005c0411a8634a46c682bd1ad900266d0858b1ae5001e6b98d33057a2e7a002c083010e3592001c183030e35040e98d5480033eb412b80010006020c6af4003800a000c0008085010e008400386cb009a36c46c7825b1aea00246d2800b194a15fc015400b800202140268021010e000c0038d8f04b600240058da4809b00040418067009a096c6ad404d80023fb40438021046a000c04280070d9604c41778253146e07e41c88d9e800f1b2c3668da91b724034003402b872236ba010c2591a45002e338866904cd00261b886690ce2168c3658d7500d236c2000cfad04aa0002002c003201d000612b800100061b2c364825905da00146da8f5d1b6e094c137400585da04c46bb40018002000c36586750cd21b240bf80050012145c28982590a32002c0108f5d08e611b4168900b0056344415e8b8a8057012409a826c80431b2c28986c90e5a04246e7400b8d96144c3648371080e014439640098d961b2412c84011bda101c201817705dd00160bf80590082001412c807b0e4e20043c98737001200840c88005000205fc02c804104b201ec39388010f261cdc00480210e46203c3a487130d96144c28c851708c6141c024800b03b6149c01584731a5604340c7402b9ac2374408e818d1f46053c0a98d6f1a7e346a004c6cb0a2e118c020802b04d9001600186cb0d9a00145e282f11fd900160bf80590082000412c807b0e521fac3e2872510221e6c391880f0e26000c36586cd001240341b88219000a094c7d9400582fe0964001850f0a1a094c6cc851908c6000c02c86cb0cd21b7c00283bb07a20e3c2108d9b0b9a122c65840058d9601043388669064a00141c2804d009e166c2e282e51961002600186cb0ce219a42d182ef00d2000c36586cd201a08d2000c139001235dc000800300b20104365851704b2118c17680e902631b2c338866906e204c2004c00902730fe41fe83f704b21fca004c00108161b8c36586df0a2e144c11686cb0a2e118c12c805902fe010403d872710021e4c004872510221e6c3af873d0e46203c3d287130a2614643648d7b1baa103c1e881390796373209cc00300b204e47ff82708013010401540018006016402086cb0d92002409d80011b7a35dc6da81811eba36dc12c82ed00f61c8c392880f10221c4c3cd822f046504ee36586c907f60fdc7e1400182fe00240018059008201ec39487eb0f8a0bbc10b805902fe010403d872510221cf4391880f0e2605fc00180590082075c18782f1027600040be430f8e521fac3e2872510221e6c0bf800300b20864286851b04a63ecc6cd83bb07120f4c6c942ef8d961b345e282f104e3094c6ca426f9fe63642119cfff00cd08be36486cb1eba36dc0208005064e013c6d981f9071636fa10cc2531b39085e6c2850d0a3e35620ebc723101e1c4c020800502fb07d4027413982fe016402080050772013c6ca81eb0f7a35ba004c0030d9619c4334837104b2168c0048d7700d20bb2004c3f900b201040bf807b00820fe41b882590e4e20043c9802b0e4a20443cd873d0e46203c3d2871302fe19a433885a300061b2c364813900120f2c1e783d1064a10447e7857a8013102c36f86e30a520fe41b8800300b200242bd8fd90b160ef46c28d590c2e105209cc40b0dbe1b8c29480030d961b346f68d6b046a147c5e140098006016402086cb000a00241958373009a04e46b18189193500ae1b8837506f20c94195802b1fb2377a098c5a300d3162c652406784a63642001c00300ce020c0428d5f04ae3572033cfad04ae04c430a806700061b2c3648db500d23d747f3413180060bb412c8fac8223128423e406980ce01a4365851708c6000c02c804101d336d4239846d1a6e36ec047817d022201ec7dd80e8821310641e540679f5a0954001806900b2010412c82ed080e00843c988010e4e01ec0ba82571abd008620383710d96145c231804100420c94195802b1fb20de2015c6cb1e9d0086203830e800701a433a86690d921b3418680030106021403e80871aba0084178802b04aa0f9c6b18d611ab211cc12c82d11a5635ac15e85d316a900ae001808300fa021c68680851aba0084178825500563e7c6b2402b86e219c433486c90d9a09642d18d631ad635642e982328043094c6ad400784a63662001c00305e2001c0108067005609547e0402b8d961b2403483cf06623d746e18cf50a26146419283cb07a20ecc108850700b204bc37186c10dc21b346bd81090c2a09646d2802b07ce017c118824d1ac205bc0a98912805707c40ca80230082013c38987150e2e203c40888010ea61d743c687a703b2086410b834f06a2105c29b85f1045e137c2d3802a82131b243658f5d0766) (ReplayFast.packedGroup 6 0xadc73d47278a5e1002392c425090a105a391c6f30e011c86063810c8e3b16dc359471b819e043238bc4f902711c4e049814487770eec3e4470f82721c2633b81828e0f10c40d44705886204e2381c6f30dd91c061918257063d1bfe37786ec8dfb0aac38686388df70ef43f746f98cf205f236ec37105791b0634f8f6c8d7f137429146bd89e610c40e946b98dee14aa35bc7ab0fa6100c32e840e8ceb10c409a46738b92060a331c289042d1906144810c8c7f0da409a448181ea1a9c240463d8d4e0b2a31dc42f027518a61b181768c4f0aac196844e8c370c3c3b14619895204e22f3c36902f9179618985e38d4e03d416545e18dee177e34686ec8bb7150c08845d98dee0c7a2ebc4f50786061a2e8c4f70ba10cbe19782bc8bab1f2429045d18282064a2e6c3631ec5164e2a3801a8b131efc2c3c7ad082d160637a86ec8af710342fa83de8aef034c09a45758a8e151400d4573861e0ab22b8c431030d143626f850c8adf035410b456384f20c8a2b0c2ad04fe1df417a455f99fa1aca28fc22301d5017614480ea80af017402b851e8abb03540844527900e1f9a28fc40d07bd146e298844e8a1f1bdc376450d884e105226cc00f0391135e27a818c89ab00e403944d38e3a1e42268c68d0d12073a267c549022113360168072899702640a244c98c220fca263c09f05120512262c1cb039a0a2c0864149828a0524050818680d3154403444c3850e0a9a25ac6f5063d12c600e83db0e323ef4032447f8c060642239c5430305062e1d2812680c7062c031446d86321bb2070c0db01c202541534465893610bc0d4446181220402173c5ff032108ce173823288bf09fc179445d87b6019222dc63f0c7a1bb219acf5103990cce373832284df3d840e44003800609ba178c015001e0bc20e8cf5103a10bc604d810d03910bbe04880f885cf1d5c17882e683171c84177818a811f0cd4199867c808301043a5808e88b30af41bb8520859f03ec35382c8858f0b1c33782ce88a7032c23f44518d9a3d7a025c68709610106020804a889f1b0c2ed444d8d861762224c6c30bad0de636284cc86eb1b1426441dd8d02158209bc059026d018e02b8062808f011c1ba40ed808e0de2022c04503b9010e02180ec80cb015c0324429881a3c7a151c6850545107e3418452883b1a0c22844178d06113a179c6c705e5105636284ce88271b1426544118d8a3cba17ac6c705e9103e341844c880f1a042b144038d021572200c6810abd016e343805a87f720243fe419b9012066a1fcc8090f710fde40487d48577205c15d43e7902e1e721dec8170ec90eee40b874084db20041364235901e08d21dcc7890f050ede3c48776871f1e243b5437b8f121d1a1bbc7cf0f990dce3e787c286e31f3c3d8434f8f9e1e8a197c7cf0e890cb63fa87e8864f1fd43d043118fea1f5a138c82104e10c3e41087e285fb20843ee42fb8f8e1f82178c7eb0ef50bbe3f5874e84cf204413342ed90221e3215fc81f0db90af640e86dc8577205436e42ad90261b72155c81b0db90aa640c86dc84eb1ffc33142718ff2198a0cdc75103350036382800c84df1c0c006426d8dfe0032133c6fd001908d637c800c846701147cd408f811e010c7d8422f8d8a3ed2116c6870d7d08663448570842f1a3415541db8d9217820ecc6cd05f9075e34386b683a71a2c22d41938d96134a0c8c6c90bc9063e36584d4831b1b2c26b41878d9613420c1c6890add0606344857682ff1a242b9417d8d1215d20bbc68b08c104ee345845c82731a2c22c41358d16117a098c6c90bc5047636485e682231b242ef410d8d1a0aa2084c68d0559041634386b881df1a1c35e40eb8d9a0bea074c6cb09b1039e3468f58816f0004682408b8002340a042c0011a01020e0008cfa80fb0004683407b8c1a1bb2034c54f0035019e3fa876880b7128c34f86b680a300b402a404f8a26145421b84d6809b1ba418e402b800233ec15c8cfe804300c402a400b8126006a004c19d0399001e1c0847c800b12cc29540038fd61cca000cfad04ae348c00084b50d961b24366825900063534176814d002e00142e983cf1b6d0016033800384aa000436586c90d9a00140018f5d079e354400b814c8007001412c8001096a010436586750cd21b3401581d31f520534168814f0116024c12980030a2e118c00380090ba635f46e68d3b1a4e065423682bd003e04146ec80eb0e6a1ce440787eb0e5e1d5c05b81dd089215fc6e2838b1bb900260e98d971a66060c00440078d96145c0208d431a5236846c68dd503060af400f810508da002c6f387350e72203c3f5872f0eae02dc7cd844903f23e0c6e5400384a61b2c366814d0126022c0e98001096a0104001800700123ecc6be8d3b1a4e065415e810516ae039c10a873914fa1fac13a8757174a185c0ee40098d961b340a680930116074c00084b50082017420185d31ae634946998105057a039c39c87eb0e5201ec0418d5a800f000400186cb0d9a0534049808b03a601046d08ded0016016c20087390fd61ca4026807a800b096400080410d961b24002851708c6001c1d983cb079e0f4400b832506623e146a78d571a923f54011840706f61e3c3c88797101e20443e3878b0dfa1d641a8834f04a6000425a85ed0a6233c402086c11f6e352c0ca8fc71fc600340fc81eb057e)) (q (ReplayFast.packedGroup 6 0x50c0c94d4b8d3e352a6b0c5ef1ac136de36e841e9b6b1a8c2cc4db3866e0f226d8c427084a31ba4b7c48712dd36be36185310bda36b67aa84009b570cf41e74da989fe0f9409c843308620f3a6d3c3a103053696793813903a60cc46d1c0c10035149e3a985271ae5368625681389b3f0b5c17089e09b3b0b5c17089de9b37222c16e8ae8801704e40e98331001515de27f836b0aed366616b8b969b2f13fc1af81a9026a12b406c4d958d3e3d7423b8439079d175633285d49a971bcc6a54d9385ca222a6c8c7f31685363e00981ce9b1b233416a8b889b171c0c6754d858872006a28dc5ed0a35360607a84789aff04bc2864d7d81461cd22c0c6890b0135ee1828af49af31a8c23b4d278d3e11da327c41d0c4f0dc43ec444f8c4e1934327844f0ffa1052313c2ad0c4e1eec6934d778d4a0b2214fc29f0f7d35d61708a549ae716b43f94d6f8cee19ac23b4d6d86c21e8a6b5c343030535a61658d678132051a6b2c661082d356e6ad84169ac70c244cd429f8f5a0a7c20b4bc18b7e2f026b0c5370c4d357e2df87b88e2314243884d5d8b96060a6adc0b1015a211a6acc01b052e355e21d867c8dff109c2868f69081d1a1e34386fe832b0654095485d85c60b8442e47038d0e1c0a6a9c14102dd354613e87a09a9f185c6304d4d8d661a4c5914d4b89063db26a4c997016231a26a3c67f0d062c526a2c5410b820862323c2790c8d189e36186269a8717ac66b4d41900a1aca69ec0b1132534ee16b82e305c2213269cc127073a048a69bc3710de122be24588ae9a6b1b0c2f68d348ac30c042b04d358a62189a2b0c6c70ac134ce67385f319a534c612e831a9a5b1a545744d2b892212145904d258d862d220b2c4ed02c90f8e27783e29a0317b46804161860a05823c4c4df0f111f5e27a87d68fdb1a2c3f6445d8102117202bc5f500ad12c604084b08c3313e430c4cf589ee34923e3c4f319e91c6628187188ac71bd42b1474f8bda1d3a3a9c5eb0f8d1c962d387528de31394392404b8de2012a2edc6010bb534a61e583c908620cc409a4d278cba1052692c141031d348e03a8d2180260f2268fc67b05fd347620685209a3706e411d4cf5828233d268cc2ab064e0f7a68bc28f0591345613483229a27126c09c4d11827219b40eb4479894a11e2686c5ab036a17ec3934d0b833a0792683c5430c020862682c67b0599065607f8461025901160ca80449a0700ec06f4d0186921d3a67fccff1a0217d42f98c1a9a0333fc66885f9185133fe2f585ef0bda307267ecaa10bee318a67dc309061629b2083c1171c16041c701469789f2074a08cc6970d263392089c117022604646fe4cf9805e024408f80da99ef067c0e64cf58862064a0b0c4e302c133ce2a6801a99e3227444582d711dd191e37a864699df180c2a783c10221326e244848d091e31425f1c5f908052f6e281817297b3137c213840e80ff0574031c07f00c52f0e0c1867702692f062a0818296ab38f41ec8dfa8333137c3c341978332065c13849cb8a6217b420049c38a820862489c6770cd611f240bc8171c55168637a87f48b3b1684335859c8c7f10bc27f863e907b0f0c08847198c2201bc1fa47158e2a38046f881531bfd1c5638a8df502ae383a38ac15d02a237ca269c1b90bf6101a176c6070305008e011871906a20bb438a406589a60192419c69f0f652086212840e83cf079c0f58e30903f081c766481d821637f240dce05020e380208bc11b022e043c731471189ca1c4240cc6a10f65205e0f38e32902b183c0e188138df20a9a408c5410b3d1c4621288110e220ca2408c0ad0e49203e19883c690130cfc33e480186de00ec0be47ff8126053208ec211076604723fec32d0f811fe6432806110790596030830b02c91fd636686ec8fe71a4435947ed885e1fae353867c8fd30e141d647e3895606a23f0c531080514a627e85288fbb1b9c19044478cba111c0ee43e386160f8a3ebc3c307e51e8e2a087a28fab0d3c3ec43e38bfa0184155832707c51f3e35384768f9b0a3406182168f8f185c29b84488f8b1844037824c8f870d5c1b3801a82cb05947b5841c8f7b028c08447b98d3a1ece37981048f631bcc2578f6c8f4f196420b47a59d1a0ad474047a38b82060a3d0c6990a6e3ce23cec79d1c9e0f4c725479d87ae0f64748479b9d120ae476b47498de60c7a360c7490a45128e25186c084eb09d43ccc371081d1e5e1da8f2087e3140c1f84793895a074a3c8c679054d1e3e18887728f1b14c4200478989261e1e21384168f0b0edc3d94781865a1e022b9c57308991d8636383030ec11e0e374831e8ef717d415e46bb8d76105a3bbc70d0555161e2c382a88edf1b74207476d8cfe1acc402876b8fa60aec32b84008ed31a7c2538f6e8ecb00e403a47618be20854156877d05e506ae37286df052a19f40d582fe8ebf3c8424585090ebb19943e485228eb3070406581088eaf090403a47558eaa38cc0fa8ece8eab08240f782071c551d4e2f987268ea30df400d474f8a6207723a5c6350e1a202a3a4c37705791d1e30181da8e8b027c0a64741807e006a39ec54b0e771a9433e47398132040239bc313051e03aa39ac50300de05ca399c7330e6a272c2da8b3c8e6b16e42d989c28e672d2c4e485b716751cbe25b822c8e5b2bd41838a888e571b6c2428f748e53) (ReplayFast.packedGroup 6 0x1eb46ca87690906356a240cf5d06f60ecc6d58480959b2b34673c4f71bea348a566cacd0796301e34486cd0c1a140c60386ec9853339c2fb8ace9197232c6744c078de633aa566cde10242330c6748dab07663f3c7ae88cb09031ec434282d705c632ac5d088e909023f2a3d8c4e509ba310a309c0611a1d058e0dc8f568243330c6f081211586184c3e3837b09e610c40c9812f07661ec40b148db8d4a379a090c3630c2613cc218812102721f8e2558cea8f63184c21887e30243378430987c706f613cc2188193025e0ecc3d88ac3198604841af8163923a30b40b1899482432b0c1bd81350272120c566812109d20b8c46d8cd515a223a40dc876d093e1a4c64848db8b6612b446d412185ae0b8c49f812110892b3617184ad11c91ec61b186130f8e13cc6dc87b1180d2a465488c290bfa2b32603c4f3086204d46d08d2101b1255e189831e923b13a42738956919717dc56847b189e610c41b4813505c6365c06688e88c27378436683b31eba38046ae87b1079a0cf43098cc3180e33ac693891d19562b0c465491d86120c1c381850112392e1e26e88cb8d0a3f2a3d8cde11c02357466187b10fc71f8c67547b19bc22b0c1d9866d1f9232a470187b1170e0b544654fc9885e1a1426e8fcf1f953f1e3df83f9065135766ae836906620f326aecf5d0766330c6ae83cd067a301c65586851f8e2a447e48fcf860e2b42548c5f50bee2a427e4c6c51f9d3f1e3428c29159a339c18385fd1a4e3f2a6aeccc31956357427f8fc702723f247ea85f7060e3f4a7eac4ab159d3f4e3628f5d0d0a0ecc7e7c2ad0f763c846758d2719213f262558ce69f870fe43df4d5d89fe183434584dd12ee32a47448d5d02723f1435a81829abb19dc6ae4e019c020cc41af83cc9f1704bc6e24e019bc23f0c7c583b305ae0b8c7e48e0107962b0c34284ff026a3f3c1848307123a03244394fcf9fa632aa700c2d705c638047e4c4db1f9d2b0e7e485f70be62b0a7e9c6c5057a0dcc790846519213806342866d0cf610bc7e983071c0229da7e9c3b319561d0c7e54fcf89ba25dc5c388cb0e6e0c4c064825b026a19b468b4fcb8d8a0af41b98f2119213f2666885fb15993e2e1e5860d09fe0da47e381351f8a20040be8f8b079d3f1e21983ce9f8b0cfc1e74fc3879613fc1af83cf067a04d409c82d705c62e3c46981218e6e0c4c0908fc184b60b1a700c73706263802603c4e709ba301a4bbc4e909ba25da3eac0c902ed1d0e56885fb19a90dee18483071239058e3428ad119aa01840dc8163014604d41a183e10faa0c9c32b82aa82c71a140b1874306f610b415f865b05453db618381b91ed9349e24e8d269f7f09543224fbd9f7a138426e8c169f7b327c2738c0a9f7710b432f82a29f6f0c1c56b4fb5860e24827d9cddd01d53ec613e8ba69f5b1a942a6867c92f725ec64f84e3130925ee26e84e912f53eae57e84e116493ea659684dd16713e9e27f857700360cc41fa8fa382ce04d2495c92b125a138c592492b89ba13a44954f9f85c621327cdc2e3112d3e167c284dd09ce30327cbc2d71f2b0b844ee4f938d16182427f85a09f0b30642708ca08abf19fc2af4f6d8552077621683f705463db40ee4f8385ae23d27bac2d716c916f630385410b7a060a613c691184d3dbe351867c9edb0d0c05181349ed33da44ad84e713093da627784e9182d25567b484e709d225527b4cc0f09de25fa7afcf5f183213bc4c34f5f89ce13a44ae4f599eb22bf4277892c9eb3139c27489269eab13cc218803f007604d27a7c2d314313d063428c5b1c162a9a5b4cb6909ba2daa54dca9b09ba2a72323c60b0c8d25864b084dd09c6258a4b0cc3f09d2258276bc48b1dad3cf62fd82ba8fc31f843ccc7990fb13cbe2138f1f884a31ca4b9c4ed12e53b5e2848f210f7e0fe41fd82b308d5301626f84eb1809220e16e88829aa32d946a88c269d230b5c5cc45578aae3ce2746c5f906921dba4b9c4df09ca25ca744c6cd1e813a06097821105fd0a6e15e8f3906e20a6c20b4e7b884e1dba53ac2d714e9398e16b8a7c9c9f04bc0b64e0b860e382a725c12f08a138f614d8f389c67137c2728b249807137c27584e5180538c626f84e519411dc66558cd515a2372436287709c1f0b844d94d7f9afe3712705c1b91b5d146e108851a9c0b19841514dbf9b7e1f626bcc4831af1380e147873706261a84700c25b059137fe0db89b29bfb139449e4b3189222cc22c9c18104320db42c94dfb8b6e287a6fac4f51be705040c98df18cf611426f6c67908a137a635282cc8edf1a0c3b7427784ee19126f3c737062637723b8c5fb0ee1378e6b282a29bc31bd413b8322938b0b6c4e24ddf8d460e0423b4ddd84b6345a6edc2110e6d376620d86438b86190a3eac3e10faa07726ebc2d716ed37561fb84010b4a1eca6e9c03700f1374633787b290130cf44044dcf83aa396a6e6c487092231da6e1c5ed1b85354e2f885ef14bd348e6918d529b970c1c16b89109b932b445d081b91b8f09f41514dc5851e0c4c0ec4c1b983617ec2fc8a9098372b0c2fe8c1a9b8717c42f78a8e84773ccc11d49538b9208624a8c9531b86254427389629b8713a42778bea92a713ac27284ed12a537064b584ef17e91fce2d487f2849b092c126803700e536fe1b8841e9b7b15042de82189b771f0c0c14db9887e)))) (q (q (ReplayFast.packedGroup 6 0x486280812108621f1c0a0818d0a2a344c1b484bd86620f22257c2d70ee112762888501093a337a090c363024112761b7835d0a2210bc2808f4d093a074c060801b08b71a2436682950a8e19f2090c1210a2210bc2808d12844b12ac2e58d108243048411283cd07be0da422d43df87be17bc2f88a9687bf2b442fe8c2c879b232c2f885eb15a9089625e836307be08947c283cd196212bc4678e0305aa2e2a257c501095d0f363428501079a120c09c8177085e0324069863f0d6a0c1c556848d10f11ad62418139085e19dc21186c5055a1eec55986b5192e3cc4793812f1ec2172c0bf4ab38a12123479f88ac8c7f324424688e8879b14041e6863f060e2b4456b8ad5152e337c20683b517362ab231fc3cd0d8a1a1428082ab057a0cb41bb863f0eea1ad41da8ab319be32543a98d5f19152ace6768c970ea63d4c67288ef11b60b545d347758d8a0ab43dd82a907f214042848f21085608bc1da812f1b8a05b45b280c9065222b235acc3119be300231fcceb19d230b466f840d1922142429043cd8d8a1a1428086cd0c0e35741e68c3119d60ab41da87bb1e42325c260c42f1a2508961ef812105321404366860d07e61ad411283cd860e1c0c56b422589ba1b14306850107e601b434286cd057e0af41db8377079a14243818c970982089431f85e7174e028c0d78dc68d6b01b43ea860d0a021ad465843df86c62acc6398b870eea3e141ef830715aa2adc54b840d076a2e6c5568f53194f0b8c43c4b9b8a12175479043df98e61b0c34282a9100e0f7c6578d73194a236c49f43df8d86329c6bc83b51a4e1a1415583270d560a642808b9b081a0f7c02f8173019235fe1718cf09af330047a982e31159329e3618685055a1eec284822f08563cfc09782d71b8a2d923bac1210a0218341f9806d0eea0c1c1128e628eeb1834090850107e62e1c6bc806d15661b0c342829905520af44038377079a1dd42848ca68eeb01b43068c730d561b3426082250bce060c5cd85a51ae6157c34a87749af301b426e8ca7844a24fa639c5010906122c24b813902ee10bc06488c895670d8c5e0885c95232a442f785f10bd62a4a466c8cd1ea631ca558cab1194e17c45594ab18bd617dc5584c29985217c42f58ad29aeb35d42f785f1152935d656785fd185535967a98d8c9a2f0b5446646b589821ad42f3816704dd0f36280860d1ece0fcc2058521090604e41e681769783140406484ad02ed16fe6e28737025e096c1178d170d4e1a94643445b8c0e140434486cd1ece0fcc22d81830cee19e47d18450897b0d8c6618ac10be20c1c3618ca102421a1428086cd1ab633246ae8cc7097a3e1460c82ab076a0cb43a98cbd0b7e1a745e086e7020912f636685011aba331c6618ac10be21b0c30687d51ece0fcc5e086b50816189465e81670c2e12f26aec6070d0d356e1708a409a970c4c68b44c18a0219dc2a385451b4604d225ec4bd05561c3431985a5097f37b40c142258a02371439b8167026a089479344bd897a3c3c25f8e9c897b12f42608ea08d6b05dc09a86b50e11349e6e28737025e08442274d238dce0c7a690c73706263466129831a99bf10bc24e8138970f140434486070b4116f61b185bc8243144c14c812096fb18346b647d58d12183474441218f8e1f5409087c715ae002c73141218f8e04843eac3cb0a021a24366860d06d23f1437681830d6a36a409c817707ea0f360b38df0824304841e687d50be20c1c3e386c30d0a0ecc5c382ab057e0ab419683b70f76337c7908b7c99bf1f1c6f083b317361d4c1e586cd0c1a0da47e2817d035e1dd413e82a305ae028c31f8c968eeb1a245c18b9f085e1a8c2bb877497372e946768c9505ba3d4c4764b8789ba2df6658893f85ae2e2a3eac7c700150f363e385010d9a1f54381860d079a006400984ab1b49241e5c284e116b51f563e3800b19921e7e16b8b928eeb3d440e4477185c62252005c3cb06d218342808dc50e6e04f411283cf00260cf419f800b1b4e3e9a330c28f1f6512be25787d482430484568448186260dee39b86a71bb904866f0812109021e7c6338cc309ca0dec56186850ee233a466a81b90cc20aa432b865b132a02c415187730eea0c441b8872508021bc466f85a50b66324435187b319d51986272837b085a0fdc3d68725170e241c05882a30de2198413e8b7d082e2e6c21b83811af1241e49f82d3120d2e1e3d6842d09ca0dec7018995016233ac15184911ac91dc66f0812109021e7c6338cc309ca0dec56186850766265456680b1055a32ac3b887bb1afd2b363628caa8f3f04846618c67170e1e7c19e85d11f9e12045668cd5069230b25c3cfcf0a0637cc1d98de1024212045618cc318ce13943428cd519561b1415482ad085a1eec286812f1b8a3724051816c8b8b17143dc4acd9bc212045618cab09ca0ecc3d38b87090612446ca8cea923b1eb43f847a78d8a39ea3cfc3cd09ee348a240cacd06f604843428de10766330c2408a91123a319c67487a715a226546758c2d0162343c3cf83270f5a0aac37886591922352c20b4d0f881a01841ef47a7923a0dec34283b309222b444ca8c2d0162103403083df0f3e0c9c3d687a7055525de0308d188903120427a860d0d9a35d46c544819bc22b3409088cb19860dec2408c6719d632ac4bb868507661b1421382a91f96) (q (ReplayFast.packedGroup 6 0xab43dd805b0f4e0ed47908a2d05a62e0a3d3cb8b05a628da3d0c00b053209bc37987d517d212fc37987d5185a1bcc3ea87b9159a20641ef87a1060e2a5a3d0cbf7181a1a142138d508f170ddc3fb473f8906016c25b873f0f16109c20b80ad118623942848d1c8f172dc461b88b508561424194473f97e22d7c5fd871111551bbe1178c01187e30f2339cbf7188e318463583b50ea517961b3817e8b8f09bc7018b9305a62902285c4eb182912fe2e5826e88f31bbc2e384510cde0412227c61719790d462e5860d06c212fa1a5c36107d50d1627384e515ed09be02c826f028213dc0b6816f006a01d2175c6c319d50a7e1e4818c816b050427b8ce7031d016602c80b516590a1616d89be85070e0430a8db4816b01645a7826f00b2002c6a38b390f8e2fa45a4829f092202d458283b5169a10345cd8b230a4e2d0c0cbc3810d4615042e081b10b3d02d62488427029e181c2e486f512ae0bac1da882910562ba411a8695025e369c37f87bf06860d2c1a287ad032e000e16e8417050a0a0c00180b485d7371c56c429f80162c5a136c6070ce508d62e4860708a212fc14a82970f85084e3518c02832f12fc0c1812f0a5a1ed4798405984de01640cb8cb08363098c6da41979f6e002c5f48ad5032e08d46758483084e1a146ba82bd06e633242428c43025e06c46188f3f1f62141c64b8213174d06c656a8d75057a0dcc621812f051e0bfc1088c31084e0ed479f8d610a0e06c464b4235832e002c5f4868515aa35d415e8371084e105c056837319d63324621812f08a209ec1478c31076a3cfc7908507192e2e9c47784a504271e840d8cd1f19c9065e0058c6c80b30164690893e80b3002c1378be9089e2aec0cb8058833708d43c58350832f0c1c73183070922109c6e2812f15a22a5c14f8f3080b32aec0058be900b104de2a0817e80b3124421386c50d0a053c175847914ee0af415682a905ae1e9c7ba837106e60d2c1a28417015a02a42f2812f00b2114413d889d14fa20b45d083b51e7e3c84283850b170604dc252873f1a3e09b457c81b10a7e084c0cb819a8bcb109c7988ba088f312442f283df051e109c3628685057a1e9c1b88373082e028c0568451025e1434208822f1e6223a41ec83d30a0e324407a84a508f20494029839300ea397a2f2c3df051e124421386c50d0a0af41b88373082e02b4228812f045e22b42f28c009b930e046da4abb95760c1c5604d1f9bda17041c086a30b3e11dc12d8d1e95771e7c0058be90d8a1a1455d82bd06e6330c2138dc5025e3cc460c4dbd8c0e36f26a9c6070301300e1c0859e889f002c6eb800b1aa62fa455383071b8a04bc6ed844e97d3300c5f44dc785b626e26c6c3270f5d29de16b8d8d0bfa17bc53b4d8d96be17c45394d539aa617f42f78aa09aa72fc42f88a8a94d3354c6c68a689b4f143458283b51691104621384109887143461883b519d530fe2138f308643094c190444f98862fdc6238c67076a113a5f4cc3f09ce13745f44c3f97d6138461f4cfd8caa1dba39dc6890a821cea566c6c315992aee55d85ef0be22a3255dcc130bfa2aea551ccfd0bd617c45514c438d8a1b0c6214b6f8bee157a465c6950d222dba137c8cb1bda140c306836102fa09bc036803b02e1232e0a08da70a061834009806d06da232a6d3cda3062a0d846d34db998a6125c45d4dab84d608e26d3c60d02fa3fac0e4829501d534b669686b29b47151c2a28d5e9b430b5c4ec4d9585c2364616b89e4993f139426f8c9e82271a445a141078226041a37fc4df0dfd337e63980ea964f13746224b1982da1ce4093486585ae219257cc6950d222e7a571c31301f60b1a005c36300151f2e595848b163108962848b9b0a420ed43e583f90449271e11785090ba9089658f888515c608942158328910314dc30b844c8f8f1b143618b26893b1a543498ada844b2c9c2848b1e8017140400584310f8e04e424d85148017002c144812181aa0432005c00b0a02048424181390cee172c11286e703050486005850102421694255822502721b9c3844121824214040058cdf16721e5c24e84ab0b963c6a3cbcb2d03571424591400b8a0213040908d95001606ac06a80c9169e22045a68ab30f2d22064e38881091e2c6a3cbcb4f16723534402866516922cb4582879716452ace2dc89cc938f125c245887c882b0b6c57241ab8a0204d433d816d025e04340908d950a0205dc09a8423001606ac59c8b4f1b16120c6a684150b72271c4df89b9156626f220acf2505ca27220d5c8050cca06ac5928afd1e622cca0d5c8050cca2d24596822f1e622be20b3c5b90b622d02005c5010c1a105400581830cf215146c8400b8faa140420a8da102722df406a80d30c1a0e841f583f500163f140b386a90bce06ac0e44da18c1a140433d84331b2311440b388ca882b1834090850102ee04d424184230cee19ec219843516fa179c0c184510b4a0e8409783eb07663d0c5a78fa91b22201459686650829365e39c81229b2b140430385c9030619dc2a38545026a0304069801a9b1b17f45804d8b89ce137457d4d7998e607626afcc730036349e09e84509a232ad41178aaa98e70a5414b801a970f151c0d64ab3881a2aca56ac6c50d8632a2559c3b51735232e1e783f28ee31a4c34a8b788d6b1b0c5c2890716b618fe15687bb1e61) (ReplayFast.packedGroup 6 0x12041638d4b0f2e2c8c071868f08250d362d985b7068f378452c4003986e2b3424884e50cfe053c2988b690e86382c596882910562ba469684270d2a201440187e104e21eac1a3834d000530de5d082d716912da67318a6e960319fc70581b5093a2c223a1c5b71b2227320b4c00b08f21e245af822502d111e62f6874282d32fa4390816917420b74474416997d21c84248847916d2039c0d7878d16121f6434a837102d2227223ccbe90d1a12442d985b7186e11e45068b0114b130de3908b69919e0b745c5478996be002c63385d50f6a1e2458b8f4105ae16a45bb88db18c11e265508c670e422fa445d8b77092e1a546fd878916112d7e3e0800b19b61f0466487c115ae2d7c5b487c1159e30da61fc6091bb130de272868105d62d3c18381b9057e0e3c61b8ba70e6e0c4c108831b04d208e261bc2d314b5306e1c083a6980f1a9c7bf4c038f8233225f4c2890e42349c5a24bc1869236fc6804b69862a346402e4acf8bf617b45674b5f8f8231b25a2c7370626096c33086a715c52c0637a8b0096671eec2084b1f8b5216dc51c4ad58b6e2c223eacad50d021f542988acf19522c46183874a8fab1f541838d11162229ea3eac2a9057a1f541b9822f17112c463ea87be954317ec2f68aa096131acc79b878c917b125424388bc9603182474444bf8856142420683b5097d1f1e28484128a1b06e43e344138a1a104a56cc00b19712b0e1698a3a94ef0e042ce49c79c62314a442ce811a69206650184e1145d1ff60368bda8ddf13dc0a083bf0dde31ca227c44f198d1fde61e8b7708561f5613e869b07f51ed627284dd188d1b565648307167d0ace36a86d116462ba4215822f0d360acc3da47c79bfe29ba343c5030d0d1f0637987b1862a0c7a3d0cfcf1691129e25380ee8ebb1374246875d1e411e260d782a68f0f2b0c2f585f10bda2b123a5cf3b045d1cbe2728b688e23139454d46878c121a1a385c5310899174628a85d08ddf031403681708ce7139426e8c408c4f139426e8b088bab0504228458d8a6e1a6430b81d50b19146e1af8bc08a1b3f0c23544498ffa1122220c019088111e61da834917b21bfc3d7812f065a146c17f43df8d02382a1e6cdc318350d4601083aa85071a046d7426f8c4e101a06ec51308f502d60b6816f006a037202cc183007e0722005c05902820a0c13783510506016400580b504de05046f684f70d121b3428a869f0ed210dc33e818d052e11e2141c059044b05043d0405b87663e2202cc22500b61aac02c828914ed089602d86ab00b2300c141805b0d560164144800b0e420f7c3068d6d044a2ac46238ab7195e329451b84910b5a185c135874b1ae5089614487210c1a35b41e68225154e31ac50f88bb18c216e413584971ae6185c3a54225879a137414487210c1a35b41b0842709220894286887911c6218c2d6861704d61e9c3f886348a1b124421384dd0c1a140c144850d07d6102c2ea85ad0c2e1e9c3f886328a1b12441d985270ba9089621384dd05121c446d1822502fa1efc22881bf025e357c117850d192a0ecc31bc43906fa0d02141c05b0d56016414182890e420f7e52a82e511d10a0e02d86ab00b20a2434482830c0e11443e385a08507016c355805905122b640058be900b61aac02c828910320a2439082350506283417288ac8507124414486cd076a10342938b9b16be0a0c1ef45d585ca29421efc68911921fdc471428385ca0a2434486cd145a1fdc528423594b20b94476422589221e9a082c2890e41016e1ef810500b62ccc6608f7311a628ec70182d9171d016e0828c07020a33ac65585cb07be016c11a8b4880b7172c00587b107be0a0c5808b11168a10343798e030e5e016c4428b1f09260892141c5cb00161ec41448f7318ce30b467488e9081a124c379805b1922114409789c6820b041465883df165a3dcc51b88cf1c060b645c54105820a33241ef8b391ee6290446c8e0305b22e4a082c00b020a1f54379805918da0a2439087d50de61bd4614860d1ada2b5c52d88ef19ca33b413585af0c2e18d43f787ab02d10416005810518da041402c82890e421c446ba8c3115ae296c4778da3092617541418c0319d90a0e38683b509ba10341358b9b192e0a0c2d286388bab1f047258c4285070cb438687530c6e0a0c67244bf89ba17541ba4169897e1e22082c3df0016172c3798e030e5e016c0828797162e109c5828b2315d2222c1da870a820b1bcc26e86cd05120414086822d0d3a11440518483025e05a46ae86ef0f7e1f043d6832d0f0e19ca601c5c904692d7e14487111b4508d614487111b46181c11a826d043204f47ed4ad9946e0b9439088ce957709ac31a4a7794820b9439088d8905b10e433e4819943e0b9439088ba8fef1a8c333867c8f8f05a408647a78f5a12fc20b47a18512114239fc7bb08251c4606885c7838e085a25fc0a302190f7e14c826f097e0f7c0a08dd108a111e61e4801301ba05b21efc3df060e002c14c826f0de612fc2e3805b0e5e11e4553470b9f8e3c8223cc819156e2ab453e871110f10f7e005829904de1bcc3ea8be9097e171c3d083df0f4e11e4566868505521eb415d87c9055a1c2c37987d5103232ac39f822c8f4f04bc3428acd055a1eec379805b195608bc64847a1959a1e84005829904de1bcc3ea8be9097e20642e386850bde))) (q (q (ReplayFast.packedGroup 6 0x104c6938d4b0cda14040ee8ae28243048400580b500060fea090c12108250d36245834c8827000c005841309ca316a209c413090212ba2bbc5771f362b7a2bbc2d71105104e05a867f0006002c20984af17d2371409786c31592321465186d50be21d2a257c003001602d41fd800b000602d4390849d97320b7446f44138016000c05a81411b8a08941fdce91167d0d3624b88be85671a4c6424171891630d205ac00b00061f0466d400382e2000c3e080b51991000e05a8003051e1e7a0b8c0b500060a2459c40b5800602d40b882b3051e3672159c0b50f8233aa0eec0c90f2505c600180b505122d2205ac003051e09ec33d8171056602d41a683fb03ba3d4c20943fb869a02d40b88003051e09ec73185310bda1b0c340830705ae1cbc70586ad127e3ce42138b7687d32ba4071c2db139902d6159817100060a3c13d867b028213dc0c680b501c6028c1f48f5309ee104c0dc830705461dcc188874f0686344a1f4c28f05123d4c6cd40b5800605c41a6814109ee17b4361828f05120a5c05a816d0146398c0a084f70cf60634147827b0d0206e418382d705460edc15f84e509ce1bbc5ac434d80060a3c1448ae9000605c416d828913990ca62728b16856705c4001828f051209ec33d85d105660ca45b481dd8a0214c42f686c303ba137449f43298566000c33d85d102e20a3c13d8e630a6217b43618681060e24fc26e8e0b05521ab479c84270fed0ace001828914de000c144867b0ba20ca414781710a621b0c13d86810f820d34280849d164610ac6cd83fb01921efc159434d893a1f2c46d89be8653000c0b8828f05121f044158a6f093a236c4e6429589162ab20eec6811ed905c6194829502e22d7c001828f04f619ec3e08ad70a0214c42f686c30d0206e418381dd055213746b2432980060a243e08b4e852b05c45af850100060a5433d8141031a038c0698501093636920b8cb5f0a0214c43618003051e09ec33d86810f8217441a68a7b15562ad434d850908561fec1fd87b70f7e0ca4688817110ed0d363e08681000609ec144828f0d8614c45af867b0ba20d3428085ed052e0a540dc830703ba0aa428084dd1f7a2e242bb801b06b204d40648d16869b14045738b210d362cac284842b0ff60fec3db87bf065208bc4448171825e03240b640e38a0204d40b883e91a51000e0018cc30baa12041a685d51ea61e8400184af01c517560018ac100160d3434585010e861e8407180030baa1ad439b825b1a4e352c352866d04220c4c3b88ae3019204d40b9831b00721d5a3b8c1b90a623e4c227844d0fce0fdc3c682e30b661e2235aca750d0206e418382d716f22e1421587710b662e447c98b5b120e1ad41da88848ee31dc42808b09095e120c0648b188f43000c601463f8d86138431f47899bc2146c46a47758a9633ca1a6c00319861dd45af80e300061a0456089c7069a382a3bacb5f000605046e2879f01c51b062438c7c8cc33eb400d446b85b60b9444a428590b20b744ec41ab891e2362071c0e300062ce439088d917d20b745c940e380061f0459b812116bd000e23587d501c6125c24581ab050a13740018661155a3d4c43c46618d021e8225dc0a31005038e071846b83560a143ea800b000611ac7a9885c88d71404345874315a213743628681060e0b5c15e8373192208bc7c58ba088270b8c43240e383561f543c487c10006038c7a982e3090233c2071c0030a0206ac14284dd0faa1e2423580c902da04bc25d8aad0a1210ac3498b6908260c4c39b80e31f8112ee2f684dd0d8a1a041838e0b057a16dc1b9822f145911ae00181ab050a1f5465385ed09ba1a041838e0b0b6e16cc51684dd0d8a0aa41fc850908561a4c3ba846b0d823e4c08588ec83571f540d584970f12000c25d8f53111512ee2458b2283571e240d58b488567393c11741ab83561e2453741ab850a1f543c4800314ee1404064816d025e3d4c26e84bb03560c4c39b866104b61e5c591868f058e10ac0718412835714c426e86c50d02127443f81ab05663e4c4dc89bd076a10ac76b89b48567127429885ed09ba1b145918b4d0856104c2d982b30abd2b7642589b494ef349c5a28a7695ab364c4e64a778f12366c3ea48db8bda06d456a48cd85b62722425c2dd109521fe2f685b716011e863588e0a850b1e8424087d50f121e8414285d5127d0a162ea828509022b72142c5d505091e8600187a10faa21fc2458c7490ff1e243ea80030f42002c34585010e862cb455b8cab18ea06e43498b0905ae16a45c588db194920ae2458d2b160d20a6245849115311fce28d887e8fab1e243e08b5f0faa12047a98ba711de0b545a747d58fe61f0456787890faa371409784dd0d8a1a0464b8b4f16222b5a3eac7f30f821e242288b4f025e325c26e84bb159e10ac3ea4803868605da3f9cb5f0f821e243f985d51656200c2408b889007118c16a88cc8fe71f045af87a119611f1e28d8fbc8f4310c42e847898242000a3a1c5e90b421e1a2dfc5ed161111e616e885282d3170c53b400396be19fc005878909ca124423c81690baa2b3400183130e8632ac3d082bb055a20143dd87f30b7d1d0e0018dc5025e1cdc12d8313092213943a18ab7084e12041638d4b155a038c34787c68fc3383c537474380063714097873704b60c4c24884e50cfe0d347058b2d084e) (ReplayFast.packedGroup 6 0x1394452481d902e206c6f88e149037205c0ff820503da38820f9c1f31c2519162ff8aab0c3e191208bc117103a206a1c3c387030538061b08dda9adb0d846b64525881a14926ffc425090e105a384c3630e1218626fdc363098137d627c84a90c5137ce2f8820904711d8e1a184c088930ed42f7844906e91b7637886830db912de33786790b310c3e11c8215061e1d8a077c4b70d4203ba6f8c1f9041608147554ded82ae394a6eece1f0ba638b22c9c60d0b25376e30681829bb302f4079849f0251375e36185ef09de0aea26bc017087a051426b496b92d613944c2496589d213944b24d798036050c6bc4dd18446371e039824e9b6b039c320803b1b69086e10d80ea9b8709cc19148a589ce2292040c2230e6d01967d08402808f020402383d700c936fe016812c8f1b1e3446c42d18d4a0b4217ac27f042a0bd26dac223044e07326d7c2631f7d369e1d984ce9b4b06d44e54d418e26135a11cc30304711ade35b8d409b4700d403c4d9d85160a9a6cbc60f0386270a6c9c4ff06d204e2415c82b003533d61e18cf4902f364c40b8e1a9b27364c0f881eb1d6d364e75881fd1d9d36462178d8d8d4e03d423e4d8b8d161b2c27986ec805b00b403a49738a9225ca6b6c60d030135962808134999b05740a88e508f3f19b43cf4ccb9996082410181f71d55332e66581e903f63b3a665ceb703de3ac2527c4ff02ed15fe2bf8ee11e0a162c788457f8afe3b7c2be8ee28aff160c2bf8f06949b391473281531ccd169e5268ccd148e295c2d38a4e949b332c5268a450b5a290a526c5a90b662932665c5b10b6e16e46654ccd9aca335c2d78ccc9acb16ac2da8ce096972e8c1698b4a9ac316dc48442f98f1203620a4c2f902911a5e2548696903b045408b881c992b0ae464a4d5f8062073c0e4860f0305026604c80fa9abb00bc7ad4d5b866e0e126abc1cb00121026143803b02190ff620483fd0a41331e3008cc69aa30f0c26b4d47812203f2190c3150642017269ac6a30702168a696c0f502551afe28486be9a571fec00d80bb0219349e14388d09a3f16cc2f98d1d8d021db432986511b59345e06784ad02751ad606a8f7a8ba31ad42e8473d8d1a1cf2689c6c90c061c0a688c66f054d0c7618b831c9a030c347f84cf389fe0fd2678c5490b35339e1e2818698c30c1415d4a0785ae2772196c53106220cb4630840087ff13ac24284291b1a2082195c5f5140d011e1ff832b008d331e2a181da995f0d8c30787a29953139c68e4ca7826608ba0eec50103b932962798192992b0adc7694c8b86c609b263bc2b7056a39f2639c4ed083d30de2568c3698e3109435dc6bb0d65318638581af0422092a622c60b0dea09e43224c43896e3de261bc3630e0930d61b187a295b33dec0e7475f89ba1d7a4b9c5ff15b11dc603787708e1717b438545298dee14a24b0c97312c1179e30685e68faf180c3eb405789ce015a3a7c4f70e9d2d163078b448e0b13cc38243ef8dee1c021f6c3ef0dd60fb260dc6811e791dae340876a8e9716b43a540ab89c6109c05584171ed60582601c27304a121ee43d82e305ca26ea43dc87b05c2214a5f4c0f7059920ae3f3882a978b03c41664b899b163eaa5c2c54506ba060a5b4cd9702d52d7e33c866b05952d1e352859e886b10c421a814c968b151c0de82189657151c4a94b25803604f46bc443988720d02416c6a710591d0e08c874296432c2c5ec8b2490bb071c42e419d83920674603473d850e1cf211cc21504712c6636386c317bd2c4626e8b9a96031b143638bc495c70d74219813495b318740ed4ad595aa31442738bf495ab13942758c1692a7181c4a947c18f82314c2758c18956b139450f4aad8d961f9c3f5474f827e1d3a3f5c4370fd52aae129825903b51176013845c9533067c11440598cf2068402c44d9802a13623a6c74d02dd29ee198801a938f271c56a4a779ab62ce253ac303060229ba4e3c2e105c6218a22fc30108bd21ae4358a6c927f19ec086490781f60b32476c67702f9236e3428d4691a303d460382610c7921964328ad6912b0efc1f542cf859e0b1a14fc4f7087e04fc14f40b5816a3c7c62248898bfa283242ecf430ff62172442c6a50fce19f2187c30f08991ed63da89c691070b3443fc09d0cf921de3f382c890d72bcc10a8b4690cb33ac10a8be490bb02fc086482b8d4e355a3c8c7910431200e05f801a8ff70a2c146801a8fcf0a443f3412581e204923fbcac1156e142455647e78526006a3eacec908ce39d23e5c7cd042e0a2c00d47c189ca139c5fb43f180de0fc23dbc0f5058d1e8606381088f3f19ec16445618d0a15823c9caf90d651e36467850911911d563aa820d041207dc7104789812a025c33e47718a0613223abc4f7030d09f613f827d16a51d3e21f81928e9717d42af47438d22322a39fc3150e5f09cc18d450f89fa143a0b1c30702c51bbe24788b68dab31a4475848919251ad635a8487092a21b235aca99091e21aa356c42709be0ab22eac6a30b3517465528aab091221da257c0f908f91286213842518e1120600186f70f61104e2508c1a87f71a942cd437b83722b5a156c73f0559001620c8004816b109c2158c3a801723442478c768007000c56c800b000602d466a41218282371205ac0030016048405a828f05120fea090c12106260dec090873704b6)) (q (ReplayFast.packedGroup 6 0x30fe30e8c3e9c9712440cc4e3b98c617bc5f94e3986c216526ecc38118e536ee2f585ef16050bd635382f48c4703d40938d2d005e037a267c623099d2d165a28dba870f0e441c342f588fa0bd41308c008c7b1f9c3538f9d0c791c5e21787169b6f139c27789829b5725b42748c52925b13944964d998be62c0a6c8cbf10bd62fca6c2ca050be628226aec0f312252fd65fa80b112b53506337847c8f0b107c3c283ba9a1f0b6c5b94d058f0a0a8a655cd991675328604d8100828b05140c64c918d2a2e0a202c69b174d02f605e80cd00350f9627983e4825f140409740078d46001a076c40501d90dd626f837489af0efc26b42398be208e25e8c4ad17a1171e06b85c68b331a8c2cc4c7b823e3572177c11f05dd31ce24f8d908e871aac3a1457189e615c2239c60108e51d2e348874a84eb1a0c13a48838526220a630c4e91a1d2f062758bc08a1b0a64286489589ea22523f5c6cb0fd5001627d80048af7139c2bd47118a321c4260cc2911f59303637a8f4a980f00ec7bb4c018cda34121a5c4fb0c1a10641a546b789ce0d2424886b697bf14040648629895a18a2292c4e70a4914ee134840b0c71066e297853b03352f460668365027507b62fa81ec973715047948810961307840d649998d06161a4cacfa50bb10ab6271813305590f9638283e50ae1264636584311eaa0cd24bec5f71b5525c60588c728f1f06e4393440188021e3c1dd48cf85ae2e7244bcce519da185c67548819a56032c7bd47c9861601842778f3304791afe1b0826c806b0f0c6a0843f01b600f401a87d684bf064412f81108d3f13fc09c458d89b2340a253c69f094d148e2d7858c877709fc18082a285973e74165416182c20eec35f415f86e6199415e87c902be148a41ec4e912291fd6189828f0bc516563008594833b03d47c68c7b0fce06723f1cc9f0cee35423e7c48b16111efe705859a8f031214707475f8a0205ca3aec83d0f7d1d4617285b705b6225a37cc67905260a443e182ec88f711ec3e780f70ea119861858305150d190e3418db68c7f38ec1eb8e3888ab1e7474740118022005406d444981a202fc3ba43ed8d8e31821e7c3f509ea0f3c1f643f98dee1fd21c5c2151101025e04b8d8485e711343c082f2834f0a1c39e866080fb0df4353842f0d160d941c6838b0fce01f46ec8c07034e006a1e5c57503863852197c305065e0582117c093028d01ce01a8072825f04bc11784ab0936325a117c12f09fe08bc2558c30845f13e4279822f025e0fe41e583b50956332425688ef0a1206243ae43cb895632c2117c7e3025f0fe427984f90796330c65584ad11d2062422a87c90cca112416e8ba1045e04bc0998dc517bd115624186bf0893126c64843cb879613fc31f8455095a22b416e82e308922d9231fc4f3076a18fc25688ce8c7f0ed427984550df10f2e27c84f309fe0fe432185ef0cfe11541e58ca1093612b463e88d908560b8c59c89710c7e04cc3af497189f20c143afc64117a10f2e27983f912e213e427f86430cfe115424d84ad0a221e3446788c908561d7c79f815f079639aa4b8c45512e20b8c24d8b2305ba3dec5c14971831213cc3af86f985c62cb416e8f7b1715190e6068c19093612b460088ad03121d7a224cf7b16090fe64ca86f9131a14c427c84ab133613fc4ae84f312fa0ed44c384db0dd21bac241849b12e210ac2848b9b0892102c206861507f2266432189908df313e4255899b09fe2574279897d076a261c26d86eb093630d44b889910856142429b83f90891115e37584570df2085a722c43f087a3d0a70dcfe90cf9001e2528006907b07dc3cd47bf8f3607d40f48e1a8afb180c41e4469803208a412f8cee87f3122c349842b1e4214243df880707f21acc2be84689c5b12442af46498aa2327a127c015001e0732111c6050446093a0f6c40d0c6507ae0f68ef11d8607ac72141ed83da38b41028eb28c171bd430582790c9138c60bf8679042d38861a48be28b8f19ec2e345e58a8217042f24d1b8dd20fd2204c4090985326e32a865109da161a2ccc54b0706166263dc03b006204a256cc01b01762b6261dc287180d30ce1c08810918f005c00980d89173326c45c8495092e30ca45ccc9b117231ea45ec4191e8922e664d8493187522be45788d71172121446348af915e22f445848af892222ba443c2e1110d0bd6336867b0595055e13f85ed061206e417a82151a36055c151445786ba0dbc22b87ca84770c2c2fe806109de08ea440c5eb1101293e1af8a4e9c3f0d8c09d867704d93856307817c8bbf1bd42ef4e138cd619b42e64e0f884a0d24275840e993f0f0c23f4c518382035c10b496b92d613b42748c50964f327c5938c508d5b1b1434186ac87e318441f84e0b8cf219ac164430f8bee185c29b830e9c071ba40b9406d80da2c92022cfe100891e56132831a806700cc02a45958a8605f204fc09f014216522cbc3cf079213d40c945958b2a165c33e40438f2a010a076c46701d921fe04d887e8e83023c3a043e587ca12f26f8c03b01b533c62fd85f9152d18f63f3863c88f71a9c23d4c77807a037a40ec61d19e11e6e3cd8eb1041a384a3cdc201040638aa0fccc770f35016602c81ca83db07b40fc8e1c8b130cc40c84375884e16241ba481b89ca13a447d4817813e05120f9c817103637c40f9881c914b) (ReplayFast.packedGroup 6 0x1504352868903c2006c07880851d4e1a942a08689030a0d9c1ab87e703c21cf40208511003603c40818579055e0e2402186a51d4e1504344818506ce0d5c00d878901e234e20c2cea71e1e01042a086ab0b4a05fc0c284b900420ec20c2cea7030a0b0e2d285410d4a014c73588110b360dfc1328876830b3a9c2d2854103061a940c2859b04ca09643ee41859d4e16942a081830dce0614161831e830b3c3c2d283ab1d4e15040c1860f02fe0dfc0f088811f9a048a020c6a50b4a0e045cd401f8a22041c0c2878d1d3e3a547208f13003e021c17080409e2f0e245cd4c7d8d1216940c186e10dd631f2787cea7096a2df42104f0783c62042782c491090e2fe277fc25b04c6076a77dc5a50f8615d40c14ee3862e0b1a76fc31705912d0e2d8896f85c22d0a310c6a50c42078c2cd4963871a2e6a094cc53091630f205bc0f10595021604587890251020e4b789628087020c0428043016d3b5e3038c0c9d9319e47644ed38146190a764c66b05953ade0df88809d6716945c283690e1e060c05ec54701793ac61a4864297df13942738bee9d5f0c2405889989183125c24588c097c712b435e8be30e091bb627886ec8027006400981cc9cdb02641634185830a39b2755c4eb18913aa67548a490b62333a754c5a90b6e29426fcc203041a38620c6cdf9060e0c044d04145850e130c6ab82c8812710c4279814501260632753c7df096b0c5c25a41858f1a0b8c0c24e7189ca13ac5014df9936e0c0c4ce4df78d161b2c218867c9b031a2c7938884805f0d941d8802f02ed35a65248b3f85c22cfa0b8c1711891344e507848b1425014602883aa993f0a1c07d809102190dae06b8c9e83a713fc1b581d302720d6405e436b89fe10cc79380bd06d605da63ecc07026906ae0d58c7d092e23220d5c48b0355074621881d0925b13b44964d05870203d40038d81086e144a0a5c0930295339e14783131ad237123efc7df0b6e16cc52c475f81921d7a66ac5fd0f91327e061801a98370c5c0f187bf06352f8e1aa80bc8f7f1a9412b82590f7d2f161498bc496ab07845a341d18d161b2c7aa81d09667139c2728bec93131b0c66a4883835e028c1dd47df99b216e452447999106241a3c5c4250162341420b473192ca13b44bf472b850e3dec22982a68e2f26242dc89028c7f025c7b740db8126036a046cf270119126624c87168aaf0c2c60d432d8bda0cb21edc3c502210f4e2ab8450808f011c087863f16aa0f4c1ed8df88a7714ec38c46b7807e1312331c011042d155e0a3822f049e198a2aac7e50fbd104621284870f4d09d62ab85550ab209d20afc4eb06921adc32986550f322f8a0acc5031a250556284815903321cac3d48155166505660ac815f082103b64e580ed0fb5110600a8440831f028c320414989ea0f0c64f8149031d05d621f8ce7003505ae034867c81b30a5c14480d882a31e2c0f64115827a05aa046c3590d3d0226046808902ea054408a87309007034440143fb83c20fea43fc87f01f518fe31f8df69c23036c086411b9c1a046c738410b821e042c7084ea18ca2196435d4e9d884a2662749c1c30c1e1e42748c60d09f53a1630184fb89f617826a0c67b1a81389e71382168adf03542b7867b1ac9080610081f51d5d39fe30485de9cf31bdc19147bd835e1ef233ac4f30ce9389e33d813484a301bc30882508d6f17e435b4e1f89da387a2abc5570edd24fe06a893f1ac9325615b82b51cfd2e065c08ed88c67325474282b51cf114e62f586170c65066e29c819a9c3f121c4104d5983fa389a659c91f061229aa5e1c303060a2482538cec503ea38ba25bc6790cde12dc2cf471b8e361e7633d8bc30f3924de538830b126d1e765e88d2b06aa1e725e1c28b0e351c3e306836909fe2f0a050c0a102d9075e2e583630956075c37386e90e1d1736335866d0956173222dc6890d9a116c6ac4829895a387a3cbc8291552121c54e4631996608545e3462b8c5618c477f41858f2e2ce2076c38f0471010e0c28467008603b2747c25506453246340868318b122e63498c90905b3c9c09a482b905a20aa457c8b9115d39361bf87fa8f9f1a4c3e7432f860a0cba123c247064514ae373852a8e7b1b2c39e479d9e4e345a39ec67d087f10fc21e801a88ab124450d433d867a1cf204fc37f013e006a023c79d08aa011c7264e8b8dd20c8a023c3db1d250096012815d008d3a262438491144112de13184b69d030b6c5144e7d823e39ee04880fa9cd70954130831a9ccf183c5a24e659d523a9c2c58ea49cbf150c12f4d039a0631dc0be4e53966e0eec5e74e51860a0c044994e4f89ce13bc4804dc18d8e2f926dbcc79198a324c2428c688fab1f547664d9384b6097416446ef890e1bba694cdb712b213a460a4cd385ee205a5c0c2b91d152dd64e681b5036e29ba0b5c0b902d529fe6e084ed09d6256a44dc30b14fd12265ba84891136121c4494489891212545c04b7591222d9c2478b748c5b3c5c3168efa892731b42498cc8959f05ac0b984f70299278e4ec89e30922274a463c66f0cf2166a383cacf158e17c466943e587ca15c425683c9118e34a22f3cd930cee179a356c5431915161e2568a4e835b08842a881ac8a3b12b438340ab8312124c055432f884e04cc36386ad0b0e147419748d1881a18e2311c4a501ea049c311809511a1))))) (q (q (q (ReplayFast.packedGroup 6 0x24409543e589e60f925f6cbf309de25a2028cd5b00a12f4e1b18d52972b0d9401d817696f306646ff8c748d83121c5bc4129825212443604b8f8b4a3a4a5aec5a910b529365268ccd1bda3a62599c1bf1df5271659982d713892cce00f8b8f13b92cc66028bed09c2310242dc85b05ba2772465c6550d2a1a444658b3116b905c66e6817096633a345ca48cf8d22233a541c7c304d927c654189f10b5227ca541c5b70b622f4a4a4cb331d56303a48dc94912360c14541494986160c0c4a44b0f96622c3a669c8f50616267a1e9c28907a52a261858a88971f007c2d882e115c12d0e00f8b4313c92d6e66987138e26043257ec0d5127e043453ac36506aa1fea396ca750e5916063038580868b0d1458584eb15f92d665ac8b5b09d62daa5b8cb8f09ca2dc25acc4e709ca2d62257c67b051a12ba606cb9309222dda56fc2a7021203443fd48039006085a071c01f01c62b7c4f24a678ff6200c086496d8836303249cc93909d213bc5ad495d94ce25b4275895c94cf13b42778bf69277299c5b584e91275280e7278a0309d223e25a0cb4105b62aba2cfc5a5096e0a9c086824f007600243ba859e99d30b6c172889c91230b9444847f98ff2223a66ec2a7021a093c6f846638516198a659c6f5064524f6185830514b924e649c84e712793156256870498670b5c5a04aa18d862e8254fc0b106120aa4757842d1c0917c65508a9f0be231525a0cb4116b213bc49d4b4189da13ac49c4aaf9c8213b471849658d4630ca398c9650e62312240dcaaf1036284a56fc01f0b6e0b8456f40e385ae038a467c6930d2a2dea454c4ef11510ebe4678b40813f027c1d74c09837e3c9a4bcc0930d792566604895909c225e2604c4ef09c630224dac9b510970b5c4254c2386d604324dacf9f1369306e16b89e09823242418589ae97bb04dc1a180e702123b4c36386c317b92fbe2768eae96532f6459447e999661fa41858930973713b4275895895df0b5c4e64adb8cb2103a557c4ed09ca240254dc76f0c8610940588ada930f13b427289868f170c243c54a6789da37f2507c30b060e24924b1c305060623c2497c03b0eea166a1c1c2a70212032c2d284b707061fea388c7111536137c557492d86b6376a470cd910bea38ea46ac037007605ca45bc92d125213a4585416782ce2e6a440c8f30b7224c243fc679059507260e48cdd0bde308a43acf2702711fa614c830719651cee1848dd685371094243829b0ede14b46b5429b8cfe0a6a2e3c8d509ca22da285c8e50be221d21d7ca6706060c2c5778003125d07262f585f5184104965f78c1109d6312a04fc30706020c2454180031235022e0458c4f09ce2fca045c4e50a1501063618ce8807f2c0c5a483b51651007e75385a5003e0104045803f1bea0d8c25486191c2619ec21987e91cd639f4166403f9d4e007c020808b013e15042d281250dc200fc143873b0866171c0e48d80824b30d475341178c0230d204fc54109f2169431483630c32033433d8d771e4d022e27c8dfb1d4d010604584b50082238402088808117007c50781171d4e130c0e381bf1df6005c75b4041822e0a1c75385a5024a022c370804103c6027a045c4b51d4e045c2d289c3038e06fc77d8041024a0ebc2dc80b70a82060c352896301150ebe25a812504690ce65ec840f09d63022092cea70d4a045c14385a5098606fc0e381250dc21cec69583391e0d049608b8ea70b4a150426181c7037e1a9400f818309663bec4b180bb0249045e25a81170b7216c41d7803f822e12d40c2801f141e3a9c2d2803f1385045e25a811710fd283e37389948393078404fc5410d4a1a2404f859a822f169460d40b7816e283c2478852816f121c24a810681173a9c1ab86a50b4a02dc78b808a816f3a9c2a086a50d1222143c4809d022e218a01fcea70f460d5c01f87e70a821a942d281c9016e2d120e4c7a306ae00fc3f385410b4a35dc0e44e4193fa13bc47d4e3189d623e26bbc6a503c20fec689c265059123862dc85b111c1300608f8c0091c30b9447047998f3221fa565c9b30b7216c4565445588aa28f263ec5a502fe38c42a2854706d52e6e43b89c88e1f376c3878a398cd619e4443ce7b0595007e00f84b5110e16e42d88ce29113216c2d6885e910f007c440c4b510ff296443bc5ad14a120463618a548f3316e42d883af85c22d02168ca3909ca285a161ca3d09ca286a0c2c5b905ca221a021cf23135d007e75385a50a823c3c00f836302fe010c0108ea71e1e007c0218c350dc216942a0836302fe0104352868907560dfc0c2859b013e19ec1498c7c830b3a9c2d28541003e0d8c0bf8f0f07560dfc61a86e103c236040e38043138d041e46285b910a9010e1b185a5058612b41d8401f9d4e06141b3804300aa1aac75384b50082010c25c8811030a0d9c1ab87e70a821a94344808b003e1e6204fc6a504ca21fc168401f8d4a3a9c2a08689030a0d9c1ab81e1096a0104355804309722044045801b0f123dec75384b51e1e01043558043097216941d786a50a821a240c2836706ae1f9c0f0873d1022022c442801b013a1e2404f82af003e041c4454043896a3a9c0208811030a1a942d28043071a3c1a408cc790b720e267448d12810b22244d940439d4e06141b383570fce010c2d286a50a82166c1328d7680873a9c0c2836706ae) (q (ReplayFast.packedGroup 6 0x1c6c1f0400b869a002a006c00d00a2378435583f8801b0fbc19383e107c60032193cea900a30bec2dc83ef06560c9c0288bdf10950c9e19584150b4a0d8c09b82fb008206fc7938d17064d0cae19582fb0b722042213c1bf0cc50cae17d85b907de10545be841106562bba208ce711426139c4fe432b882a01040538de105f616b42dc832b07de1044390800c882319fc15e83710552150434482dd10a6216408682a7014610440df8e4b020e215c365863e882b0bec2dc8876865717ac5258b7d0655104e1b18df50c3231f406184331e850f8617d83278b720b7443142fb803e378417d89c5003e378417d815b173a0f841f7815b064e00321fcc2d70e650f8e00f83e1818e16943908109096e029c1c08031006e2da21c1c0c70e420424145828d038e3bec1a3c6e70e010c9e0ad871b005d0bee16d834685f303542b78d65038e302213ac24500e9056e6f0801f01c7038c4f082e51131038e16e8de105b6217a01fc2571cf100362d2800d036200bc0068041014e00fc2dc8b7d1bc216946cb8a910a82038c33f810d054e028c05d81bf1e861f0c1bf8f2d06820ecc40882a9057a1eb41a780af1bfe287a057c8fd13fe288463089a6814f1694053403f801a16940d8803e8083071c2f2403f803e378463c802f001a2df42d28d971522038c33f8041055200fc0578d0f143502be5be8de10b4a365c5488bdd0822071c053403f9d022dfa006c00d0b7216cc524400d81c600bc6f08c1b015e1b0c0ad803f05b62424006838104e9056e0ad8455092216dc62b42758b4a12dc351867f0552306c34682db1436167c1c1810d0f4e07040dd80bb084e1dd439e8a3282b728f465a400d9bc231e405786c318361a542bc82db1436003451440af9bc233442db8a52807f378460d803f05b62912053ce4d096d00fe6f085b70bda294a006c67f05521eb46f08425082237fc13d80a7015e3ce413a853f0a7a20c441785bb05f60032017c02f1bc2059c0178b4900a200fc6f086ab0b4a1ccc3448b7d1b762204270892705f20c2c1828c750b7226ec4dc899d136e06c430789bd0f460fe4243834309e2387c4df87af076a0c9c37f815b07c10be66f0802f1102007c17c84150b722b7217cc02f0d5637843998b7d124e2d246dd86c300a200fc2d282f90b7226ec1f181b113790f8e33f82a90f5a387c1a1852b0dd61e8a17cc3e3005f37842098309005e0a6e2d885ad0b722412017c4130612014401f8de10b4a0a6c25484f9005e1bbc29582f90e2d0a6e209830706121b6c36c8de10b4a1bbc38b8c750b7223c40d8860f05351bbe2d98d608a5712cc35c42f989521a2c6fa85411f0e384c17c44e189f212a429587088827104c02884a9007e13e435c44138826301462744139bc213845be84130fd216e45574413989e0b5c2708b7d0b720cac028803f003e19fc2d288f513a6277c05886c305521eb46ff89d50d62104c1a1864289c3007c4c18c4e800b1bdc00244bf8dde30e424a88c482ff24f448783031249014625f8de102ce31d425f8b490bd600fc270879900a216e465789c1137223cc4ce840d02fd1e664ed84bf98ea16e42d6801f140e25a42708c350dd62df463a85b9003e368400f8d3b1bf60d8c2dc801f095a1c1435882d713a227544ef84bf13ad13862708ab318e91386270830918ea16e400f8f828d83208447e44e19bc21e642708b7d12d113866f0879912d2038c63a85b90b5a007c2d282d706561aac33f89d913a2277c47a89e313a6103436182e308b22a6c757884d0a0e108c2528dde87cb0f943608b6a87cb12442458b6680a30d8c2d2846509fe2df43068f6707ea3acc02843e39bc2007c20a40e39bc2254407184a116fa16cc398417f8a822d24361867f0b4a0f8c1a1817f0f4606bc3738d150f91038e25085ad01c61394276898081c7312c2748966807f038c01f8de1181d00fe0718de1007e24a41f289590b7224c447c84e111fd24c627784e3140124a601f8931124f25dc49484eb124d25de27684ef15ed24c600f8c33007d1fa65cd8bec807f00fc3f482d715651fa62dc87b1803e279201fcde101c61ec41f28acd131e2a44205867f0fd2313c5358b03126200fc4bb43e586c610c427983e50c3237ec28a47b1931e2ff45a18c8d0dee297448783030f62283a52ec6f706160c143d88a5c991b007c1848dca968731d45a18ab2988309a43ee4b4385ae16940718c4103622d0a620c2d7003e263c6f08a91128619fc00f8aa1057a0dc45c18b7716f702c46ff4b1b95ca29bc185893495cb0c241838922953f12442438b1a953719fc15e8371153602c454f83431bfe06bc09b8b7a919b271416b88cc938b367c572498f81c631042d2860f0e12106463a85ad0b722abc1958ab3053606c44e2429b803e169416b88b9154223d44ea89d306120a6a195c5eb065516c648485b1131d2e7600f8b9d13c131d66f0801f189e105620a89c8989f378400f8d9e9837007c5cb85b713c1260e2dc85b313050ebe60283af0b62306a620cde101c62ff4607cb7d0f3130162d689c497fb378421049db9bc21aac399496992d216cc2dc801f13070b5c4ed49699bc21aac399801f1bc232ac2db8c1a894312844b484e9189d128627284ed13050ce62508338973b16c45ce45ef97fa17bc6464a3d8b6e28f20d8c3810a8206c44b24bf3825a) (ReplayFast.packedGroup 6 0x1a4463f405b8a72016c2934579930e36aa1f5c57907d5225665a85f7157122262728bc691032f342728bb890ef13ac5d848758c3a15246e44873983e17f456448718d8a32c2433c6090836217e1af8cf290bb0f0c12f464f8692193c710484d89d63a3236aca751c4d0d561aa836a897f12fc36a40e5992e23bc0728ba68ea31d4456985f3158d198e2fd85f31579113e06b887481a70dbc06941859096139422781848c8731943318bba888f0aac321876f0622111a234c4690f95212e6358d4f18cd1db63b6855e9093314c61e8b11188d21161e28340907f0cdc12f48318be617e461747819992325c618878118d91db63b68ea118b520be793802e905b187c37c46ed8d961bb240ac6811b5904462ff861f0221203e797899881270f1404947cd992e332463684850f991fee68c80ea8fd3135c00d47c98d66157c40287d30f911f366758c3118da2f0466d47cb878211fa3e4c3270e4a246a1d6c37d0759125624a88d88f7f185c66747b18a2a064a3d3c37f1e55124e24988ee8f470d2463447998d8e2f5a3c4c7890bee17d42f98a8e8f131e2456285fd18391e262fc85fb15251d462fb85fb19ad14266648cb10a12325a257c30b060620fa070c2a70212130c257849b01c11d3677681ef1df91cee56f81bb0382299a330cbc30cc22532028cd2900a2157a38ac71503ea2932399c6a30eea168a315c80f04bd115e22b862a8e5304e4375817c8e330b7417289d0808f239c0238c2a86430c8411447179e4e1a7a389c7fb18451c2627f83f28dff07a471446f980d2076a0f8cd110f65079e37c81e71c2e07c475a46f99d963564756411b82360ae415a8e8682371ca476a410b8216046a377c8cf0abd1b4647285f710e50d361a682a88d6f0c1443346738d1a0a2439e462f912e189478e45d38ba618bc0fb86728ba708340fa8a711de2174c770469783ea3bc2197c683065d19ce6ee8e248c5f38fc71785d31c850f861f08f1d1dfa18bc78a454b8cf2152c2a68c228cc70854552464b854e043401d8f468c7f13b43638305133118b6642848f11bd138e48084e3145d0fe61fc855e8a7f1a4c245855e898f232c2af44038a7e13ac2728c1287fb100c32e841c82f710342fa81ed0a4a32a431c83fd02f63e421b6c4c70e250d6e30682a70cf20a34145817d06b60db400d40b7816e19cc26f8c988c572b8c713836f0f95186664c84e312fd12ce5f5848b17cd0d2e30684b316fa0d841a58419117a356c7dc83a88b9b13ac54645bb89ce2ea22d8ca9f160e122c585459f95d61394576459383862054153835706ce1fea2bccd5b075108be11782fe89e3109c7a184f08797070c1b183ca8a7718341ad889481ab14ec06a45738ff60a9a2b7c3b30a4d157618183e28a7724fc1ae836481a70d743fd40c181a603042ba43f18e3229ec1f840d58aba035435b893e84a314ec128453f97e2139c626453d8c2e07b2257c66f095e0df43fd43d58ea60f5429c43cb8f9a0f2c70a867918a114ae342873a8a0309543df415f8922057a202c693080913e600f875089e3109c2c944e18b922f4a243c5c112c912063648e8487f715341fd44558b961732228c6e30e99109e2a2892c882b19fc64842c185823282156c6c70559104e361857287ff2b640e743f98c96326a1f1c4e51c59069e34681a687931a2c4c843b58c0a37421d7c5fd18c10e0e2e486f886cb217456f408381061244245895e869b0d34182889a869b25141818914853f0c14488429b915613bc42242978792024a017c02f0c3106c65c884e516e5061666184e518cd059e62d84e51971056e26e84e912e904565b684e5171902de3398c488083157c32a8695054e04340d780a31a3e26645b6402f86ca0d541b58f270d2d003600f8de1069a01040068b8f075e059a006c34d0082183c2d28de1003e15046cb89c3168a00bc006813d052e0bfc1218115030a26d2006cde10b4a007c020834d1b2e003405b814305b627120aacb1306022ee20a1c9c9060227da05bc5a5069a01046cb81b10c1e15045a2802f07de2df43d18357053e0d0c657800d0b7202dc0aa830113ea27bc4f389eb028627b20aac9bd169227044dc89bf02870ed41ff40b793760c044f44041801a3784020802f090206342dc80b7150a0c0453540b786060c1c5784041869a00346f0801f00822b2c185829b0706038c6f0834d00820034565830b05360e0c00f85ad0b72277416e888880830d340068de10082029c05b815507060a9c0a1805082ab056c05bc34d0082029c00685b9016e0e0c1538107028704340df80bb1df61b9c19040b787de00342dc80b70006007c0a182dd10920c0c4274143939e0c0c4cf40b78b720d3402080a7001a041c05b841308a205540a18e1082ab0034083834d0082029c228822f021902de0068107069a01040538de10b4a1aac1f18427036212e422880b702861f0c00d837f00aa0eb205bc01f19a60b7405b410792c623dc18589a0816f02dc36d86d90da219fc083885310ae20e40aa885887c701045be85a506c630d463e86eb037e20b41b5837f08420d421f0c62b0c59028637586e10cfa1e24050434d9bc21f7a195c0c90a0205b2193c327128e0c2c540432786060c1448c42fb90e20c0c450405180a2252c181891e80a30c141858a84801b0bec2dc87b100a2378435583f9001a))) (q (q (ReplayFast.packedGroup 6 0x20ac0f3812d127a10443598805028604dc3d5833911e104b627b843e807306342ca836709f20d5c3f38d070c0235142e486d10686150c364813501a61a2401c8dc7044220ac09687430d66193c1708494825b1b242ca836709f20d5c3f386890a8606343008dc7044220ac01c86d112a2341c2e48343026a034c39e868f0d6620143d5864f05c20b94096887b104221f2327c6b3100a1eac4a881430caa23c44b886c0831b0634315c6010a862aaa0c6c18d03bf16542a186010c550636327859506ae0d9c683839f0c0235141cd85c90da20d0c2a184f9026a034c3448aad0dba1d0c37681df082221bc0c686588ddb13dc1b387c3087f10fc09f87b08dbb0c4c39b82271af1077e0ef81e689131224170886e8da316541b186010d921a24287864f8b2a341c09a812d138d16864e089bb031a0f8a24ec49d12310dc61b383571649050e32a81430602193a09bc8050f560dc409b8a1317b228ba24ac8050f562c8424a81370b4119564e489b9026e2702327c9ef026e279a2fec60f0aea01ac60145db86c603f22d0cb29162504de405870d100a0f9c09b4489891229ac2fe8b0289f313e44f284f9026a0b8457444f985ae0b6c09a89cc825b0e7c1cd812d17e631da24ec5f70bea29ca24acaf717b22bea247c4f30b4112262fa85f714bd11ae09a89c688531b1c4fd43b5861a117a111c6ab1afe366a01cc3b50072088a1b8c9fd17b228021adcadb057504de21481ed076604da114c491092904de30a85da826b164c07040fd8b8204da070c0e101fa19e42a28547100503f64ac80e106ae0d92070c4c301ce0382072c6f70dd90386355835b005f00bc4af810901c2039416d848f0b6e2d945bb83ef02be2e4a072c0a3128e29240888aaf01fa1ac42d980e50d8e28347588a1e81c3042438d80d701c104462fc85fb134503f632789e513f6123434a86c70e360fbc50f83e31481024e0498a89129d039600685a513e221d44fb40d38b4a341c006409386060c14491402f805e370433082a7051a0a2c33c899b18622b5c45e8a5b00c2024c66d86d10d02039463680d3069204241f780a31b46032c3c087cd1caa29ec1b881110ef633b2072c71b01fa01dc4a24093805e30c456b85fd117a325c330809318da370408483ef01461b7466440d3974e0b644774093805e0a9c14586790cf611ac0698729045204bc09a8da3019e351c072402f854e00bc4af80930212028c065895d128e12244a586c70c9e0fbc0948654892f2924247c2db173112260538ea8853f26a42fe8a04812700bc3ce82a6805f257c01788b9093a213c14f81090d8e028c0498b410cfe0aec15488050f5a123c16d84890e39123e24782dd0e3222442448e0f13a9123e4298dff10a91236674886305ba2792049c5f90bf62252017c95f117219fc153828b0cf600bc04984f9093a0a14488829f021233c415d82bf06d6035c402838f06fe029c35984b70a7e1234247886d092e170c46282db04d61fe411e44f9854e257c049867b051600bc24e828519e2244414f86ef09f22d7214fc84f053e0c1441c46ef8cfe0aa437783f7091a21b439388c081272c640498b0092bf0a9c33c828d05161f0c4acc34702f903964cd8c3115ae039443280611c91252e4fd82db16ad251e14f82db020d25164cd8c3115ae039436880611c8d1b4666d8ad7036a296a0b5c6c902d5142e28585eb0da124fe21f81a6927b1a4c3488a248b1f163c48949398b92354a49bc64d0fdd0cd63468334926316d44cb4861893e18ea246c8fd10c228ac2468a3e925302ec065801a924f269c6ff89a4924b2f3c5dd8485177d246e65d85af1989240e27384e51515240665685b5146923ce50e8c590b6a31a2326c7e505761a0c3268c650c861132191c721018e04241468323159e09d601b8274912322444e9481991e620621e4c3c91236291241cc2db107123ee481890111f6057c47c483985ba20e214fc93706060a7a48fca1107c628ba36ac6d5172d246e2fa8d84923329e42fe8b60922b27e45f085b517a9195633f82a90abe1eb432a86930d2a105c5b343558e0a0d5435e491192720b6c501490f836a20523a9c5310a6e290a2aac7530aaa148a29ec9f713de27d44f9853d13cd22360f28d0b1b39213e42782db05ca2232427c9cf05ba213a0a8c18902a11b562fc85f316c10f262fc8d8481270a2c33783c909e6024c36a446b81a61652142c46b050923fe6478cc1090a31921f2c8e705b60f92467c1bf11c921be46789af0bfa2822436c00b036a123e2478497091621b2247c86f091e2aa247ec8fd092e122c42a48fd9442123c42c48f789ba23fa479c4dd09ce2802478c9fd143617d432cc6b30abe201436386590f56103c4f448e7871228fc5158485143923962ba8a82913713d473f46198b4a11cc006452591362a542fa8ad282b7056c30c415182a21492467c5f70bea268a44ac71910d1198e3318894919734cc2f68d428eaf10fc1df85150ead22f661884ef13351e8e3d18c2e9157211400d48a19912317c2428cba913717f42fb8c2e913332d42fc8c14811b035c046836a90e7033c7bd47d38d6620143d587d30b7e1c9c6438c211c1e31720ecce6d03b1187e30f81da908b10fc422464f99e221ca234c06908d2006a1edc06907b6006a049c09306d514e63638659175e193c5de45278d26) (ReplayFast.packedGroup 6 0x88e00f853f02be188c583416987de00bc261832d00f1047635286c50d8e1b0c5a48549003e14045968af5051e37da03cca0d00f20fbc050802f0986063408980af139a271c1f2801f0a7e007c14f8dd9145902be1f78a4080f305a41f7802f098606340898a4100f226e44d18a0905c606e442882231a3d01e601c83ef022600bc261818d014205a452089c7003e273405785fd0916120c486829f00f228b2057c01f02be14fc2fe8483015e269c6ec89a4815f19fc15e834f05761fbc15483f7085a14fc0af81b907be134c40a83430a5a197c15180a3067207b430a811d10c205dc0578a270dd6369a08ec67f11f628641d7811d047505a62b181688447124424589fd1bb227fa0b4c3ef022600bc261801f031a290405089b3139a0f7c2fe8a55091625cc30e8a2d04b605a2050c02f098600e416580a105c2158c2f240a18ac60282017c03907d200bc2b187df07d2088c23e82db091a2d9438d84c782be2dda23ec3ef07d21234506871b053d0f26071871b1435088e1f78a4105b62e4a089c3ef0072044c11184c30ac60b2c0c68a77138e0f24170847d0d8e34940408af488fb007c29f850102aa2c8a1e4c9cd07920f9636388110102092a1e4c01f0a7e28345168155053d0cb61708b3885970cb417083c884470fbc488811300721aac1f4810901ce223411185630b4e173c16583e50d8e35c46c481e913f50f96153828b0cde19ec57c86ab0abe0f8c241848d0e3624a41f2837d08fa33e43ae8a1e859717cc2a6422380720fbc08983e901ce042405182a7051619bc33d888d12222c7c142871b0ac624a4309853900721aac2e783ef1222131c24183e506fa11f467c875d1481044e1f780390d5619fc11181130b4e173c3c4863b098606342d082e10bfa2904248848b05960c44155850d1ae1168626180390f121aac2e785a7167216845ba8d708b43123c24584910cfe0aa41fb85a102aa2c5a247cb751a39044e11183ef007218ec261801f031a044c17080a10bfa2904248848b143e055451642cb859605544d3878f14490b2e50b878f1349044e0c6801f0cfe179408986af1672122c24782a907ee16843fa801f091e044c245801f0226179433f82a907ee0b2c0aa85a1937a298c6868b1c8597179458782cb1a1a1682089c5e5022617ba31dc02f07d117be2fe855f091f123c28042238bde00bc11146138be6226203cc6c5085e2f4403c8613156e1c1403e8e628c2706e4309448f8d161b143638d25165a2bd42ff848e8c5734740dc80fc8a032ce458b815f16090cb619685008bfb143468e44ef907613bc43445ef8986271a2f2c5fb0bf2297a1f4cd9507d114e632b85388a9b0f2416d86d48a032cec2fa8afe89f322a4421402f8d56039c0174323820a0c8a1b4c3690e2d12563678ea088d7180472f41df8a9a077a22ac6cb1135107e2a787ca83af11540eb440f86d21c3a032c68100c901f603e8c72855b0c1415643718bda1f3a07fcc9f01fd0d6e276878a84931bac124816f0ffe05ca19cca290c76286a196c5f91b310b2e5328a5f02be2982164c26b19a90b16661815f18cd0a7e50f815f1481092e17089fa84431694754800d0fbe187462241e78c8e185419640a782120a9c06580a6839312b421f4155885e1a9c07a8c7317a20b2c1be87e68223152437a864481fb2b0454b815f154d03c613588d081a726a42d489aa8143044414f404d8cfe013440286b30ca233f2026c7ab06b500e627c804d0072150407e85e51a8a1a94691825d03be0d5c34487e701421f0a01cc4f9062e00e402683630182348c0be40c18cee03046b2403988d613e418b84f907de0c6c315812909f2092c307804d0636088418f82c90c561d0c06986b3100a202c3d5870d01a600e413484f9009a079c1f787c116321d0c37486df026a1a241a1836706ae1f9c0e4855f02aa107c20780a30846380c0b68d3904823e6407886ed0bfa2e1c162867c82ab212c31a815483931b6447081c9104217bc3a585eb17f50b263078737043e0dc4110424b83ce13e402683ef007204d40698317063618ac3a1812900062c6454887c10672157a0f3c4f90c0e1bd42e4895312722cac6d7866b178a1f0a026c4f9062e13e4164836304960b241b181e709060132125cd230441079e09a89c705920d8c07e84e1092a00e427c813501a612b462a804d04d204b40f38f5f0495079e0f38e14809b01343ee88ed02710b26235849509f20b2428081290c5709543db450189f2125416487dd0c5604a2164c4f9059217046a285010fb90b2627c849512a20b2427c8495007204d4069831b04d2193c139824a8c9f195418d424b963219fc54881430c9e157c3f7824a8cab094c39b464f9522050c15d462b81ea3e042f18b5f05261f0c0be42c98c0e1bd4164449589f20cc618b85d8859317244a986790cd636bc164429792f21af43828331052d10fe0648dbf0ebd0ce6001872c84971a446138cbd11a2338a110c17d03cf095470541df85222c220c6cf5905c2280a06ec42f093e1a9c07a80dc82ff3b2410c414395ca05fa01cc59506c600e40ef4137862604b639b8dc504b6359c163403989f21b4401c85950a861a241b38357155a04a201cc62b031a00e439f859506ce13e41ab87e71a0e0e7c3008d450736172436883430a861b2409a80d30d12092c110825b0f86)) (q (ReplayFast.packedGroup 6 0x34720a3c09302be0b9452081471219057e46c8847028f13a468e40e78372058c25d81268193271c002c3310522154c00284c31aae30ec2048cf700260ffc0d18f7b01461c6c07380c90bda17ec67887970fee2adc5688aa706ea0ecc23f40e7800a0a442a984c3081233dc00983ff019233c422a86490f0d03260028f7d0522154c2618d57081233dc39b8c3b035e1c6c00f8129012615e468e407d9e0a12ca002c2910aa6032403e81cb000a00ba03ec29102be01f40a380e705c20d62003c007161d051e064807d04460eba03ec29102be154c148807d0192072c01783d30906074c00a82950792089c00f8b1b0b0e028c0a38355160206e409343d381920a541e483af8522007c58d83ae87930444170892a852b154c14880c903960a521e1c4e510790a5628e802e844f0a5456040c987de0a44064815f8bf61f82093c681044d03f636d891f09ba137c50940c981fa120c14880c900da03d409380c502bd0d6659c8491162d03260648a4f087d03f61ac8291003e0dc407e83af0e5a0c4c001803d063609640a643af8bfa123a1b8c0dd05c22ad452043598522072628d81c886ab2ce45918af50d8e14fa194cac109ca2a9a0e8cde90122241a0b1c5fb02c503761948b3880fb11947a988730d4e007c03e802f03a2037219cc6030786097c33b85150bad0cb67358b46848f0d4c123431d8d4a077a03cc6c900f1079e0dd81e70e250bd6365893e82ef12b427f8176858b03d42528d2d00a6057a15dc2e116990a7e635890913922dec514429184e6092e18b831a84931b1c12541778d4a05a45ca83ff0fce0fec0f08d1282eb1a7c600817682df13f473c8175049217841228d0902dd0a36139831c84c3126c1aa842f050e0a9c01d851308f5077e7358906835b192c7358de8834b077c14881a5035908be1e0841f048608fc74584c88447206c17088b6828f051c6e240a18d9602820f3c4ff083e0d641e0824307e505ee1df863682bf18f41be82f4829b140c0a081e702f5038e71986271615034e02083e901a61bd413083230919034e1f783e90082154c13080d30b6600340a680e281a7154c1f4826100822bf40af814d01a608bc60682db053d057e1f4804115fa088c142815f11220b6c23c414d818e1e841918721058a380c37386790e76090c2c4832c81a7123413083e900822bf42a980c70f420c8c39082c5029a380c0d786791cd6091418d82651a6a2be42df80d284c30fa42a9804104761232123c77107821cea0bac6f70d1a091c072414d87d222e40e081bb035e01042a980c7020a0c8c3908e030dd219bc33c828d048a05b418d87390a2a0534130812704ca05d415d8cff0fa505d627b874f02e90cb630281c10376031c08283230e421cec374828d107e05b4422814c858b031c19184c50dd22352114c2291b710aee2d183950b3508ee06387a102821cd4262422785523eec40a40fd81fa1404183862a83cf04f405c816c831b180c42e417b99de1d1c113801a828303143fe406d87120b842d8403d8aa2153c0368b25028200f45ed41418aa2153c33c86030a0603ac03685dd07e5013e3648503078633d40a0804e82d300646c7411d8d8e0c0415d4057901a0ddc405870d100a0f9c02b817a81a70b146164041808216dc2d98a590082003406985530dea30fc754404181a60fa424680050e36010419682db01cf287c2488a4080830fa4246871b01a6001411d80e70c8206bc051804105b61a5450f890d1036125435985bf100a29542ab818d136501061f4823b0c82028c144848d0e36034c002855312762ddc24a8169174a17cc020821b023905a61f4848d0e362ddc069800517261904051855308aa2e2c0b48e4b07a62e840f387ae84770fa4246871b01a6001411d82db0d2a27ec486881b0d8e0c142af85f30bf629642b189b284770fa4246871b01a600144a18b5712762ddc18286c70476158c5d285f31a3e1ef41fc423b87d2123438d8b7701a600145c98a7d047617ec1f1432d97263034245846517050b2e34085fb03723cd213cc2a702120a2c494423b8ca6194434a8a7d1726250c08e89e50bf613a448742219f1e1f5a0f3c61104f2106c0f3421b85120c5410d418d85120c5428f411189c613a447b40d38aa608bc0c6822107d206342db823b0b5216cc00685a501a6110c38d83c90222216a11dc00d0d8e3aa43ef89fb1b6a25ca069c18d0d620fbc2db8a030b5216cc2fc802f035e19fc0698a1b0692304422340d3805e00340d7867f196609a4129897301a63354482418d87d206341f7829f05b6131c5c9422f96ca0b6c50642238e32223c16d885083f71b1451b418d8e3612320b4c6411b6a0a24117411d92860c2c53e407d80fa1262089c34908390286345843118322f8a03cc549110900be01c8079098600bc59f8039005e292203cc02f0072125a017c079005e130c050811305c22c12089c9b9061223e2050c0a1005e007c26180790db20fbc08982e105ca2c6c08e816906260a3c0408b49169a222c2f18b230d26122c1b886b303f6202c38688d082d300bc03c811309860b846bd802f0986044c1708934823b0b842618b38822700bc03c811306122432089c4c31399028601784c300f2158c58d4079805e130c03c82e1160a0fbc01784c3031a028403c82e10226047400f81690a7e271c1118dd91645) (ReplayFast.packedGroup 6 0xc240db811c811f01bc2a989151202296c65385b5192501de040800507f20f4c6e0802708f6154c0e5812700ee28fc55f8bcf011e3302093c5530e0e0dec340896b057e0aa41c783b707721eb4093890b124225346f98992824f04745dd8aa502ae319208ec0b11bc60eec4924077800a0fe46e08077121624844a68993011f082410a8497059501de00283f900ee154c383837b1b821a0427482bd06e6023c28e84ad052d023e6e0868114b614442848ad7041237e466a8fb910ce051a03bc07701890206013847b07f200140408563011e031651f80a58b6a3312047c3f9004e154c002847b0102158c48a827f00de0f4c6e0868109d2023c47980b1014a0afc19783b712020eec1018308814b17cc2ad8c931b6e0d6a047c5530b4a158c2d385490c0a1a0405089010a1204cc0478831057a15841b9821106f20ecc0c8408f895a05dc0d281d281030f4c2d285530396020451f85b50b5633142458cba8103169403b848b00d501de1bd8dc10d02154c2d389150ea201bc27482bf057a0edc1b983bb014602c447980a10b0e2b5c2888509028e01dc0308e5680df24c4485406b94b616ac67240279bc2009a022c5630391009e00283f9169e0114052814f045611ec08183f9000a154c033806b00de1b3414787f51b8a1cdc1898081024204f44ab8511043e0c6c4658b270a121b943748269047e09040b980a3018a2c9401381b7053a295c08e8a3e804f3aec7608ea31cae173c0bc80630d4a009c0478ebe823b1a0437e8127081610340db83f1141501be1fc800507e611ec02280a500d60fe4002811d15aa2c9c133806f0e6a06dc051822709ca2f3c72984010ee614c4188812d1981089e5dd83e508021dcc298831118ca04b620383430fad047623d8045014a01ac00283f900ce047452b8be1036e0c047ab81271afa1e8a08ec00507f204741808be4823b00141fc8067023a06dc7ab812701461cd414a411d8d0228744fc8301023a0afc15087ef076e0d0c1a48a0b04a2220c39a406b8ebe0cac03581dd1e4e089c21a40a587f200141f980a5000a0fe402282e908f6123c3fa8313010204b418481b71ac625ac40a82830cba264c47f8bef18c90c264b5890b061228744738a2b093302c474e448f87f20014052804505d2266c1fc800512d60f4c52d81b7024e02c463640a5800a0fe402282e908f60fcc24b80a488bb3324274899a87e717cc67642e99b82020417540a587f200140528d630d02049c40a8f57014619741a18675133604dc43086750a12039e5f282ad196102961fc8005036e296a022c48f01ce11ec1fc80a507e600141fc806706f6154c3a88103055e12641ef8044855731942728cc084cf28fc2728a1c80cf37040908870808b1dac0a78681024e0aac40a8f570052019c29985350a5e099c67687ef0eb609ac4be8639047a1174258871f008a083a133c2e91046209450e87790152099a24cc3f9000a2b5a052c0e708f600141fc84af12d60dec08182af014a1fd439b84a304221262257ccfb1f6912661bd85530ea2126456b44a38cb6332464b8c6d133612141ad44998d02049c1558d4900ce25f448580b1143902964b5837b0aa61d4434083af1b82049c052828305562054033852d093235244be84a31a7a190a251c96b05561c34033897d04d6128c10886350c2a1d1c5fa4499954a02c449040e7800a0fe40738b4e82c71f1c4bd40e79a4211ec0e4800507f20ebc1bd85530ea211ec0818681055e029456b81631b8212b424b80a11bb2039c40a876b057a142427f865d0fde0dcc0a384a309322f82251c26b01e233544c24499932e0ab46564163875e2b5c1bd85530ea2072c2e78d71095a058c24bc97b0a3a3da20b1c8150ed6039c29787ef09fe32ec67080f1184902961bd85530ea20ba44118825147e26c44fc890b0ef21b1c2748163024e205401480a50a6614d4133448f87f211f2245c6a512e6096c40e447f842a09fc18386810ec23404165447d800a2d3a23dc447000a0fe423ccb4f05be23ba232c28f03b31cdc189825b03b1111e1fc800514b50c261848301121604844fc4443850e221c7bd443f9ef60a1c35086f30946221a218c269066510b659a84e5162510763c386490f110f0e1e18a9d09da245a068c28709863dec06880bf0012241a1ffc4ab1ef10ff61008e1887f31bcc1fbc317063d0fce0028fb687cb2c541dd8bba85270a4c5f443df99921394636418d8c0620fc1e08340827f14442848f1a80d306346a8813f00d103ee45a84e511a5026604c80fa85431a047ab82a905420fdc3d683fc87a73944579830912990ebe1d78a6d06062bca1d7c30706022a1a110c87104420baa1bac4251c7a3a721accc97090a31b214acc31069231b2114c9030b9a2a7207dc4f301f5089e10f873680e301c4384414797fe305c5d6895b194e302a07dc4310f6100161f780048193130c20481cd0346355c12782870d1a1fac07d8ee2800b0a4400280c90bf603564d982e510f1032606484c30aa60a4420481cd034633dc39b8013035e001406a8146844712bc35b883a82bf1fb437184c081ab0a1c346801f045206ac06a8465155a1fb40498f5f16021b8c3b18f56828f032426185530522102467b8737035e0014148801f028e1ad411182e51482287c4fd815f1365088e46c8879114622ec0afc30309ca)))) (q (q (ReplayFast.packedGroup 6 0x19c1fc8005023a0e0c0af811915a9052e03383f902b6052c664818702c618540af81611aea02f446d817700060ebc0934177969e057c0b08d75095e05da0c3c5c90a8218820bbc0bd02c20bac64b899b18da121424c416f826e049a0b1c6070b921bd413b41618b921bd42a1864482bf181c2e4896c817b181c2e48c8b10522e1405e414b87f205060028cda8233138464584d90cd6077a073c49712d5019e033815b07f2001408c8cb7166e2afc6628a3f01ce09ac0d9896b164e2b540908b7d06722f3c65d830f1981046636986db09d2139406680e712d62c9c56a812116fa0ce40a540e7986e058a066c0051316072462c406787f233241fc806719da17dc56b40b389b205047f586f904b21e52054c4ad0b0e13fc09c81d3019a1e7c0cf82650df1019e1fc815b000a336c05485c116fa039c46d8a5b19da2d3c56b8c9718da30c418381b304d61214212840d00ce335479a876f0166266c1a1812108e62192073cb7d0b8215041b18bdf095a176c61a8f630dd619ec31484211f9a0ec463d8de8815300141fc815b19b6039c46d8a5b19da2d3c41b8ad7106a325c6728c6d1f6e06cc13581190b5e121421280a900cf019c25140e786c62f7c62a81370a122d3c64b899b19621a1421580e682b70fe40abc47914b5047608e8a4682ab25540ad851d0e61052e1ef8147912e30a4093cceb10ca049c672414592de294209fc2bb14b104f62af824906a904ce35988050cca04b6642898d17ae329c65141278a6e104a071c3c901c61fcc5c4411d967a0b7c46e40ef8c2a03bc0c2406b877e01aa088c819022226fc28d82e310ad02ce284887108b102a61ba8e9d0ede1bf405480b3081a066a077c5430af903462e580ee815717dc3bb8aba814306bc187407980f231aa03dc50300f5025e64187bf190102061fe82010dfd01e64258bf703da314a021c0430bee17ac4d64077931a2f5c65c8ca311be32140c4816080df3dec261846502dd00d60f18034800b0cc4002406b887a13d428a8186804f189401340358d4a0742013c8971e0100166f0800480231bd42ff82e71b160f1a002c0271ef6102426183f9000a1a042a980111efa1c6c05d8d2700d600d42d2806f0b4e1a9403b81bb05ea339c4808509016a0ab448a40778d4a10242618553039a051413283fa80d7130c2a987511062232c3958353045d00d6002802700223dec05d8f7d07f2102426180350d4a01ac0dd82f519ce1c6c05a85091efa1a04073899a80d71a947be871b12d6130c0d784090d1a154c0e6800919ee004c6a5836d1b8219841418f5719d601e422087e3052900d61fc802700223df4002871b12d63dec05184c3035e102403582e9006a348404040358d0200d2035c96b035e1a042a98cf70e6e37043308035902a0aa432e852f0f5a317c45084168023009c7bd83f9000a154c008806b006a16942d3844900ee0e0419640779ef6112435280d10f4e1cea035c5530ea220c446582470e7500d60138f7b002200141fc80670d6a102426182870d1a154c01a807700d6025c22480a1037620ac36f828c814300d401385530d4e0c5c0a240978d4e009c7bd80bf0d6a130c204828707f21a3400285530b9e02840dd873b012e05ac31288971bde1d044048f030ee20a52050c027098610241fc80050aa600246a580a080ef1a9c35a840909860a1c5938ad50d9610dc19a82731b261f12035cf7b0146130c0d788150cba124c03b4035804e3dec00880bf0d6a0fe414380050aa622bc035803501561cec18e86b5115e12e42e784430cd604fc31780c58c0a0f1412f40ab804e0fe42618409000a154c67b873701432f941818ad680d71ad445784b90812130c5938ad500d606ec3ab873a80d7102426180d1039a33dc35286490b9e18ba01acf7b00ce1ad405184c3035e205432e807680230fe40138287000a154c00885a7035a154c2d386a500de16947bd8409050e030c2a58df719ce052c4808915026600d448385110a1207846aa8f27034d00d62a58f7b04c20e045aa4011804e3dec20483f9000a154c03580db1b8a028400885f31062232c4758cc517c2265c6348035015632b2050c0271ef6102403580db1b8a0202047c08f17c900462a9828719ba0ba47bd801112d6028c26181af08121a3414188150a5a1974050882b0d9233aa050c96b115e01de4cc8c6c80d70fe40138f7b0812130c00280c300ee06ec1308465010202840358f690fd225ea050c5530bd220c40f388ca81030fe40028081011f0c144cd408187f200145f2406b89863dec17480c3035e0a1c14188150a5a01ac67586051dfd01de0138f7b01860fe426181af08120a1c0028553039a002467b875103461cdc6e0866108ba01ae40a8f570a5e0d0c0af89070d4a3392013c3ef07f211f469083f9004e11ec2a9806b1bc20202035c47b00ee00141fc8067004e154c0358563122a023c4798a5b060206dc2da8cc5192636dc2728425109a30bc39a80a30f0a156474e408f83ba10d4195406b800a0fe423d802700ee019c2d284470b6a023c37a804515ae2f9403583df091611fc675408f800a0fe4676407780ee009c1fc80051bce1a94035407788f601dc0aa8622810334142d34077800a0fe41e9802708f6020403b8563018a154c465806f0b4e370434084e9057e0aa415e83b70f5a0dcc04780a111e6) (q (ReplayFast.packedGroup 6 0x344010825d0c3e042c451886301aa23a410a8a70807b00bc04680110e86007c33f806b008e02a400581bf035e028c04c803d00a21b9c300832112ba1cdc58c83310085014601e802f011a00443a1801f0cfe01ac02380a9001606bc051809912ba02cc19880511632010e0218c7900fa239c3cb82c90105014614380cc80872a4404986b310161c342af849500f100f6008801f00d6011c01780a90016071c0df8099019e20bc068803d0c0202ca01ec743163206ac54886b300a2010c402880b14061f9438682e5007902c641f88aa802301ac01780a90016023404c801114fe12d429280b10dce1bac300831f06262d6c3308331017902c625a80b100d600bc0058099011a004402380a9038e06fc14380db0166038c05d8efb0662239c06686610181038e17588970132149453f8a3901a2174425f81830cc2169452d8937157502ce2a180b3011d036e25a80b10022011c01780a9001606fc046835712520cc445740b180d60234008802f001602a402380b10dce0fda05ec8970c4a026405e8e450f6102c604c82870162033433040b18132149453f80a30d1a02c40728871101e31b2058c0990a4a29fc0e381bf050e296c05880bb1df602cc06080cd86261fea060ca7f0a4a225c175864d0fde33246768ad701e230c205ec5110a120302059c1c7017615d4555824a81630264143864b1472034425c80b30c4a02f2008c06b008e00bc054800b038e06fc0468099019e20bc061836314723da4467852501a2198400884830e0a113c37580b0802300bc00580a9038e011c06188cf00d602340df882f06c6033c04c8dd314b6033437386010ad23a3c0108321084218941d580ff1ab60042066c02f0016026404680a9037e011c06780d10cc2030c0e38efb0199034614381d8819b00bc00580a9037e011c1b58b85011a01ac0e3882f1ed2030c46780990a4a033c51c836301621c141ca88ab112e3324676899b11de054461840b18a22142404786250199023e73d80b280d7011c01780a90016071c0df80a3011a0264058808f01a202ec1a58929119e007c035813708d204a458089610e8619fc3598805100e1eac5bc8aa30699034630681c701320a1c443864b1472036c33486bf0e86007c27d8dc5115e02cc3598b191016010c38686d7103612840c28abb0785023e058800b008e00bc05481c7037e023404c808f01760d2c49488cf12d601ac2888509026e11a433086251852033644b80c19bd605ba047c1c7050e221c3258a3901b619a435f860d013213ec6e284b9115e25ac04780b30c4a30a405ec8971bca049a059ceff1dc502c600583610c1a011c01780a9038e06fc04c80cf06d2103c27f83a11f1e0fd2021c6b3100e19fc02182e50a16088c2af4043820e010c15440a9898600ba04fc6fb047902660e184c2811b002c01780470d420a1c0688886808f3dec017400b87de00bc005871b18863dec0518005008e158c2d38cdb0a4e05c435988050f5632e464286f118b5011e0028c4302aa3dec05d871b0146130c0d78409039a33dc39b8327008e336c00f852702e21acc3b688050bd21eac41685f1079a37fc0cc845518dd011e19385a719b6149c0b8876d0cc61074099400b8662002a008c5d3008d002e0178f7b01460a1c002800b087e221c34780110ac61cc445785a7190a316c6388cda80ef0b94511406d942a0b944594011800a00bc26184091ef6002c232843f0022028c0368cdb0c5a01da036c2871ef6221c33684650132370c373806d058e2d6c28a8ca4802306ec06180a3011a1fa424180768017130c0d78409050e00140e68cdd049e004c67b81a307fe077c39b866d0cd21a3c19387990152255404f8011079a336c00f800b0abd027e4aa8789013d02a63cc84ff035239fc24185a7159232e44c68cd919b613a42fb87c8813f169c66d800b008902161b180c1030500be148802e80e3062c091406d84b609cc1264067938e055a026c6a705250116159855e807b13bc27c829b07160f5444f402f87de00bc03380f5138e1294054819d007100be03380cd007a00bc1b8806714ee019c066803d005e01b400f8005008a353440287e51ad2057c0c3874302c2058c6928a69169218542af809f0a6e113410887370e59011603380cd007a00bc00282e1023a02c46b4815f010900be02280bd039600bc2c38f8f10cd00f60338a77007a137408c80cd0206019c02682e101c630dc1b8404d807a137408c80cd00ce0dc40338c37022100f6033807100da0464066801f007a12245be87430d6620143d5804d05c229bc2fb813e809b0d842f48043136616542fb80b3053d00f6033807100da0464066801f009a04746a6880b0e1a29bc4e6813f16361cb455d80f100060c4c30a8b05007a053208ec2e1060e26ca026c06d003e04fc3f080b1139a0d546a68b23162e1cdc402853f009a08441de8d25068625f40d78594816301b400f82e1145a287c349853f027a12540fd80b102422432038c0670232033400f8c3700e22f7c09b8b010912050c08e82e106a9047629f8a2c8233019c07ac0051ad103364e3806780ce0b140ad40a986c2183435380f5094a21fc0ce817c80e312b45ef83630c1a179c2c384ff16fa13645ca8fcd00e202a40ba8da907d5019e1fc800500ce052c08c80e7029e072456a815f196e139406641198296) (ReplayFast.packedGroup 6 0x13c04c8579011e08ac3da800300ca0b5c06e40658c1a03841b283611c8a14ec2a283bf070e0d02027c0050006034c0b34035800600d400282db01a6045201ac4db0f6a1b2c2c0803500060b6c00281b0806b1ed426d86cb0b0203bc001808f0b7201bc3f8880705b60014606879280070f7c01a80030f6a1b2c04784db0e06013c1a284110b8a049403285810c02172c045840303e209ac05040658b8a04947b88579011e1bcc19184110d9e1b4c4a4843f0a5e34345ac87d105021a64138806500f613ac2128bf880f70b64049406585b22292027c4db0af21ed436587030c1a013c032823b087d01962bc87b509b61b2c381860d0d0e056401a8003011e2d24216807b09ca019203dcb2f01662702032cb0d016626ea027c035009e000c06e404f89b615e43da86cb0e0618340ac823b009e2dc407d82d90199013e2bc84db0f6a1b2c381860d04761a1c02781b10b8e0b64161404f811e08542e284db0f6a1b2c381860d0dae1b6c027809905a21d4c140861705e60c343a4404f811e02cc26d87b50d961c0c3068166806b000c3da86cb0af2023c11584db006a1c0c032804f02b21a1c306859f1102030411d80ab087e032405685c5017636943e882fd0a460312032c5790f6a025c1128344806b023c115857915aa013c054400380060f7c2bc87b50d961a24379807b0f81000e0b380030f6a136c365870307bd000e00180650f82023c0dc87b5045615e436b86db009e180c30480c904fe02f42988215006a0c3422f82f3014a1dfa01ac6090c06310401a40bd817a16d4066ca3b09ca2862064c8810b6a02b2062cbb509ca2f22056c9ef09ca27a201ac08f03721b5c298803504721d9c052cdd50d3a0612032c00315aa18240524003811e06e43da822b0af2000c56a804f0c0602a405682aa8007000c2bc8159000a2d6416984108007023c0dc822b0af2000c0328403012e02b64e5821501da1f44134877d076a1f72032c579011e08ac00181b90c120014062853113961f6c1db80c900ca27a421880ec80cb1b3c36b86db09ca09f4151844b015a1114066806481930b4c06481b0819b276442c869b0ed22882064c08f03720b4c13580ed017503165b88f4f09ca2b0a060c579011e08ac0018bb709ca2f2a05ecc6309ca32fa05dcb5109ca2d4a05bc00507d102ce13581b50b6a03b2047c5790f82023c19440ab91122eca052c8f304ce139405240a9977613945e7404f809e000a04cc9d309ca276204bc09710ee2eaa04bc4e50b75024e45288b0811f09cc69887c4810b1724042408d800a273416a89e4810700145c182d9145901f664a8b8080f315d46ed4077895e33ec499406f8bee2aea036c1c3026901ae0e281bd003501a60fb820d1c4501463738d1a808f0dfc25b4045800a034a01ec385075500d610a82390c361c2a017c30b0155004e2a1860d04bd0046217835d06de116a005c2f70e890026793813a800b0014353802f050e39ac76f4005801200bc2048f7b001602ec3ba80050b861882002c02f00123dec00580bb09861a9400285c11e860dfc7834005805e3dec00580bb0e363df405180090b8a102426186a5000a0cc466d873102e2004c00881bb05ea04dc62d80351b62105a01ac7a90f7604b465c4011800a262400f87871bce0042009c005005e00242e28f7b00161c6c1988cdb02e23df439884090176130c35282870d1a1b240b580130e56181419e84ce8027007c00981cd19ee3d2439b841d0f3200461938044801700bc7bd8009050e00d2004c4b5005e002c7be84c3050e3dec05f81df0022007c350868f0cd619a433680a300761ad401e86b310161c340048365013206fc068804700a22a4419880690452022c0c28abb082101a65488b190d66202c38688050f56157c03c8dff00d20b9446440698a7a0c0c49340518c02023a023c0bf0f861acc405870d100a1eac0518503084e1834748818d0eae12e458c805507d6102c1c88341076621240cc8ab116f21394388818501fa2aec64e4009802200bc0058f7d050e3dec05f81df0d1e007c35a86a1007a1acc40287ab0cd6028c002806d0b9e002439d806f0972011c06286251e3a06146ff8096808f02dc5bc4009800a00bc008800b1efa1ad403684c3050e3dec05f81df0d4200f400f868f014600ec67b873700121e2402880c916610026017800b09863dec01d8cf70e6e002405180111efa0a1c05f81df0d1e007c35a86a1007a1acc40287ab000a01b40cc85cf0cd619b4023878700a2139403484190192145c294406989722ae43188ef280a3125435988050f56157c6ff807705f5011e2e7803d0902180c03484b914622aac3a6404383ee3b42008c02f00163df41438f7b017e077c35080050022164c66d4011801600bc7be86b509860a1c7bd80bf03be1a8401e803b000a00444678cda807b0fbc4574011805e002c7be8f7b098600ec14380bf002206fc01e8efb0dce3a3c18b82ce807b130c00881bf1efa0a1c7bd80bf03be1a8414c82af007a1b9c30085691d1e00841908625112e390c73d8ef11dee3a5c0878697046500f67be84c301a20a1c7bd80bf03be1a8433586690d6a1a34287808f0972189444b8a9910ca3bd2008cf7d050e3dec05f81df0d420502005c011003e011c01780a90016071c04c803d0c0e1bd42e488cf1d1e02ec048831f1472))) (q (q (ReplayFast.packedGroup 6 0x1c8c026808b000a1c6c03d83ef008204d40368f43035e0d5c30c8013093a2d945d28a7d172600cc030826b0616027a009c3570c32000c33f8b7d00262a845d28a7d004e00ba009c3c1002501063918005009a053c0208b9880d71c8c035408f84a60172046c0850105022e04280050e4602dc573408585c21c8c169804c81071c8c05b8b4e80f7003c032407980f21c8c6584079946e001416d8b8a80ef0cdc19f85a280ab03cc00d82650b3100360228a488013002406b80c300ee10cc7a1857280130d8c22b81c7037e002402a800c80ef0d8c68b805511dd01be03b805d0cc101a618d83331f5d019e2028c9680bf0d4c0c64043869209bc021405b80b607bc0fa8e0880b7381c1038e74809709142624035806a15ca021c4eb0225006600c88448073137c19740338bea03c2016c1c7119d007e0348e3703ea3b62008c289012a19e4337867b0dd21b9c6818011100204e424f80d8801b003425584ad11dd0036256800d046a12b4016801f0066010c02088de805b00140218045007212a424d84ad0906016c45f88411126181c2e48c8b09c216f41b186ad0d2a19c401688c30d66102c20d8805101a229c1bb852b0096222a02dc045007212a424d84ad09061a4c359880d06ee237c30385c9191613842de83630ce200b420589c700971bd42ef8d8b09b61e342904043895a010c57e888a808712b414c804b0c0e021201cc4ad095212ac021400d895212ac2568043095a01ec24184ad00b6238c6b9880b0e1a20141de85ad001a12ac1b180390c02150c0c181af10c60e840338363095a0be41e5884710f217dc078830b04d608f4456805f10bd016e00684ad022e01ea006c49b095a232425684830d2601e4045808309060034359880b0e1a0034256848310c622b409788e911c601bc1af805b0c2221e2041c4ad00f2020a045c00d0d261acc405870d03da020e474861711c501e6241800d0d261acc406837710161c3440283e70952126c25680790bea139c4688ca90a0e23a43c680830d8615c4657855f076621e411b857a810712b403d4079895a01e403dc04511bd01e62568b7d1159015e35984e700ad0156081806b05b2296a021c005050a235a012c043000a2e4c0128078809700140698576804b0094025800500d62e644f287b90f6608b40f88f71173e19bc25581af010604345bb80a30de21ebc18887251a1a2e942b18a7c804b001403d8054800f00940df80070f860eb47a1407b80f23a4c02587b90f66075c41981f10cde19ac0e381bf021a028c700807b11ca09b405f8343000a2d940418a7d16ee250c212818902c901ee0518005093a2d944f28083174a29f45cf8b770b5e1bc448e80f080f3012c0028ae905be0232025c0051139010e0278043009623ba035c00500ab2e9c027c0050919010e002848d0096010c026c005174d010e02582d905ba296a01ec03d05ba0b64485403d800a250417288f4807338e401c403386c61862016c02104da0d4419d803c804f2e945cf861717410096012893912a6181c1b3802702fe03dc2ba4027804e00944a985471b7a001c0f2875c804f35b401c883314b500964198d6d0072296c0cb8d6d0072341c4198897000e009c0f982630049009e003825904aa07aa012c025004e390c0fe8ec2804f082c0ff8e1c804b3c0471a82051d71001e0038025068e0602012c347073a0d9c1c68007043215d448980f30065001e0128007006215d417683991dad0096013856d0ace0d5c1b183610042001c735848710661a243e1806b1e8600b40cf84a507320e3405b81db0eca225c67280311cd6009408f80df033a114425e850f0afe013402a4025912e33942318025097a15fa012c025009e023c1eb8e5d0b06396a016c265000e009c3e181a1033e03ac735836310660d5c7a188db00420d84035856d0ace0e641a184a5090e00b429283af0342067c07586251b822aac2358e8b07661ae400182bd069e30c41ee8cc9081a33b2016cf8107d1009e735848708e6189400380310aea01e40c180270dce265421040278d1220cc0188e6b090e0084239800700f215d47338183005a12941d3837d1b663d0c01386a700f60fa444b8042804f1b84018801b1b663d44238802700f7051467240278062006c0d0802d1cd6009c44b82cd008501560458f10804f00c400d81a11cd60b341f440078062009c03d856d06c60d8473584871066001c02a40259cca025c7868e6f004a3982003c39d071a0e6421d8017002a39ac0798d8d012602e4494858d09aa026425e8625000e15fc1f4889701160fbc0264007800e339204cc273043a0932003c0991cf2001a04cc00d04ae01f47ca8ae0800f189446683e11f2e001a04bcee71e32162c784404d809a013c047840d07ae2e8c6e78a56812703cc69c408f9dd2160c785408b9de23a5c78c8e6105720f5c5b1407b804e0e6400b80150062182c0198d2b09b1013648d8a3e804f00840798015094a39ac0268473090e00c4419806509b2357c307891307260fa4018806509b2158c31280171cd601346728897004e0f3c6d9804394b6010c2d78b4a80873bc47818e611e2207541ec8b62804f019426c8563112e18941228a5b0086009c0f78ef0808708240214065802e0054695404f941616bc61740359e86037a001c7c1000a000c069803516fa059a01ac005006a) (ReplayFast.packedGroup 6 0x12941c08d3507de144c6b7401b800e099400982db05b21714477807b003e34d400d86790196043200fc0051bc2001c00982db05b21714477800b007e099438d807b000217040808515001e2d6c00f810d0146007200fc67b0cde03a403b8596803b232c6368cc9192e266c5f28425090a18fa00dc3810e65004664b8ad704d61f52005c315000f001c000801305b60b64042872311de002c0078b4e8017002c00982db05b21c8c477800700023784042831b002212942c782591a6900463c182690b4a173c6728dfb03aa12940958049073e0e8c1cb86b91a82039c12c8b4f054e164c18f81af1a7e094c037820f00a203ac663875b1aea370444b864c8017004c16d82d90e4623bc0038001011a003c005831a801f031c038400b8026001c16d8de100021c8c16c88ef000a019c04685d9001607e438d800f0b2617046728259002607540018de105b600140338007000233b46368cc91336325c56b8683084a12142fb830b02360e5431984671cee34bc3d282b10b0a3ce2007c5d9001607e4284871b000610540478dc119da31b466d8cc913362f9464b8425090a17cc18282811e72046c426853107360e846188f6519d5002e2ec8514800f1d2400340098eb215cc0dd8d2a800f023400380010016003c6f085cf00260b6c0048ce505b223bc34680050202199c00880cb1fd2031c18f80350aea19f43738357054a204a008c0051bc2004c16d82d911de040433385d9021215ac2b281c71e8606fc67684a50c6e0df423b83b30a2615544558cea801f004c16d8de119da004c16d82d911de023400380010b4a003c2ec85c10022028c06580c7063609a40478775002b370420a800318da336c5f28cc9133617cc1f683050fde0aa431a87ad0c2a1bc469a8c9680230234086801305b60b6447781090c8200042e087830e5e131401b805311aa205c38a899a801f004c16d82d90e3623ba005c01305b60b64477808d000e0004337800b0d46164438d801305b60b6447785a5021a0a9c2ec831b063e170405180cb035e094c37386f919d6336c4e587d9192e31b469b8cc88017004c16d8de119da02346f080010b9e004c16d8009000a1aa423784750b260b64477866f0e4216946368ad71336043415385d90d0613b413585f706160bbc2b583a90816108411086fc800f026c0428091000e085c04140078122027404d800f002a000400982d9010a1344086888b039e03cc00385651c35001e00287230b821aa2000c01305b6001400081f703de07a40ea82b5000e002c008807d003e3be401882ef00421c8c12c8ce5118e00bc086801a802300040fb81e900260ad4003800b057207bc00282570eaa3a0c17782f1000207dc0f780130572095c74181e9056a002c3aa803103aa0b6c00280f90202129c0178ce48017332c12b8ebc800f004c00082b903d207dc16d8085000a001c3ae8e7305de04243918b4e800f004c00082b503aa07dc16d8005011a07040dd800700fa007c17787230042043467280471a55001e0dd81c1002600040ea82db05b2001400382570eaa0bbc391810d11de339402a82c0800f06ec0e0801300020ae40fa81f71c1a0084009800103aa0b6c3918ce51a560dfc132859c8003001c1068ea5000e01243aa879b041a094c000822b048a004472c4001800e01243aa825300160d1c3a4800080371364080400180260b6c6f0800700921d54005820d04b21a5c00e879b00363b1403e8d8700020b64042800511de00a43358aab10d6225c08685d508c100a60148131198e076c40481cb049e19dc603810c805321ac44b810d00f624ba00ec2590cde19e446387b31556225a00dc05d00b203aa008c007003a0124005801f02f2004c106807d0f360b64002807f00c639a40a7815300763a6c39c84cb00ba03ac66f831f002205a2005c00700920102003c0071c56004c002808d0016042466582ef04ae01f2005c08d000e38ac00982db05b21c8c47780531bc2001438086f70016031c15282ef00fa0c6400d80731f72090c229841f00520bfc26b82650a263bc47778897005e1422014c21b16b5006e767801305b63964034825d1d8a08c456b400b8e021ba40038ea500260b6c3918e69001639640b9815d1335002e046810d051619e438080071c56004c16d82d90e4623bc029807b0036002c18d8275125a012a005c08d00260b6c16c80071c561c8c477807b00a60434145801b0cf219bc37486e71bc2021418c8ecf0052002c132859b1de20f6c44b40299cd23a9474d816d0112133401483531db900ce0098723006500be2528213070235743ba4007800e1c8c017872300260b6c6f08ced00260b6c16c872311de014c2da85af19ca029c03d83471666336a003c72300260b6c16c88ef0082007c3aa8de1005e01ec02684a500c2001c2d34061870209642ce404d80260adc70380050201010612b875480670b6c5a7402f80260b6c0428b4e804f1c8c47740258b92181c03d802d0f21004e0458723009a004c0138135038e172401680650049009e391804d000a009a009c723009a0014009802781a62e62009c02701161c8c0268135038e01b40358013018e0c8c03a8e02802700140098942804f1c8c026808b026a06fc0e38005002601ac1b0807b1a5613c42ba894300f600140638721020a140c038816d020205ec3a2401380d6)) (q (ReplayFast.packedGroup 5 0x44d9804f145a0c2c38d807b004a287c3e18a59084a18645b786bb031e10a2006c0b7000e04d40df81c7000a002c45c800900021aac006801706ae18640168a591366013c48685f70e36041450f84290aba27ea007c00b016e000447e871b071100360008a671a5600f4431400b80020114524800b016e000409a81c7037e065c0068a5514a2013c38d807b004a34ac50f87c30aea29641be8439092215ba006c00d0206013a006c5430c02001405b8135037e065c57c80090cce071c005800110c61c6c03d80251a561f0c77d8a5900be02c443781fb136628344138a1f07c612441858056801700040574009816e01b4003c0010019000e52d80019cd60214019801300020b6c16c80268003002c0028009000e00046f0801305b61c8c03d85cf19ca04042c981d507de3324001850719da003c1ca82570021003e00982db1bc21c8c000800b0e36002467285cf0b26001c1f78cc919da2b5c1358c6d192e12140ea82571d95000e00982db0002002c004872319ca00540ea851900320e9400185150101000e0098005000e002c03d8101000200246f087230b9e0b6c67281d50b26003c00a851900320e9401583a107360e5438d80030aa61a3416c81bf0aca071c2b48f43064a006c2888e291db63b9410380871d9a008c23683d10a09006e28c86a90ce622ac33085151b06051a00cc5151dd5005638d872307de0d64664400b800e0c54000800700260b6c7b8800919ca07546f085cf0b26099412e8cc7112e21947634009800e006c2a4800904ca34d2004c00500260b6c16c85c511de01ec000810100e2001c002800b0002004c16d82d90b8a23bc01f8de100f60404007801b0a921c6c2e085a5014633b400a8001003a0e6c1ca801305b60b642e288ef074a3784003803f19da032c002851500f6040400d854900b60ae400880090032142440f8e28803b004c16d82d90b8a23bc0028195003a004c16d8de10002001c16c85c511de002c01f871b014633b42e08cdb0be6032c002851500f604040078b5b003615242d28397073e3a2c00f80190292064c13c8c31084606bc0218c6c803f000400982db1bc2001c16c85c511de002c01f871b014633b42e08cdb0be6001403d8101001e01e46368cc9133600e45f2401d80260b6c6f08001000e0b642e288ef001600fc38d80a319da1704002807b0202003c00d85490b4a005613480148037001c01f801b00260b6c2e280051bc2002c00085c105b223bc03d801f0202003c675871b016a019c4658dc1082a169466d8531003a028c086810904f606bc7e8401d9bc2004c16d801c803f006c003826500260b6c16c85c511de) (ReplayFast.packedGroup 0 0x1c8c0018001015e00342748519001e02dc0038135037e001400588b90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26702 : (runProg 6 (evenMask 217) (s26702,get4 s26702 0) p26702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h80 h84 h87 h94 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26702 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z984 28),(R Z5140 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),(R Z6733 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4792,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5803,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7226,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4914 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1507 62),Z5369,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3322,Z7732,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z5037,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1799 100),Z5479,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2622,Z6436,Z2622,Z2622⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R Z5158 u84 84),Z1056,Z1056⟩,⟨(R (R Z2080 u72 72) u103 103),Z5743,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u87 Z2858 87),Z6807,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u65 Z431 65),Z4820,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),Z5273,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2273 100),(R (R Z5822 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3048 121),Z7396,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z576,Z4935,Z576,Z576⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5388,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R Z2475 u64 64),Z6108,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3376⟩,⟨⟨(R u65 Z845 65),(R Z5059 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1861 100),(R (R Z5505 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2664,Z6492,Z2664,Z2664⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z2131,Z5762,Z2131,Z2131⟩,⟨Z2923,Z6878,Z2923,Z2923⟩⟩,⟨⟨Z473,Z4871,Z473,Z473⟩,⟨Z1379,(R (R Z5297 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2304,Z5848,Z2304,Z2304⟩,⟨Z3124,Z7564,Z3124,Z3124⟩⟩,⟨⟨Z635,Z4964,Z635,Z635⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3452⟩,⟨⟨Z907,(R Z5081 u84 84),Z907,Z907⟩,⟨Z1903,(R (R Z5558 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u100 Z2695 100),Z6600,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3738⟩⟩,⟨⟨⟨Z267,(R Z4766 u84 84),Z267,Z267⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5198,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2188,(R (R Z5782 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u57 Z2947 57),Z7036,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z492,Z4895,Z492,Z492⟩,⟨(R u28 Z1409 28),Z5322,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2356 62),Z5866,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3197 126),Z7621,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z675,Z5013,Z675,Z675⟩,⟨(R u100 Z1750 100),Z5461,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2585,(R Z6324 u80 80),Z2585,Z2585⟩,Z3521⟩,⟨⟨Z958,(R Z5099 u84 84),Z958,Z958⟩,⟨Z1949,Z5584,Z1949,Z1949⟩,⟨Z2767,Z6680,Z2767,Z2767⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z988 28),(R Z5145 u84 84),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1997 7),Z5729,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),Z6753,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4797,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z5809,Z2246,Z2246⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,(R Z4918 u84 84),Z551,Z551⟩,⟨(R u62 Z1519 62),Z5374,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2402,Z6032,Z2402,Z2402⟩,⟨Z3328,Z7825,Z3328,Z3328⟩⟩,⟨⟨Z771,Z5044,Z771,Z771⟩,⟨(R u100 Z1846 100),Z5486,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2631,Z6443,Z2631,Z2631⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4309 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u69 69),(R Z5162 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2093 57),Z5747,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2882,Z6815,Z2882,Z2882⟩⟩,⟨⟨Z450,Z4854,Z450,Z450⟩,⟨(R (R Z1337 u92 92) u94 94),Z5278,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2279 100),Z5833,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3069 u127 127),(R Z7488 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z596 u92 92),Z4942,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1668 1),Z5394,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2504 u80 80),Z6168,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3386⟩,⟨⟨(R u65 Z853 65),(R Z5067 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1866 100),Z5532,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2668,Z6516,Z2668,Z2668⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R Z4751 u84 84),Z141,Z141⟩,⟨Z1118,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨Z2151,Z5768,Z2151,Z2151⟩,⟨Z2930,Z6905,Z2930,Z2930⟩⟩,⟨⟨Z479,(R (R Z4875 u63 63) u127 127),Z479,Z479⟩,⟨(R Z1389 u92 92),(R (R Z5302 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2316,(R (R Z5852 u63 63) u127 127),Z2316,Z2316⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7581,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4974,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1729,(R (R Z5414 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6244,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3469⟩,⟨⟨(R Z911 u84 84),(R Z5085 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5567,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u100 Z2704 100),Z6620,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3759⟩⟩,⟨⟨⟨Z271,Z4773,Z271,Z271⟩,⟨Z1182,Z5204,Z1182,Z1182⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨(R u121 Z2954 121),Z7105,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,(R (R Z4900 u63 63) u127 127),Z515,Z515⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5326 u63 63) u127 127),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2364 62),(R (R Z5870 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3202 126),Z7626,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z685,Z5018,Z685,Z685⟩,⟨Z1755,Z5465,Z1755,Z1755⟩,⟨Z2599,(R Z6340 u80 80),Z2599,Z2599⟩,Z3531⟩,⟨⟨(R u28 Z972 28),(R Z5105 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,Z5709,Z1957,Z1957⟩,⟨Z2772,Z6704,Z2772,Z2772⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5149 u84 84),Z1023,Z1023⟩,⟨(R Z2053 u36 36),Z5733,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),(R Z6791 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5264,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R (R Z5813 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u57 Z3020 57),Z7267,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,Z4922,Z555,Z555⟩,⟨(R (R Z1579 u23 23) u63 63),Z5378,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6048,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3341,Z7842,Z3341,Z3341⟩⟩,⟨⟨Z811,(R (R Z5050 u63 63) u127 127),Z811,Z811⟩,⟨(R u100 Z1850 100),Z5491,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2644,Z6460,Z2644,Z2644⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5166 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z6835,Z2897,Z2897⟩⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨(R u28 Z1342 28),Z5288,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u100 Z2285 100),(R (R Z5837 u63 63) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u28 Z3091 28),Z7499,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z606,Z4949,Z606,Z606⟩,⟨(R u65 Z1692 65),Z5398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6184,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3413⟩,⟨⟨Z869,(R Z5071 u84 84),Z869,Z869⟩,⟨(R u100 Z1870 100),Z5544,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2675,Z6532,Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4757 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1128 u94 94),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2161,Z5772,Z2161,Z2161⟩,⟨(R u57 Z2938 57),Z6919,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z483,Z4883,Z483,Z483⟩,⟨Z1393,(R (R Z5309 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2342,Z5857,Z2342,Z2342⟩,⟨(R u62 Z3183 62),Z7587,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨(R Z1735 u36 36),Z5421,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2551 121),Z6268,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3481⟩,⟨⟨Z915,(R Z5091 u84 84),Z915,Z915⟩,⟨Z1924,(R (R Z5571 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2723,Z6640,Z2723,Z2723⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4778,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5208,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2230,Z5793,Z2230,Z2230⟩,⟨(R u121 Z2958 121),(R Z7200 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,(R Z4904 u84 84),Z522,Z522⟩,⟨Z1461,Z5337,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z5890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),Z7632,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5028 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨Z2608,Z6395,Z2608,Z2608⟩,Z3566⟩,⟨⟨Z976,(R Z5109 u84 84),Z976,Z976⟩,⟨Z1974,Z5713,Z1974,Z1974⟩,⟨(R u62 Z2781 62),Z6713,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),(R Z5153 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u100 Z2067 100),(R (R Z5737 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2849 u23 23) u63 63),Z6803,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4810,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5268,Z1288,Z1288⟩,⟨Z2269,Z5817,Z2269,Z2269⟩,⟨(R u57 Z3033 57),(R Z7294 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4931,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1641 96),Z5382,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3357,Z7848,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5055 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1857 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2660,Z6476,Z2660,Z2660⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4733 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z5173 u84 84),Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z5758,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z6857,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z467,Z4866,Z467,Z467⟩,⟨(R u28 Z1349 28),Z5292,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2291,(R (R Z5842 u63 63) u127 127),Z2291,Z2291⟩,⟨(R Z3119 u92 92),Z7521,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨(R u65 Z1700 65),(R (R Z5402 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6208,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3427⟩,⟨⟨Z882,(R Z5077 u84 84),Z882,Z882⟩,⟨Z1888,Z5548,Z1888,Z1888⟩,⟨Z2684,Z6584,Z2684,Z2684⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4761 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨(R u57 Z2943 57),Z6969,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z487,(R (R Z4888 u63 63) u127 127),Z487,Z487⟩,⟨(R u28 Z1402 28),Z5316,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2347,(R (R Z5861 u63 63) u127 127),Z2347,Z2347⟩,⟨(R u62 Z3192 62),Z7603,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z658,Z5009,Z658,Z658⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨Z2572,(R Z6300 u80 80),Z2572,Z2572⟩,Z3505⟩,⟨⟨(R Z940 u23 23),(R Z5095 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1931,Z5577,Z1931,Z1931⟩,⟨Z2741,Z6660,Z2741,Z2741⟩,Z3782⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4783 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1223 96),Z5219,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,⟨(R u121 Z2962 121),Z7220,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4910 u84 84),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1487,Z5364,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z5942,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3317,Z7703,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z5033,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),Z5474,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2613,Z6420,Z2613,Z2613⟩,Z3582⟩,⟨⟨Z980,(R Z5113 u84 84),Z980,Z980⟩,⟨(R u7 Z1984 7),Z5718,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2789 62),Z6725,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z985 28),(R Z5141 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1993 7),Z5725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2806 126),Z6744,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4793,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),Z5230,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7246,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z546,(R Z4915 u84 84),Z546,Z546⟩,⟨(R u62 Z1509 62),Z5370,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z6016,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3323,Z7817,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),Z5039,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R (R Z5480 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2623,Z6437,Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4181 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R Z5159 u84 84),Z1058,Z1058⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R u87 Z2864 87),Z6809,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨Z440,(R (R Z4825 u63 63) u127 127),Z440,Z440⟩,⟨Z1313,Z5274,Z1313,Z1313⟩,⟨(R u100 Z2276 100),(R (R Z5827 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3058 121),(R Z7408 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z4936 u63 63) u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R Z5389 u63 63) u127 127),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2477 u64 64),(R Z6112 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3382⟩,⟨⟨(R u65 Z847 65),(R Z5062 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1863 100),Z5506,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5178 u84 84),Z1108,Z1108⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨Z2925,Z6883,Z2925,Z2925⟩⟩,⟨⟨Z476,Z4872,Z476,Z476⟩,⟨Z1384,Z5299,Z1384,Z1384⟩,⟨Z2308,(R (R Z5849 u63 63) u127 127),Z2308,Z2308⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7566,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z644,(R (R Z4965 u63 63) u127 127),Z644,Z644⟩,⟨Z1712,(R (R Z5411 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6232,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3454⟩,⟨⟨Z908,(R Z5082 u84 84),Z908,Z908⟩,⟨Z1905,Z5559,Z1905,Z1905⟩,⟨(R u100 Z2698 100),Z6604,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3739⟩⟩,⟨⟨⟨Z268,(R (R (R Z4767 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5199,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7038 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4897 u63 63) u127 127),Z493,Z493⟩,⟨(R u28 Z1410 28),Z5323,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2358 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3198 126),Z7622,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z677,Z5014,Z677,Z677⟩,⟨(R u100 Z1752 100),Z5462,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2586,(R Z6328 u80 80),Z2586,Z2586⟩,Z3527⟩,⟨⟨(R u87 Z961 87),(R Z5100 u84 84),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1950,(R (R Z5585 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2769,Z6688,Z2769,Z2769⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z5146 u84 84),Z989,Z989⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u126 Z2813 126),Z6760,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R (R Z4798 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R (R Z5810 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7263,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4919 u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1520 62),Z5375,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2405,Z6040,Z2405,Z2405⟩,⟨Z3333,Z7826,Z3333,Z3333⟩⟩,⟨⟨(R Z779 u32 32),Z5045,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1847 100),(R (R Z5487 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2632,Z6444,Z2632,Z2632⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4311 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5163 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z6816,Z2884,Z2884⟩⟩,⟨⟨Z453,Z4855,Z453,Z453⟩,⟨(R Z1339 u94 94),Z5283,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2282 100),(R (R Z5834 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3071,Z7490,Z3071,Z3071⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4944,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z5395,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u80 80),(R Z6176 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3388⟩,⟨⟨(R u65 Z856 65),(R Z5068 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1867 100),Z5535,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2670,Z6520,Z2670,Z2670⟩,Z3708⟩⟩,⟨⟨⟨Z162,(R Z4752 u84 84),Z162,Z162⟩,⟨(R Z1124 u94 94),(R Z5183 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2154,Z5769,Z2154,Z2154⟩,⟨(R u57 Z2933 57),Z6909,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z480,Z4879,Z480,Z480⟩,⟨(R Z1390 u92 92),Z5304,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,Z5854,Z2318,Z2318⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7584,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4976,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1730,Z5415,Z1730,Z1730⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3470⟩,⟨⟨(R Z912 u84 84),(R Z5086 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5568,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u100 Z2706 100),Z6628,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3760⟩⟩,⟨⟨⟨Z290,Z4774,Z290,Z290⟩,⟨Z1195,Z5205,Z1195,Z1195⟩,⟨Z2212,(R (R Z5787 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u121 Z2955 121),Z7160,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4901,Z517,Z517⟩,⟨Z1447,Z5330,Z1447,Z1447⟩,⟨(R u62 Z2365 62),(R (R Z5871 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3207 126),Z7627,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5019,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨Z2602,(R Z6348 u80 80),Z2602,Z2602⟩,Z3534⟩,⟨⟨Z973,(R Z5106 u84 84),Z973,Z973⟩,⟨Z1971,Z5710,Z1971,Z1971⟩,⟨(R u62 Z2774 62),Z6705,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R Z5150 u84 84),Z1030,Z1030⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨Z2821,Z6793,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z418 65),Z4804,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5265,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z5814,Z2255,Z2255⟩,⟨(R u57 Z3021 57),Z7278,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4923,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1580 96),Z5379,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6052,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z5052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),(R (R Z5493 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2645,Z6464,Z2645,Z2645⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4707 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1080,(R Z5169 u84 84),Z1080,Z1080⟩,⟨(R u121 Z2117 121),Z5754,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2899 u64 64),Z6837,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z460,Z4862,Z460,Z460⟩,⟨(R u28 Z1344 28),Z5289,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2286 100),Z5839,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3092 u64 64),Z7500,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨(R u65 Z1694 65),Z5399,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6188,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3417⟩,⟨⟨Z875,(R (R (R Z5072 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨Z2677,Z6572,Z2677,Z2677⟩,Z3715⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4758 u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5187 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2162,(R (R Z5773 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u57 Z2939 57),(R Z6933 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,Z4885,Z484,Z484⟩,⟨(R u28 Z1396 28),Z5310,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2344,Z5858,Z2344,Z2344⟩,⟨(R u62 Z3189 62),Z7598,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨(R u100 Z1739 100),Z5424,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z6272,Z2560,Z2560⟩,Z3498⟩,⟨⟨(R Z916 u84 84),(R Z5092 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1925,Z5572,Z1925,Z1925⟩,⟨Z2735,Z6644,Z2735,Z2735⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4780,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5211,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2233,Z5794,Z2233,Z2233⟩,⟨(R u121 Z2959 121),Z7213,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z523,(R Z4905 u84 84),Z523,Z523⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨(R u126 Z2380 126),Z5906,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7683,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5029,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1779,Z5470,Z1779,Z1779⟩,⟨Z2610,Z6404,Z2610,Z2610⟩,Z3568⟩,⟨⟨Z977,(R Z5110 u84 84),Z977,Z977⟩,⟨Z1975,Z5714,Z1975,Z1975⟩,⟨(R u62 Z2783 62),Z6715,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3877,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 Z1051 87),(R Z5154 u84 84),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u100 Z2068 100),Z5739,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2850 u23 23) u63 63),Z6804,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4811,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5269,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2270 100),Z5818,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3034 57),Z7330,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4932,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5383,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2459,Z6076,Z2459,Z2459⟩,⟨Z3372,Z7849,Z3372,Z3372⟩⟩,⟨⟨Z833,(R (R Z5056 u63 63) u127 127),Z833,Z833⟩,⟨(R u100 Z1858 100),Z5499,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2661,Z6480,Z2661,Z2661⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4734,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5174 u84 84),Z1101,Z1101⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2910,Z6858,Z2910,Z2910⟩⟩,⟨⟨Z469,(R (R Z4867 u63 63) u127 127),Z469,Z469⟩,⟨Z1352,Z5294,Z1352,Z1352⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨(R Z3120 u92 92),Z7536,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z625,Z4956,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5405,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3428⟩,⟨⟨Z895,(R Z5078 u84 84),Z895,Z895⟩,⟨Z1893,Z5549,Z1893,Z1893⟩,⟨(R Z2689 u36 36),Z6588,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2185,(R (R Z5778 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u57 Z2944 57),Z6970,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z488,Z4890,Z488,Z488⟩,⟨(R u28 Z1403 28),Z5318,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2348,(R (R Z5862 u63 63) u127 127),Z2348,Z2348⟩,⟨(R u62 Z3193 62),Z7609,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z660,Z5010,Z660,Z660⟩,⟨Z1744,Z5457,Z1744,Z1744⟩,⟨Z2573,(R Z6304 u80 80),Z2573,Z2573⟩,Z3509⟩,⟨⟨(R Z942 u23 23),(R Z5096 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1937,(R (R Z5580 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2744,Z6664,Z2744,Z2744⟩,Z3783⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z4789,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4911 u84 84),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1495 u94 94),Z5365,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2388 126),Z5964,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3318,Z7723,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z5476,Z1791,Z1791⟩,⟨Z2617,Z6424,Z2617,Z2617⟩,Z3585⟩,⟨⟨(R u28 Z981 28),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1986 7),Z5721,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2790 62),Z6726,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R Z5142 u84 84),Z986,Z986⟩,⟨(R u7 Z1995 7),Z5726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R Z6749 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4795,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),Z5232,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2243,(R (R Z5806 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7258,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z548,(R Z4916 u84 84),Z548,Z548⟩,⟨(R u62 Z1510 62),(R (R Z5372 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2396,Z6020,Z2396,Z2396⟩,⟨Z3325,Z7821,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5481,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2625,Z6440,Z2625,Z2625⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4183 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1060 87),(R Z5160 u84 84),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6812,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z446,Z4849,Z446,Z446⟩,⟨Z1322,Z5275,Z1322,Z1322⟩,⟨(R u100 Z2277 100),(R (R Z5831 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z3059 121),(R Z7421 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4938,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1659,Z5390,Z1659,Z1659⟩,⟨(R Z2480 u64 64),Z6124,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3384⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1864 100),(R (R Z5507 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2666,Z6508,Z2666,Z2666⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4747,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5180 u84 84),Z1114,Z1114⟩,⟨Z2143,Z5766,Z2143,Z2143⟩,⟨Z2926,Z6888,Z2926,Z2926⟩⟩,⟨⟨Z477,Z4873,Z477,Z477⟩,⟨Z1387,Z5300,Z1387,Z1387⟩,⟨Z2310,Z5850,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7576,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4969,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1717,Z5412,Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R Z6236 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3456⟩,⟨⟨Z909,(R Z5083 u84 84),Z909,Z909⟩,⟨Z1914,(R (R Z5565 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u100 Z2700 100),Z6608,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3754⟩⟩,⟨⟨⟨Z269,Z4769,Z269,Z269⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5201,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨(R u121 Z2950 121),Z7055,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z503,Z4898,Z503,Z503⟩,⟨(R u28 Z1414 28),Z5324,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2360 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3200 126),Z7624,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z678,Z5015,Z678,Z678⟩,⟨(R u100 Z1753 100),(R (R Z5463 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2590,(R Z6332 u80 80),Z2590,Z2590⟩,Z3528⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1951,(R (R Z5586 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2770,Z6697,Z2770,Z2770⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z990 28),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2044,(R (R Z5731 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u126 Z2815 126),Z6762,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5261,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,Z5811,Z2249,Z2249⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7264,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z553,(R (R (R Z4920 u63 63) u84 84) u127 127),Z553,Z553⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R Z2425 u63 63),(R Z6044 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3335,Z7832,Z3335,Z3335⟩⟩,⟨⟨Z780,(R (R Z5046 u63 63) u127 127),Z780,Z780⟩,⟨(R u100 Z1848 100),Z5488,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2635,Z6448,Z2635,Z2635⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4365 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R (R Z5749 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2885,Z6817,Z2885,Z2885⟩⟩,⟨⟨Z456,(R (R Z4858 u63 63) u127 127),Z456,Z456⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5284 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2283 100),Z5835,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u28 Z3080 28),Z7497,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4945,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u1 Z1674 1),(R (R Z5396 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6180,Z2507,Z2507⟩,Z3390⟩,⟨⟨Z859,(R Z5069 u84 84),Z859,Z859⟩,⟨(R u100 Z1868 100),Z5540,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2671,Z6524,Z2671,Z2671⟩,Z3710⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4753 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1126 u94 94),(R Z5184 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,Z5770,Z2157,Z2157⟩,⟨(R u57 Z2935 57),Z6911,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z481,Z4881,Z481,Z481⟩,⟨(R Z1391 u92 92),Z5307,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7585,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4977,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1732,(R (R Z5416 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3471⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u69 69),Z5569,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u100 Z2709 100),Z6632,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3762⟩⟩,⟨⟨⟨Z291,Z4775,Z291,Z291⟩,⟨(R (R Z1203 u23 23) u32 32),Z5206,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2220,(R (R Z5788 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2956 121),Z7167,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R (R Z4902 u63 63) u127 127),Z518,Z518⟩,⟨Z1450,Z5333,Z1450,Z1450⟩,⟨(R u62 Z2367 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7628,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5020 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1757,Z5467,Z1757,Z1757⟩,⟨Z2605,Z6356,Z2605,Z2605⟩,Z3545⟩,⟨⟨Z974,(R Z5107 u84 84),Z974,Z974⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R u62 Z2777 62),Z6708,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5151 u84 84),Z1032,Z1032⟩,⟨(R Z2055 u36 36),Z5735,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,Z6795,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R (R Z5815 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u57 Z3022 57),Z7287,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4927,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5380,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6056,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3352,Z7844,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5053 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),Z5494,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2655,Z6468,Z2655,Z2655⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4729 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z5755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2900 u64 64),Z6838,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z461,Z4864,Z461,Z461⟩,⟨(R u28 Z1346 28),Z5290,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2287,Z5840,Z2287,Z2287⟩,⟨Z3114,Z7518,Z3114,Z3114⟩⟩,⟨⟨Z615,(R (R Z4951 u63 63) u127 127),Z615,Z615⟩,⟨(R u65 Z1695 65),Z5400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6192,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3422⟩,⟨⟨Z877,(R Z5073 u84 84),Z877,Z877⟩,⟨Z1879,Z5546,Z1879,Z1879⟩,⟨Z2679,Z6576,Z2679,Z2679⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4759 u84 84),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2175,Z5775,Z2175,Z2175⟩,⟨(R u57 Z2940 57),Z6951,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z485,Z4886,Z485,Z485⟩,⟨(R u28 Z1397 28),(R (R Z5311 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2345,(R (R Z5859 u63 63) u127 127),Z2345,Z2345⟩,⟨(R u62 Z3190 62),Z7601,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z655,Z5006,Z655,Z655⟩,⟨(R u100 Z1740 100),Z5427,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2561,Z6284,Z2561,Z2561⟩,Z3501⟩,⟨⟨Z926,(R Z5093 u84 84),Z926,Z926⟩,⟨Z1926,Z5575,Z1926,Z1926⟩,⟨Z2738,Z6652,Z2738,Z2738⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4781,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 Z1212 87),Z5215,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2235,(R (R Z5795 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u121 Z2960 121),Z7216,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z529,(R Z4906 u84 84),Z529,Z529⟩,⟨Z1472,(R (R Z5339 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u126 Z2382 126),Z5926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7684,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5030,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u36 36),Z5471,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z6408,Z2611,Z2611⟩,Z3569⟩,⟨⟨(R u28 Z978 28),(R Z5111 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1976,Z5715,Z1976,Z1976⟩,⟨(R u62 Z2786 62),(R Z6716 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1053 87),(R Z5155 u84 84),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2070,Z5740,Z2070,Z2070⟩,⟨Z2852,Z6805,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4812 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),Z5270,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z5820,Z2271,Z2271⟩,⟨(R u121 Z3046 121),Z7387,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,Z4933,Z564,Z564⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5385,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2461,Z6092,Z2461,Z2461⟩,⟨Z3373,Z7851,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R Z5057 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),Z5500,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2662,Z6484,Z2662,Z2662⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5175 u84 84),Z1102,Z1102⟩,⟨(R u121 Z2126 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2916,Z6869,Z2916,Z2916⟩⟩,⟨⟨Z470,Z4869,Z470,Z470⟩,⟨Z1358,Z5295,Z1358,Z1358⟩,⟨Z2297,(R (R Z5846 u63 63) u127 127),Z2297,Z2297⟩,⟨(R Z3121 u92 92),Z7537,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z631,Z4959,Z631,Z631⟩,⟨(R u65 Z1703 65),Z5406,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6216,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3443⟩,⟨⟨Z897,(R Z5079 u84 84),Z897,Z897⟩,⟨Z1897,(R (R Z5550 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2693,Z6592,Z2693,Z2693⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4764 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5194,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2186,Z5779,Z2186,Z2186⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z490,Z4892,Z490,Z490⟩,⟨(R u28 Z1404 28),Z5319,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2351 62),Z5863,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7610,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z663,(R (R Z5011 u63 63) u127 127),Z663,Z663⟩,⟨Z1746,Z5459,Z1746,Z1746⟩,⟨Z2581,(R Z6308 u80 80),Z2581,Z2581⟩,Z3517⟩,⟨⟨(R Z943 u23 23),(R Z5097 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1945,Z5581,Z1945,Z1945⟩,⟨Z2764,Z6668,Z2764,Z2764⟩,Z3784⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4790,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R (R Z5801 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u121 Z2964 121),Z7224,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4912 u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1496 u94 94),Z5366,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5972 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3319,Z7728,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),Z5477,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,Z6428,Z2619,Z2619⟩,Z3589⟩,⟨⟨Z982,(R Z5138 u84 84),Z982,Z982⟩,⟨(R u7 Z1987 7),Z5722,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2792 62),Z6731,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z987 28),(R Z5144 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),Z5728,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),Z6751,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4796,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5233,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z5807,Z2245,Z2245⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4917 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1518 62),Z5373,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨Z3326,Z7822,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5041 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1845 100),Z5484,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2626,Z6442,Z2626,Z2626⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,(R Z5161 u84 84),Z1067,Z1067⟩,⟨(R u57 Z2089 57),(R (R Z5746 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨Z447,Z4850,Z447,Z447⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5276 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2278,Z5832,Z2278,Z2278⟩,⟨(R u121 Z3060 121),(R Z7472 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4941,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),Z5393,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6148,Z2485,Z2485⟩,Z3385⟩,⟨⟨(R u65 Z851 65),(R Z5064 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1865 100),(R (R Z5508 u63 63) u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2667,Z6512,Z2667,Z2667⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5181 u84 84),Z1115,Z1115⟩,⟨Z2145,(R (R Z5767 u63 63) u127 127),Z2145,Z2145⟩,⟨Z2928,Z6903,Z2928,Z2928⟩⟩,⟨⟨Z478,Z4874,Z478,Z478⟩,⟨(R Z1388 u92 92),Z5301,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2313,(R (R Z5851 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7577,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4973,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1720,Z5413,Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z6240,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3458⟩,⟨⟨Z910,(R Z5084 u84 84),Z910,Z910⟩,⟨(R (R Z1919 u69 69) u103 103),Z5566,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2703,Z6612,Z2703,Z2703⟩,Z3756⟩⟩,⟨⟨⟨Z270,Z4770,Z270,Z270⟩,⟨(R u87 Z1177 87),Z5203,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2207,(R (R Z5785 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u121 Z2952 121),(R Z7069 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,Z4899,Z514,Z514⟩,⟨(R (R u28 Z1415 28) u32 32),Z5325,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2362 62),Z5869,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3201 126),Z7625,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨(R u100 Z1754 100),Z5464,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,(R Z6336 u80 80),Z2596,Z2596⟩,Z3530⟩,⟨⟨Z971,(R Z5104 u84 84),Z971,Z971⟩,⟨Z1954,Z5708,Z1954,Z1954⟩,⟨Z2771,Z6700,Z2771,Z2771⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5148 u84 84),Z993,Z993⟩,⟨(R Z2052 u36 36),Z5732,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2816 126),(R Z6764 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4802,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5262,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z5812,Z2252,Z2252⟩,⟨Z3018,Z7266,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z554 28),Z4921,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),Z5377,(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z6047,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3337,Z7841,Z3337,Z3337⟩⟩,⟨⟨(R Z783 u32 32),Z5048,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1849 100),Z5490,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2642,Z6452,Z2642,Z2642⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4681,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,(R Z5165 u84 84),Z1078,Z1078⟩,⟨(R u121 Z2112 121),Z5750,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,Z6827,Z2888,Z2888⟩⟩,⟨⟨Z458,Z4859,Z458,Z458⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨Z2284,(R (R Z5836 u63 63) u127 127),Z2284,Z2284⟩,⟨(R u28 Z3081 28),Z7498,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R u1 Z1675 1),Z5397,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z6183,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3412⟩,⟨⟨Z864,(R Z5070 u84 84),Z864,Z864⟩,⟨(R u100 Z1869 100),(R (R Z5541 u63 63) u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2673,Z6528,Z2673,Z2673⟩,Z3712⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4754 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1127 u94 94),(R Z5185 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z5771,Z2159,Z2159⟩,⟨(R u57 Z2936 57),Z6912,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z482,(R (R Z4882 u63 63) u127 127),Z482,Z482⟩,⟨(R Z1392 u92 92),Z5308,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2320,(R (R Z5856 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u62 Z3182 62),Z7586,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z652,(R (R Z4978 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1734 u36 36),(R (R Z5417 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2550 121),Z6264,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3472⟩,⟨⟨(R Z914 u84 84),(R Z5088 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5570,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R Z2714 u84 84),Z6636,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨Z293,Z4777,Z293,Z293⟩,⟨(R Z1205 u23 23),(R (R Z5207 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2225,Z5790,Z2225,Z2225⟩,⟨(R u121 Z2957 121),Z7172,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R (R Z4903 u63 63) u127 127),Z519,Z519⟩,⟨Z1459,Z5335,Z1459,Z1459⟩,⟨(R u62 Z2368 62),Z5878,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3301 126),Z7630,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5022,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1758,Z5468,Z1758,Z1758⟩,⟨Z2607,Z6376,Z2607,Z2607⟩,Z3546⟩,⟨⟨(R u28 Z975 28),(R Z5108 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨(R u62 Z2780 62),Z6712,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u23 23),(R Z5152 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2056 u36 36),Z5736,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2826,Z6802,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),Z4807,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5267 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,(R (R Z5816 u63 63) u127 127),Z2261,Z2261⟩,⟨(R u57 Z3032 57),Z7292,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4930,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z5381 u63 63) u127 127),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6060,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3353,Z7845,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),Z5054,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1854 100),Z5496,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2659,Z6472,Z2659,Z2659⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4731 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1090,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1090,Z1090⟩,⟨(R u121 Z2121 121),Z5757,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2902 u64 64),Z6854,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z462,Z4865,Z462,Z462⟩,⟨(R u28 Z1347 28),(R (R Z5291 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2288 100),Z5841,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3118,Z7520,Z3118,Z3118⟩⟩,⟨⟨Z620,Z4952,Z620,Z620⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3425⟩,⟨⟨Z879,(R Z5074 u84 84),Z879,Z879⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨Z2681,Z6580,Z2681,Z2681⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4760 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5190 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2180,Z5776,Z2180,Z2180⟩,⟨(R u57 Z2942 57),Z6956,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z486,Z4887,Z486,Z486⟩,⟨(R u28 Z1398 28),(R (R Z5312 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2346,Z5860,Z2346,Z2346⟩,⟨(R u62 Z3191 62),Z7602,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,Z5008,Z657,Z657⟩,⟨(R u100 Z1741 100),(R (R Z5430 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2563,Z6292,Z2563,Z2563⟩,Z3503⟩,⟨⟨(R Z938 u23 23),(R Z5094 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1928,(R (R Z5576 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2740,Z6656,Z2740,Z2740⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4782,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5218,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2236,Z5796,Z2236,Z2236⟩,⟨(R u121 Z2961 121),Z7218,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,(R Z4907 u84 84),Z535,Z535⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z5930,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7687,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5032,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u36 36),(R (R Z5472 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2612,Z6416,Z2612,Z2612⟩,Z3570⟩,⟨⟨(R u28 Z979 28),(R Z5112 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1981 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2787 62),Z6723,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1054,Z1054⟩,⟨(R u100 Z2073 100),(R (R Z5742 u63 63) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u87 Z2855 87),Z6806,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u65 Z430 65),Z4815,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),Z5271,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2272,Z5821,Z2272,Z2272⟩,⟨(R u121 Z3047 121),Z7392,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z574,Z4934,Z574,Z574⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5386,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2463,Z6100,Z2463,Z2463⟩,Z3375⟩,⟨⟨(R u65 Z843 65),(R Z5058 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1860 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2663,Z6488,Z2663,Z2663⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5176 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2921,Z6872,Z2921,Z2921⟩⟩,⟨⟨Z472,Z4870,Z472,Z472⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2299,Z5847,Z2299,Z2299⟩,⟨(R Z3123 u92 92),Z7543,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z632,Z4962,Z632,Z632⟩,⟨(R u65 Z1704 65),(R (R Z5407 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z6220,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3445⟩,⟨⟨Z899,(R Z5080 u84 84),Z899,Z899⟩,⟨Z1902,Z5557,Z1902,Z1902⟩,⟨Z2694,Z6596,Z2694,Z2694⟩,Z3737⟩⟩,⟨⟨⟨Z247,(R Z4765 u84 84),Z247,Z247⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5197,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨(R u57 Z2946 57),Z7027,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z491,(R (R Z4893 u63 63) u127 127),Z491,Z491⟩,⟨(R u28 Z1408 28),Z5321,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2354 62),(R (R Z5865 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3195 126),Z7612,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z664,Z5012,Z664,Z664⟩,⟨(R u100 Z1749 100),Z5460,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2582,(R Z6316 u80 80),Z2582,Z2582⟩,Z3519⟩,⟨⟨(R u87 Z954 87),(R Z5098 u84 84),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1948,(R (R Z5583 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2766,Z6672,Z2766,Z2766⟩,Z3786⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4791,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z5802,Z2240,Z2240⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7225,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4913 u84 84),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1498 u94 94),Z5367,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),Z5980,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3321,Z7729,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),Z5478,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,Z6432,Z2620,Z2620⟩,Z3593⟩,⟨⟨Z983,(R Z5139 u84 84),Z983,Z983⟩,⟨(R u7 Z1990 7),Z5723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2800 126),Z6732,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26702 ok26702)
