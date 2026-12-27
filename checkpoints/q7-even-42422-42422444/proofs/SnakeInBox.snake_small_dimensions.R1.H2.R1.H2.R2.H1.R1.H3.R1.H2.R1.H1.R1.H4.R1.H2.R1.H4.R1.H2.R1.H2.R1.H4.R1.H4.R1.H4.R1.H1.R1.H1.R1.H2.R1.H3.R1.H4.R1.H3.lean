import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 972881985465417790) (lf 155653)) (node (lf 15369281699) (lf 83567715778584) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 8855446061760190873654) (lf 114912724082829) (lf 114912724082829)) (node (lf 125909316706469) (lf 9150621011627589025888) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3277145) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 116553870049308) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 131948912115776) (lf 14698602707) (lf 14698602707)) (node (lf 7315742797) (lf 828743704692031500) (lf 7315742797) (lf 7315742797))) (node (node (lf 954846693886673028) (lf 83572212318232) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 1117010363385823260) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 981902372551442504) (lf 53332287332425) (lf 53332287332425)) (node (lf 811091) (lf 7010510426915794632724) (lf 811091) (lf 811091))) (node (node (lf 10477894764999764770828) (lf 139646432919563) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026937276964839618) (lf 1053958868151468076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 105785658228184424664121374) (lf 8412679184486756958292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204243140798) (lf 7674701306558673305632) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597579) (lf 3506491) (lf 8191291221909447508030) (lf 1597579)) (node (lf 319525) (lf 963853888912834584) (lf 319525) (lf 319525)) (node (lf 6375989319) (lf 131948912050234) (lf 6375989319) (lf 6375989319)) (node (lf 135805726941351) (lf 9150666053121420951658) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1144014369366392860) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 1117009263874179136) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324327) (lf 7231817308207136849932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 819742003801809042) (lf 112159514787868) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96114251527134608588390430) (lf 1144040757645852700) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622509721) (lf 1053965465221333064) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147495) (lf 7010510428015306260502) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829787) (lf 128652189450304) (lf 10805829787) (lf 10805829787)) (node (lf 117661570228418) (lf 1080990361923141676) (lf 117661570228418) (lf 117661570228418)) (node (lf 140202699579599) (lf 9371954912317672259668) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178765) (lf 7674638258362913259556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 1008889885857742872) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 1008922871206674490) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121016393) (lf 936833392740794394) (lf 8121016393) (lf 8121016393))) (node (node (lf 11879587985) (lf 3391859) (lf 11879587985) (lf 11879587985)) (node (lf 12416491669) (lf 125351036977180) (lf 12416491669) (lf 12416491669)) (node (lf 122610110882003) (lf 1117015860944044096) (lf 122610110882003) (lf 122610110882003)) (node (lf 140203773485263) (lf 7010510422517748121612) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805780631) (lf 116553870049291) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 4832313388) (lf 4765294659) (lf 4765294659)) (node (lf 104576584825608357357961290) (lf 1117024657037197384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 7674566195271317061658) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777233) (lf 131950724382792) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829174317131) (lf 1035927976698970166) (lf 58829174317131) (lf 58829174317131)) (node (lf 12986944728738600452128) (lf 9150593984532266614870) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 999900283486847014) (lf 3277077) (lf 3277077)))) (node (node (node (lf 614411) (lf 3539277) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9371927857734559154200) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 1117018059967332410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 61030076604459) (lf 972874284387729456) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1008918473160097820) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1008918473160097864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507191877809) (lf 828747003763834900) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738740763) (lf 1035927976698888203) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 125351037042732) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869901) (lf 9371927886321861476428) (lf 6241869901) (lf 6241869901)) (node (lf 1007709) (lf 7969732118148251156512) (lf 1007709) (lf 1007709))) (node (node (lf 2886000675) (lf 1117012563684425818) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 9150503894947532996662) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772459235) (lf 8486529214475047567450) (lf 15772459235) (lf 15772459235)) (node (lf 3391773) (lf 7969849217236121141290) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 972885284000301124) (lf 286731)) (node (lf 3691307043) (lf 83567715909656) (lf 3691307043) (lf 3691307043)) (node (lf 936861435992506508) (lf 9150611981338590085174) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 125909249589412) (lf 9372026976508780085344) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 3473755) (lf 647199) (lf 647199)) (node (lf 7583703085) (lf 131948911886364) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 1026932871938015296) (lf 14698569875) (lf 14698569875)) (node (lf 7584194605) (lf 7453151215494289850380) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 1026904284635267083) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957843482) (lf 1117012562409111580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 48933972287513) (lf 1053959967663112264) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023651) (lf 7969786154746709934100) (lf 2023651) (lf 2023651))) (node (node (lf 10478164980977407000588) (lf 112155286831115) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 1117010363385823276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025195727) (lf 9150548947436481200212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 8191327234213792120864) (lf 3195139) (lf 3195139)))) (node (node (node (lf 873787397950750852) (lf 3375425) (lf 7969903274725300846660) (lf 873787397950750852)) (node (lf 32438747504683) (lf 1080947480969297944) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 117653516124218) (lf 14027448519) (lf 14027448519)) (node (lf 1108016365720846502) (lf 720652914447876108) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 116553870163996) (lf 1466531) (lf 1466531)) (node (lf 117112082825364) (lf 1026938369496236096) (lf 117112082825364) (lf 117112082825364)) (node (lf 132507192090855) (lf 8191048000041778364428) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 963870386419851410) (lf 123151744991243) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015575691422) (lf 100059450884140) (lf 105015575691422) (lf 105015575691422)) (node (lf 136903762026649) (lf 1035953265466703944) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523800663) (lf 7305766419586253045782) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 136348770959424) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575865442498) (lf 1117021358502264876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9371954918371161194654) (lf 9371972926716181774420) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293453) (lf 891813892295540772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1080947480969412632) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 1117010363385823290) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584129097) (lf 855771897982861344) (lf 7584129097) (lf 7584129097))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 116553870278684) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 1117018059967332416) (lf 135804653084887) (lf 135804653084887)) (node (lf 8855513644349823500462) (lf 7453250294686092181516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14563877015) (lf 126450682658827) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 139646432919596) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825607806998102042) (lf 8265096220299510841420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147481) (lf 828755800259641370) (lf 8121147481) (lf 8121147481))) (node (node (lf 87046200935750735069642768) (lf 954875280517398604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 954863182198407222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 123710025113761) (lf 8855473100950141190230) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1663115) (lf 3342673) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8634103130781108699160) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1144040757645852730) (lf 5839167571) (lf 5839167571)) (node (lf 109412288167125515646877738) (lf 936857581996605510) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 1117004865827602460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1080976068271767624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124760752) (lf 7674539170375017906196) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590957989897410068490) (lf 1144014369366392843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150469) (lf 136347495497772) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510321693) (lf 8486529206778466173004) (lf 6510321693) (lf 6510321693)) (node (lf 1711434936395595868) (lf 828755800662294560) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 15235063971) (lf 1117018059967332363) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007363) (lf 9371981937213971415130) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 972878686393663536) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 999917876880851032) (lf 548899)) (node (lf 127005875298467) (lf 819738698957897752) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 9371981917422762115126) (lf 1695823) (lf 1695823)) (node (lf 7449927751) (lf 8855491123045232099428) (lf 7449927751) (lf 7449927751))) (node (node (lf 1302673) (lf 3277151) (lf 1302673) (lf 1302673)) (node (lf 7583834161) (lf 100060390408220) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 1117004865827602496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 1143997876691730443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 1080987063388209180) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769369) (lf 1008926169741606984) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 7674539171474529533974) (lf 1859763) (lf 1859763))) (node (node (lf 4228128799) (lf 119852807749639) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 1117012562409111596) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202833862871) (lf 8855419056655101018196) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 828755800930730020) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 8191327255104513048646) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1026904284635594776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 126450682888250) (lf 14966972619) (lf 14966972619)) (node (lf 9076870067985174806694) (lf 999876090942701580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3260783) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 131948912001052) (lf 1515699) (lf 1515699)) (node (lf 52232775721031) (lf 1026940568519524416) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735783) (lf 7305631306099873546252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48930482233367) (lf 128649974218763) (lf 48930482233367) (lf 48930482233367)) (node (lf 1144019320927797406) (lf 981884780365135916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9150593986187843240088) (lf 1144039658134208584) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 116553870278663) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 954863182198292534) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 9150666041026793046100) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10201727108) (lf 3244363) (lf 10201727108) (lf 10201727108)) (node (lf 11068532857727317475340) (lf 7896161310237346398232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132506252353743) (lf 1117012562409111610) (lf 132506252353743) (lf 132506252353743)) (node (lf 827465) (lf 972865488697360416) (lf 827465) (lf 827465))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 125351037042716) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1144040757645852736) (lf 135804250415255) (lf 135804250415255)) (node (lf 1974385) (lf 7969786150348663422988) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 100059450884107) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 131948912050220) (lf 13624729795) (lf 13624729795)) (node (lf 120410684874907) (lf 9150539935839179931724) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905708208312) (lf 7969876230037792391194) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88521290481808) (lf 1008922874092453972) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206509478091) (lf 1026920777310076982) (lf 129206509478091) (lf 129206509478091)) (node (lf 123709957996704) (lf 9150666042126304673878) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424537) (lf 7010555475006696325162) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 9150620972045170425880) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 112155286896704) (lf 6107619411) (lf 6107619411)) (node (lf 129207851638955) (lf 1071978764957499486) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1026937269984591900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 981901273039798344) (lf 66526426882133) (lf 66526426882133)) (node (lf 958547) (lf 7231844334202947633172) (lf 958547) (lf 958547))) (node (node (lf 119857371897994) (lf 9328721978) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926681115943859833552900) (lf 1035940071326973996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 9371972922318135263308) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 7010555469509138186272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013887651) (lf 1117019159478976523) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 8634040096878999814198) (lf 44535388872717) (lf 44535388872717)) (node (lf 8634112179769926238370) (lf 9150666044325327929434) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277089) (lf 7305766433879904206896) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7674737351848366751806) (lf 1335429)) (node (lf 126456052375714) (lf 9150404799263056248856) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 9372062982216054931510) (lf 7449747535) (lf 7449747535)) (node (lf 131407143526599) (lf 9372063007504822370404) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3440993) (lf 1433739) (lf 1433739)) (node (lf 131953275027600) (lf 1035927976698888220) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400518164) (lf 1026937269984591936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826572574823) (lf 6125012663782550487052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118209782161559) (lf 3892543499) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576148527) (lf 1117018059967332380) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622509781) (lf 1117012562409111624) (lf 123709622509781) (lf 123709622509781)) (node (lf 958565) (lf 6125057705276382412822) (lf 958565) (lf 958565))) (node (node (lf 6375596059) (lf 123154631229504) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1080987063388209196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612375) (lf 8486511196778003169364) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 7969759141945038684196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 128654538793098) (lf 918817891968155672) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040845519) (lf 139646433034298) (lf 16040845519) (lf 16040845519)) (node (lf 843877) (lf 101165137043478) (lf 843877) (lf 843877))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 1466517) (lf 112155286831132) (lf 1466517) (lf 1466517)) (node (lf 52232641372183) (lf 1117012562409111616) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203907735727) (lf 7010501415318493364236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929301) (lf 139646432673803) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028256) (lf 1080963973643681836) (lf 175926223028256) (lf 175926223028256)) (node (lf 1794139) (lf 1144040757645852744) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 828750302701420570) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528793629) (lf 123154631229512) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436416069) (lf 1053942375476838454) (lf 5436416069) (lf 5436416069)) (node (lf 53332689952801) (lf 9150566962934502342742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424531) (lf 891813892429758502) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 8265105198911463276568) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1080987063388209210) (lf 132506252353681) (lf 132506252353681)) (node (lf 991305) (lf 101166881873968) (lf 991305) (lf 991305))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 136347495497756) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1144050653250650176) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856716849) (lf 7674737324360576057356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139161) (lf 954863185889493046) (lf 14564139161) (lf 14564139161)) (node (lf 15235375299) (lf 116553870278700) (lf 15235375299) (lf 15235375299)) (node (lf 120410617757850) (lf 8486466156383682871372) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007723) (lf 8191291202118238208026) (lf 1007723) (lf 1007723))) (node (node (lf 1008894837821472912) (lf 1117010363385823243) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206509461699) (lf 1116992771199664182) (lf 129206509461699) (lf 129206509461699)) (node (lf 6913040483) (lf 8486511200076538052698) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 909828291207708714) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79174300680324) (lf 3408215) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040452263) (lf 9372062965723380514840) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 123151745351744) (lf 14430150867) (lf 14430150867)) (node (lf 129207784521898) (lf 6051198665889813790732) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10268876933) (lf 83564762955783) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 1117009263874179100) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348761) (lf 1053958868151468104) (lf 53332287348761) (lf 53332287348761)) (node (lf 974931) (lf 6272631656766815633428) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 128652189450298) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 963886874261880876) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825498701903) (lf 9150639015030982262860) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204310257855) (lf 972878685319921696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3020202019) (lf 1117024657037197323) (lf 3020202019) (lf 3020202019)) (node (lf 100344827939109294114947084) (lf 8634058111277509328950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693637) (lf 8855464099248444571744) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8781623053369664536624) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 999903583229689918) (lf 286725)) (node (lf 15369281669) (lf 954846689523630104) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 9150593966940080570422) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369781444) (lf 9371981940512506298464) (lf 15369781444) (lf 15369781444))) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 4362477615) (lf 123151745122332) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 136347495497792) (lf 14430134467) (lf 14430134467)) (node (lf 7315742765) (lf 7010429357724455305228) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 83567178874891) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1008926169741606940) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 1008923970718318664) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 6494019607249497178132) (lf 811059) (lf 811059))) (node (node (lf 85837127537679366701088780) (lf 139647305891898) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 954875284410613892) (lf 1117009263874179116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 105785658228184424395685918) (lf 8486466160781729382484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203706269886) (lf 7969849211738563002400) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335443) (lf 3522875) (lf 8191327250706466537534) (lf 1335443)) (node (lf 401447) (lf 1026904284635545624) (lf 401447) (lf 401447)) (node (lf 7449731143) (lf 136347495432250) (lf 7449731143) (lf 7449731143)) (node (lf 131407143297191) (lf 9372063010803357253738) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837191354318986) (lf 3391845) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959840803) (lf 4295442460) (lf 3959840803) (lf 3959840803)) (node (lf 118761551708356) (lf 1144030862041055296) (lf 118761551708356) (lf 118761551708356)) (node (lf 110620845065368920025317422) (lf 7305604284502109274124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963857191877664914) (lf 116553869918219) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96114251522628260181950494) (lf 1117021358502264860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136903762043033) (lf 1080987063388209224) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 7010555464011580047382) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829783) (lf 131948912050187) (lf 10805829783) (lf 10805829783)) (node (lf 126457663250626) (lf 1117019159478976556) (lf 126457663250626) (lf 126457663250626)) (node (lf 140202699579551) (lf 8486529211176512684116) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 7969786163542802956324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1026904284635660312) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 1026937269984591930) (lf 62128917192777) (lf 62128917192777)) (node (lf 991335) (lf 792721503199559712) (lf 991335) (lf 991335))) (node (node (lf 14027071633) (lf 3424627) (lf 14027071633) (lf 14027071633)) (node (lf 1351829) (lf 136347495432220) (lf 1351829) (lf 1351829)) (node (lf 119311441748167) (lf 1035953265466703936) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 7453232280287582666764) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715631349911) (lf 117653515894795) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033730115) (lf 128649974464556) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825608357357961242) (lf 1144046255204073544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7969714100451206758426) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 136347495497735) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829040083011) (lf 1053942375476887606) (lf 58829040083011) (lf 58829040083011)) (node (lf 12986944727638820388896) (lf 8486529212276024311894) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326229) (lf 1071957877524906022) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155211) (lf 3178833) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8412724187497681911832) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 1144039658134208570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 109412288176133265261609034) (lf 104465953628222) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1026932871938015260) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1026932871938015304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175186128) (lf 7010456383720266088468) (lf 16175186128) (lf 16175186128))) (node (node (lf 50031738707987) (lf 1053942377691824182) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734143692805) (lf 126450682888236) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241869853) (lf 8412724216084984234060) (lf 6241869853) (lf 6241869853)) (node (lf 958573) (lf 6494001599448057430048) (lf 958573) (lf 958573))) (node (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 8265096208204882935862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15369789635) (lf 8634103167064992415834) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 855785096081817648) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 936857586492899398) (lf 548875)) (node (lf 3691372583) (lf 954846689523761176) (lf 3691372583) (lf 3691372583)) (node (lf 114362968260748) (lf 8634112154473037873206) (lf 114362968260748) (lf 114362968260748)) (node (lf 15369535652) (lf 9372063005305799114848) (lf 15369535652) (lf 15369535652))) (node (node (lf 647215) (lf 3490139) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 136347495268380) (lf 35737416605713) (lf 35737416605713)) (node (lf 8043744303020015894674) (lf 1035940071326974016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 1035911484024225803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 1026943867054456860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865689) (lf 1080981565829988424) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635))) (node (node (lf 10478164982626875768844) (lf 116553870213131) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1026937276964839556) (lf 1035947767908483116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140202833862875) (lf 8265123246295321624660) (lf 140202833862875) (lf 140202833862875)) (node (lf 3219847) (lf 8781623044573571514400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 58827831877675) (lf 1116976278525132824) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 119852807815226) (lf 14966989007) (lf 14966989007)) (node (lf 1071983720075411622) (lf 792710508083281932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 117653516009500) (lf 1466515) (lf 1466515)) (node (lf 118761551593620) (lf 1035945568885194816) (lf 118761551593620) (lf 118761551593620)) (node (lf 140203907735787) (lf 828750301761896460) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 123154631229468) (lf 1253401) (lf 1253401)) (node (lf 139650796011694) (lf 100059853537324) (lf 139650796011694) (lf 139650796011694)) (node (lf 136904298930329) (lf 1053967664244621384) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095707) (lf 139646432968715) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 1117024657037197356) (lf 44535120453701) (lf 44535120453701)) (node (lf 9371954918371161129118) (lf 8855473099850629562452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 1116976278525247512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553901350691461298454544) (lf 1026940568519524410) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925797) (lf 909815093511405600) (lf 925797) (lf 925797))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 117653516124188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 1053968763756265536) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372026984762365821102) (lf 7969759128750899150860) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119309428007063) (lf 136347495268363) (lf 119309428007063) (lf 119309428007063)) (node (lf 13624713411) (lf 4832362540) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 8412670172889455689804) (lf 122610245066955) (lf 122610245066955)) (node (lf 1693419988264583256) (lf 7969786158045244817434) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87046201075363972919787536) (lf 1035940071326973963) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 963870381587365942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 123709622460577) (lf 9150621006130030886998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8855464059666025971736) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1117021358502264890) (lf 6107603027) (lf 6107603027)) (node (lf 131407411962059) (lf 936859781019861066) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 963886874261880860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1117004865827602504) (lf 1777753) (lf 1777753)) (node (lf 16174940336) (lf 7969687075554907602964) (lf 16174940336) (lf 16174940336))) (node (node (lf 120407194820755) (lf 1144014370239397942) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 139646433034284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 8634103159368411021388) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 7010528447911373914144) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1144039658134208523) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007331) (lf 8855491117547673960538) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 999900284157935664) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 7305793463174249873470) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 819738699360550936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 8855491097756464660534) (lf 5436465227) (lf 5436465227)) (node (lf 7449927719) (lf 9150639028225121796196) (lf 7449927719) (lf 7449927719))) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 918834384642424860) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 963886874261880896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929895) (lf 5682272791614206427148) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615582834835) (lf 2953019403) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356211759) (lf 1117015860944044060) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426767385) (lf 1026940568519524424) (lf 66526426767385) (lf 66526426767385)) (node (lf 1728691) (lf 6051252714582900473878) (lf 1728691) (lf 1728691))) (node (node (lf 6375612447) (lf 119852807749643) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1144034160575987756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025162911) (lf 9150566961834990714964) (lf 123710025162911) (lf 123710025162911)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8191327257303536304202) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1053925882802470936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 128649974579258) (lf 16040714443) (lf 16040714443)) (node (lf 7584145509) (lf 720657312494387220) (lf 7584145509) (lf 7584145509))) (node (node (lf 1187981) (lf 3285391) (lf 1187981) (lf 1187981)) (node (lf 12416606373) (lf 136347495383068) (lf 12416606373) (lf 12416606373)) (node (lf 52232775720983) (lf 1035947767908483136) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192058063) (lf 7674566187574735667212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48930482233365) (lf 128652189450268) (lf 48930482233365) (lf 48930482233365)) (node (lf 1144019320927797406) (lf 1026920777309929516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1117012018962530456) (lf 1053968763756265544) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 17114800375) (lf 8191246163922941165590) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966841503) (lf 116553870278667) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 981884780365168694) (lf 5436416071) (lf 5436416071)) (node (lf 53332690051105) (lf 9372062998708729348180) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1179780) (lf 3260747) (lf 1179780) (lf 1179780)) (node (lf 11068532859376786243596) (lf 8265096191712208519192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353741) (lf 1144034160575987770) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121098313) (lf 101166076616740) (lf 8121098313) (lf 8121098313))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 126450682888220) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1080992560946430016) (lf 122609976631495) (lf 122609976631495)) (node (lf 7584211053) (lf 855785093665898508) (lf 7584211053) (lf 7584211053))) (node (node (lf 12416458905) (lf 100064886734902) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 136347495432236) (lf 14161600707) (lf 14161600707)) (node (lf 122060489244874) (lf 9371900864724097204300) (lf 122060489244874) (lf 122060489244874)) (node (lf 136905708208312) (lf 7674737332057157451802) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1008894837821472912) (lf 1035944469373550603) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410282221763) (lf 1035927976699035702) (lf 120410282221763) (lf 120410282221763)) (node (lf 1013431976446263456) (lf 9372026971011221946454) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490073) (lf 7231916403891613597738) (lf 3490073) (lf 3490073)))) (node (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 8855491081263790243864) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 116553870278720) (lf 5839151171) (lf 5839151171)) (node (lf 130857656139978) (lf 5534689831825006821388) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 1035944469373550620) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 1008922871206674504) (lf 48934106603545) (lf 48934106603545)) (node (lf 958515) (lf 7305631310497920057364) (lf 958515) (lf 958515))) (node (node (lf 119857170497674) (lf 123154631229498) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 1053954470104891436) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034775) (lf 8855473095452583051340) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902398014) (lf 7969786161343779700768) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15235113123) (lf 1117019160754192486) (lf 15235113123) (lf 15235113123)) (node (lf 59928551661581) (lf 9150548930943806783542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876069) (lf 9372026973210245202010) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 7674701315354766327856) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7969885257028256448574) (lf 1597573)) (node (lf 126456052433063) (lf 9371765728147973521432) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214727) (lf 4832362554) (lf 5302214727) (lf 5302214727)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3490145) (lf 1695883) (lf 1695883)) (node (lf 131953275027600) (lf 1053942375476805660) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311307530437) (lf 1035944469373550656) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 6272586616372495335436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985488019) (lf 9328607260) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705591) (lf 1144039658134208540) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762043093) (lf 1144034160575987784) (lf 136903762043093) (lf 136903762043093)) (node (lf 958549) (lf 6493992586751244533782) (lf 958549) (lf 958549))) (node (node (lf 4228112407) (lf 125351036977163) (lf 4228112407) (lf 4228112407)) (node (lf 118211393151171) (lf 1117015860944044076) (lf 118211393151171) (lf 118211393151171)) (node (lf 122610245099679) (lf 8634085149367948017748) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 128654337392778) (lf 954846689523990552) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 1008918473160097850) (lf 1712209) (lf 1712209)) (node (lf 8121098343) (lf 936831193717538838) (lf 8121098343) (lf 8121098343))) (node (node (lf 1319057) (lf 3457393) (lf 1319057) (lf 1319057)) (node (lf 12013838485) (lf 116553870213148) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038939215151174) (lf 1144034160575987776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773485287) (lf 7969732107153134878732) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268893333) (lf 100059182366731) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047604256) (lf 1116992771199516716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52233044189211) (lf 1080992560946430024) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 7010483408616565243930) (lf 17114783975) (lf 17114783975))) (node (node (lf 35736342732825) (lf 126450682888203) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973286981) (lf 1116992771199549494) (lf 5973286981) (lf 5973286981)) (node (lf 53332287299617) (lf 8412724221582542372950) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 909828290939273254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3440973) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 9150548914451132366872) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 1117015860944044090) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1925227) (lf 101166881923120) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 139646433034268) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 954875276826345544) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584194641) (lf 8191291194421656813580) (lf 7584194641) (lf 7584194641))) (node (node (lf 7969822190145161576596) (lf 981884783653765174) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 117653516124204) (lf 1613893) (lf 1613893)) (node (lf 999919527894007962) (lf 9150548943038434689100) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007707) (lf 6125057710773940551712) (lf 1007707) (lf 1007707))) (node (node (lf 123156108083344) (lf 1144031961552699403) (lf 123156108083344) (lf 123156108083344)) (node (lf 129207314800843) (lf 1144014369366540342) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181475939) (lf 8855446081551400173658) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 972878685991010346) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 100059182366748) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 125351037042752) (lf 14698586323) (lf 14698586323)) (node (lf 1071985919098699946) (lf 6124985642184786214924) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108257235077) (lf 83564762955787) (lf 117108257235077) (lf 117108257235077)) (node (lf 136351858475160) (lf 1144030862041055260) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426882121) (lf 1080980466318344264) (lf 66526426882121) (lf 66526426882121)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899))) (node (node (lf 51129505521691) (lf 131948912001035) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747289221) (lf 981901273039798316) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825498701855) (lf 9150666036628746534988) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 999900283084193824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6778298403) (lf 1144050653250650123) (lf 6778298403) (lf 6778298403)) (node (lf 100344827939107644646129676) (lf 8855419040162426601526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6778560549) (lf 9150612004428334268512) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 882809992917844030) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 891820490707484740) (lf 155655)) (node (lf 125355399856260) (lf 1026904284635299864) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 8486529194683838267446) (lf 114912724033677) (lf 114912724033677)) (node (lf 15369781412) (lf 9150639026026098540640) (lf 15369781412) (lf 15369781412))) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 125351036813340) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 139646433034304) (lf 14430134419) (lf 14430134419)) (node (lf 7584194661) (lf 7231790286609372577804) (lf 7584194661) (lf 7584194661))) (node (node (lf 30238247673875) (lf 83572212432920) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104751532957909034) (lf 1026940568519524380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287332377) (lf 1026938369496236104) (lf 53332287332377) (lf 53332287332377)) (node (lf 679987) (lf 828759098391920660) (lf 679987) (lf 679987))) (node (node (lf 10478164982626875818004) (lf 4832362507) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026932878448541828) (lf 1026938369496236076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 105785658223678075989245982) (lf 8634040113371674230868) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1148553160883421374) (lf 8191210140623480274976) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597587) (lf 3309887) (lf 7674737355146901635140) (lf 1597587)) (node (lf 401445) (lf 1035911484024504344) (lf 401445) (lf 401445)) (node (lf 7449862223) (lf 112155286896698) (lf 7449862223) (lf 7449862223)) (node (lf 135805189808295) (lf 9372063014101892137072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 4832313372) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708308) (lf 981902372551442496) (lf 118761551708308) (lf 118761551708308)) (node (lf 110621361578709332299202606) (lf 7674539165976971395084) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 963870386017198226) (lf 116557561364508) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 140200551833775) (lf 1117024657037197340) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904298930389) (lf 1117015860944044104) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147447) (lf 855785094336987158) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112095) (lf 136347495432199) (lf 12819112095) (lf 12819112095)) (node (lf 126458200121538) (lf 1144040757645852716) (lf 126458200121538) (lf 126458200121538)) (node (lf 9371954918371161194702) (lf 8634103163766457532500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 855785095276511268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 1035911484024619032) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553310987325458780586000) (lf 1117009263874179130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 843849) (lf 101165808132128) (lf 843849) (lf 843849))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 139646432968732) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441748119) (lf 1053967664244621376) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452495) (lf 828755799320117260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307817394327) (lf 119852807585803) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033746499) (lf 131948912001068) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357895706) (lf 1144050653250650184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 828753601236353050) (lf 16577650871) (lf 16577650871))) (node (node (lf 53330676293657) (lf 136347495497739) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 1116992771199598646) (lf 58829979623499) (lf 58829979623499)) (node (lf 123710025179345) (lf 9150611998930776129622) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 7305766428382346068006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1269899) (lf 3211601) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8855446045267516456984) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 1080990361923141690) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 109412288176133265261609002) (lf 104465953677374) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1035940071326973980) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1035940071326974024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175186096) (lf 7231817312605183361044) (lf 16175186096) (lf 16175186096))) (node (node (lf 85231410240267290920763402) (lf 1080963973643681803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 128649974579244) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321749) (lf 8855446073854818779212) (lf 6510321749) (lf 6510321749)) (node (lf 958557) (lf 828753601639006240) (lf 958557) (lf 958557))) (node (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603)) (node (lf 3473693) (lf 909828291610361904) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286739) (lf 3506477) (lf 972886383511928902) (lf 286739)) (node (lf 6912663591) (lf 963853888912719896) (lf 6912663591) (lf 6912663591)) (node (lf 112713499443340) (lf 8855473083357955145782) (lf 112713499443340) (lf 112713499443340)) (node (lf 1892455) (lf 8855473108646722584676) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 3539291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 100059450884124) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1053954470104891456) (lf 1744981) (lf 1744981)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 1080947480969019403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1035951066443415580) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1117010363385823304) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 972878684514615316) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 116557561364544) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 1053962166686400556) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025195679) (lf 8412697198885266473044) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 7674755370644922777670) (lf 4630618117)) (node (lf 58827831861283) (lf 1143997876692008984) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 123151745351738) (lf 16040730831) (lf 16040730831)) (node (lf 1108012517094375590) (lf 792710508485935116) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 119852807700508) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1080981565829988416) (lf 1761367) (lf 1761367)) (node (lf 132507192090831) (lf 7010483400919983849484) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619768341) (lf 125351036682251) (lf 18143619768341) (lf 18143619768341)) (node (lf 139650796011678) (lf 100060390408236) (lf 139650796011678) (lf 139650796011678)) (node (lf 1117015867454570708) (lf 1080989262411497544) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 7986798679) (lf 7969849206241004863510) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579355) (lf 139647305891904) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 1144050653250650156) (lf 48933166964805) (lf 48933166964805)) (node (lf 9371954918370892693662) (lf 9150621005030519259220) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162383) (lf 7969849213937586257956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 1143997876692123672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 1053962166686400570) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121000009) (lf 936836691275677728) (lf 8121000009) (lf 8121000009))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 119852807815196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 1080990361923141696) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762097385646) (lf 828759097855049740) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780629) (lf 136348770959404) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 119852807749676) (lf 14161584323) (lf 14161584323)) (node (lf 122610245066907) (lf 8486457149184428113996) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712122584) (lf 855785094605422618) (lf 16712122584) (lf 16712122584))) (node (node (lf 123705863954585) (lf 1117004867103031372) (lf 123705863954585) (lf 123705863954585)) (node (lf 113813212455107) (lf 981884780365283382) (lf 113813212455107) (lf 113813212455107)) (node (lf 123709958062288) (lf 9371981935014948159574) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293463) (lf 7969930279830390702118) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243183) (lf 9150611964845915668504) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 1117024657037197370) (lf 5704933443) (lf 5704933443)) (node (lf 131407411962027) (lf 999913474338046032) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076626847213796245654) (lf 981901273039798300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1144026463994478664) (lf 53332287348821) (lf 53332287348821)) (node (lf 974965) (lf 828750302298767380) (lf 974965) (lf 974965))) (node (node (lf 86871821664394) (lf 4295442443) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 954875276826345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 8855464088253328293964) (lf 6241820701) (lf 6241820701)) (node (lf 69826438225983) (lf 7969759139746015428640) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013854883) (lf 1053968763756265483) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 9371900852629469298742) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772442819) (lf 9150639022727563657306) (lf 15772442819) (lf 15772442819)) (node (lf 3211553) (lf 1071957878195994672) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 7674728344649111994430) (lf 1138821)) (node (lf 100067236438178) (lf 819738699897421848) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465223) (lf 9150639002936354357302) (lf 5436465223) (lf 5436465223)) (node (lf 6912794663) (lf 9371999957110039068772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1695889) (lf 3375457) (lf 1695889) (lf 1695889)) (node (lf 11879694480) (lf 954863182198259740) (lf 11879694480) (lf 11879694480)) (node (lf 102762974708232082422267924) (lf 981901273039798336) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826572574827) (lf 5903633720499123699724) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118207768879251) (lf 100059182235659) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823350956087) (lf 1144037459110920220) (lf 69823350956087) (lf 69823350956087)) (node (lf 103971162662587912732344344) (lf 1035947767908483144) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 135255098540210) (lf 828750302432985110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2080595991) (lf 119856096297024) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1026943867054456876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202833862863) (lf 9371927890719907987540) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 7231889378995314442276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3547567) (lf 8781623070961850581072) (lf 1155205)) (node (lf 95668988559498) (lf 1116976278525181976) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 131948912115770) (lf 14966972615) (lf 14966972615)) (node (lf 8121016421) (lf 936830094205911060) (lf 8121016421) (lf 8121016421))) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 139646432919580) (lf 12416606357) (lf 12416606357)) (node (lf 48934106488855) (lf 1053962166686400576) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 7969714092754625363980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261056276323049494) (lf 136347495137291) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 35738356162593) (lf 1035927976698888236) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454570648) (lf 1080990361923141704) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 7674755344256643710998) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 116557561364552) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1008906378532044854) (lf 5973286983) (lf 5973286983)) (node (lf 53332690018385) (lf 8486484176279750525014) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1245316) (lf 3293515) (lf 1245316) (lf 1245316)) (node (lf 1433647) (lf 8412670144302153367576) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1026943867054456890) (lf 123709085556881) (lf 123709085556881)) (node (lf 991345) (lf 101166210785318) (lf 991345) (lf 991345))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 128649974579228) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1117021358502264896) (lf 122609976631447) (lf 122609976631447)) (node (lf 7584211025) (lf 972878683977744396) (lf 7584211025) (lf 7584211025))) (node (node (lf 14563942553) (lf 100059853537291) (lf 14563942553) (lf 14563942553)) (node (lf 15235342531) (lf 139646432968748) (lf 15235342531) (lf 15235342531)) (node (lf 122060489244826) (lf 8265105227498765598796) (lf 122060489244826) (lf 122060489244826)) (node (lf 16711876792) (lf 8191246166121964421146) (lf 16711876792) (lf 16711876792))) (node (node (lf 123156108132504) (lf 1117009263874179083) (lf 123156108132504) (lf 123156108132504)) (node (lf 129206375243971) (lf 1053942375476953142) (lf 129206375243971) (lf 129206375243971)) (node (lf 123709555343520) (lf 9372062999808240975958) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162395) (lf 7674638261661448142890) (lf 3162395) (lf 3162395)))) (node (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 9150638986443679940632) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 117653516124224) (lf 5839151123) (lf 5839151123)) (node (lf 130857656139946) (lf 5682263784414951669772) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 1053958868151468060) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 1026937269984591944) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007735) (lf 7674566191972782178324) (lf 1007735) (lf 1007735))) (node (node (lf 981871590588432522) (lf 125351036928011) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 1080976068271767596) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701915) (lf 9150621000632472748108) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388959) (lf 855785095008075808) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8338730055520019054755) (lf 1144040757645852683) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 9371909859828724056118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693667) (lf 9372063002007264231514) (lf 7315693667) (lf 7315693667)) (node (lf 3227943) (lf 7969849220534656024624) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 8191246185913173721150) (lf 1204363)) (node (lf 1035927981531652258) (lf 83567179153432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 116553870213178) (lf 6375989323) (lf 6375989323)) (node (lf 127008828350631) (lf 9150666050922397696102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 16107577488) (lf 1080963973643681820) (lf 16107577488) (lf 16107577488)) (node (lf 119311307530389) (lf 1053958868151468096) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574799) (lf 828747003226963980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782145171) (lf 4295196683) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705567) (lf 1080990361923141660) (lf 69823216705567) (lf 69823216705567)) (node (lf 119311441764505) (lf 1026943867054456904) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023543) (lf 7010501420816051503126) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 126450682822667) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 1053967664244621356) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699612367) (lf 8855446078252865290324) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 963853888912949272) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1026932871938015290) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584145481) (lf 972859990736568342) (lf 7584145481) (lf 7584145481))) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 1515685) (lf 119852807749660) (lf 1515685) (lf 1515685)) (node (lf 103367511432038939215151126) (lf 1026943867054456896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131407411994831) (lf 6494001588452941152268) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715094462613) (lf 3892674571) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926222913568) (lf 1144014369366392876) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909905947) (lf 1117021358502264904) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783959) (lf 7231844337501482516506) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528777241) (lf 131948912115719) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973352521) (lf 100060390490166) (lf 5973352521) (lf 5973352521)) (node (lf 12986944728738600517712) (lf 8486511197877514797142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 936849888703545382) (lf 3195157) (lf 3195157)))) (node (node (node (lf 221195) (lf 3457357) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8412697165899917639704) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1035953265466703930) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 61030211084331) (lf 855780694075883568) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 954875276826345500) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 963882476215304264) (lf 135804116066455) (lf 135804116066455)) (node (lf 7583965233) (lf 8191327223218675843084) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 1008906378532012043) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 119852807815212) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321755) (lf 8855419052257054507084) (lf 6510321755) (lf 6510321755)) (node (lf 1007675) (lf 6493992592248802672672) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 1035947767908483083) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 8486421108292781178934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181492323) (lf 9150593986731289870426) (lf 7181492323) (lf 7181492323)) (node (lf 3293467) (lf 999900283755282474) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112159850864778) (lf 3490135) (lf 112159850864778) (lf 112159850864778)) (node (lf 8781505959783715651750) (lf 4832198684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 126450682888256) (lf 14295916739) (lf 14295916739)) (node (lf 7584194667) (lf 6272559594774731063308) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295441557) (lf 83565836697611) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115755) (lf 1008923970718318620) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106505241) (lf 1117009263874179144) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007699) (lf 7010501419716539875348) (lf 1007699) (lf 1007699))) (node (node (lf 15944730714125) (lf 136347495383051) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1008922871206674476) (lf 125907840311429) (lf 125907840311429)) (node (lf 69825364451415) (lf 9372062994310682837068) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204243271902) (lf 1071957877122252832) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3020201989) (lf 1144050654123114616) (lf 3020201989) (lf 3020201989)) (node (lf 100344827939109294114897932) (lf 9150566945342316298294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162274341) (lf 8634112177562782056544) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244331) (lf 891817192172601406) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3391789) (lf 936856486981271620) (lf 155659)) (node (lf 1368103) (lf 1116976278524887064) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 8855464076158700388406) (lf 114362968260804) (lf 114362968260804)) (node (lf 125909249589412) (lf 9150666047623862812768) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385031) (lf 3440987) (lf 385031) (lf 385031)) (node (lf 3288702993) (lf 126450682658844) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 981896874993221696) (lf 14698569923) (lf 14698569923)) (node (lf 7584194637) (lf 7305577262904345001996) (lf 7584194637) (lf 7584194637))) (node (node (lf 30238650343447) (lf 1008889888743620632) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909018) (lf 1080983764853276700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865737) (lf 1035945568885194824) (lf 66526426865737) (lf 66526426865737)) (node (lf 111830139851395718072385586) (lf 7010555462912068419604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164982626875817996) (lf 9328721984) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1026937276495052932) (lf 1035945568885194796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025195735) (lf 8855401042256591503444) (lf 123710025195735) (lf 123710025195735)) (node (lf 3187075) (lf 7969885240535582031904) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3350935) (lf 7969885260326791331908) (lf 1597603)) (node (lf 1400875) (lf 1053925882802421784) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 116553870278714) (lf 14027448523) (lf 14027448523)) (node (lf 1108016365720846534) (lf 720652914045222924) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 3359083) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 112155286781980) (lf 1499315) (lf 1499315)) (node (lf 972894631594852500) (lf 1008923970718318656) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 110621361574202983892762670) (lf 7969687071156861091852) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 963870386419859607) (lf 119856096296988) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 140200551833759) (lf 1144050653250650140) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622493337) (lf 1144037459110920264) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523800679) (lf 999900282413105174) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 136347495432203) (lf 14966595743) (lf 14966595743)) (node (lf 126458200178887) (lf 1080992560946429996) (lf 126458200178887) (lf 126458200178887)) (node (lf 8265145767599913156766) (lf 9150611997831264501844) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 882806693040783396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 1053925882802536472) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901283135817486237712) (lf 1144030862041055290) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121098341) (lf 101165808181280) (lf 8121098341) (lf 8121098341))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 112155286896668) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1080989262411497536) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773452463) (lf 7010528436916257636364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393367) (lf 123151745122315) (lf 12416393367) (lf 12416393367)) (node (lf 6644359235) (lf 136347495383084) (lf 6644359235) (lf 6644359235)) (node (lf 104576584816600607743361050) (lf 7896161338824648720460) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2039929) (lf 6494019610548032061466) (lf 2039929) (lf 2039929))) (node (node (lf 87045020344130017658339344) (lf 136348770959432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 918834384642572342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 123710025179297) (lf 8634112172065223917654) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 7969849215037097885734) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1400971) (lf 3244369) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9150593950447406153752) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1117019159478976570) (lf 1728595) (lf 1728595)) (node (lf 109412288176133265261412394) (lf 936853183950094398) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1080976068271767580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1053954470104891464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507124760752) (lf 7305604288900155785236) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 1116992772475125814) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128261) (lf 131948912115756) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510321741) (lf 9150593979034708475980) (lf 6510321741) (lf 6510321741)) (node (lf 893021) (lf 7969741125347505913888) (lf 893021) (lf 893021))) (node (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 8634031089679745056822) (lf 1679437) (lf 1679437)) (node (lf 15772475619) (lf 9150621008329054142554) (lf 15772475619) (lf 15772475619)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 972891881070067792) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1116976278525018136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 9150620988537844842550) (lf 114362968211596) (lf 114362968211596)) (node (lf 7986864231) (lf 9150621013826612281444) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187979) (lf 3211615) (lf 1187979) (lf 1187979)) (node (lf 4362477585) (lf 100059853537308) (lf 4362477585) (lf 4362477585)) (node (lf 48933972254741) (lf 1080976068271767616) (lf 48933972254741) (lf 48933972254741)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 1116976279800709144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 1053965465221333020) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287234073) (lf 1144031961552699464) (lf 53332287234073) (lf 53332287234073)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 2214846487) (lf 117653516058635) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1080983764853276716) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025162959) (lf 8486484175180238897236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3252619) (lf 7010510435711887654948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 7969930297422576746566) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 83567716073496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 125351037042746) (lf 13893198023) (lf 13893198023)) (node (lf 1108016365720617126) (lf 936825696159399948) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436088337) (lf 3539307) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 123151745237020) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 1117010363385823296) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192090799) (lf 7231844329804901122060) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945346069) (lf 126450682527755) (lf 48929945346069) (lf 48929945346069)) (node (lf 139650795946142) (lf 918834384642424876) (lf 139650795946142) (lf 139650795946142)) (node (lf 1008925627905638552) (lf 1117018059967332424) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 7986798647) (lf 8191210135125922136086) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095703) (lf 112159514787912) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 100060390441014) (lf 4899528773) (lf 4899528773)) (node (lf 9371950412022486253726) (lf 9150639019429028773972) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10201727108) (lf 3195211) (lf 10201727108) (lf 10201727108)) (node (lf 11068532859376786292748) (lf 9150503878454858579992) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178595533) (lf 1080983764853276730) (lf 132505178595533) (lf 132505178595533)) (node (lf 991333) (lf 972865488294707232) (lf 991333) (lf 991333))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 11437512780695877238806) (lf 123151745351708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 1117019159478976576) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372022478413690945710) (lf 7010555458514021908492) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393365) (lf 139646432804875) (lf 12416393365) (lf 12416393365)) (node (lf 15235326147) (lf 125351036977196) (lf 15235326147) (lf 15235326147)) (node (lf 122610245001371) (lf 8634031101774372962380) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712122552) (lf 972878684917268506) (lf 16712122552) (lf 16712122552))) (node (node (lf 123705863905425) (lf 981901273039798279) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410416455883) (lf 1008906378532159542) (lf 120410416455883) (lf 120410416455883)) (node (lf 123709958062240) (lf 9150639020528540401750) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326231) (lf 828759099868315690) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 9371972893730832941080) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 1144050653250650170) (lf 5704933395) (lf 5704933395)) (node (lf 131407411765419) (lf 1071971068376105040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 1008922871206674460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 963886874261880904) (lf 48934106603593) (lf 48934106603593)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563))) (node (node (lf 981871590588432522) (lf 9328656442) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 1026932871938015276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 9150611993433217990732) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 828759099197227040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15235080355) (lf 1080990361923141643) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 8486466144289054965814) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772442787) (lf 9371999951612480929882) (lf 15772442787) (lf 15772442787)) (node (lf 3244321) (lf 7231979457584931782704) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 7969876249829001691198) (lf 1204357)) (node (lf 126455515504802) (lf 8633895965198249279512) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 9150666024534118629430) (lf 6376005711) (lf 6376005711)) (node (lf 61029808136231) (lf 9150666049822886068324) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 3408225) (lf 1302667) (lf 1302667)) (node (lf 16107577518) (lf 1008906378532012060) (lf 16107577518) (lf 16107577518)) (node (lf 102762974726246480931749908) (lf 1008922871206674496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856929871) (lf 7674521151578461880332) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 100615985504407) (lf 100064886702108) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956079) (lf 1080989262411497500) (lf 69823350956079) (lf 69823350956079)) (node (lf 103972048137830297584074776) (lf 1080983764853276744) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 991349) (lf 7969714098252183502870) (lf 991349) (lf 991349))) (node (node (lf 4228112411) (lf 123151745286155) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1035951066443415596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 3449251) (lf 7674611236765148987428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 1053937981793255562) (lf 1143997876692058136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 136347495497786) (lf 16040714439) (lf 16040714439)) (node (lf 6913040457) (lf 720658412006014998) (lf 6913040457) (lf 6913040457))) (node (node (lf 11879456909) (lf 3342703) (lf 11879456909) (lf 11879456909)) (node (lf 1466533) (lf 4832362524) (lf 1466533) (lf 1466533)) (node (lf 47834326425623) (lf 1080983764853276736) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203907735759) (lf 828752500785184780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1261056276323049492) (lf 136348770959388) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 175926223028272) (lf 1053942375476805676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1117015867454554264) (lf 1117019159478976584) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16712130775) (lf 8191291199919214952470) (lf 16712130775) (lf 16712130775))) (node (node (lf 35736342749213) (lf 119856096297032) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852101) (lf 1035927976698921014) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332690018337) (lf 8855419057754612645974) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 882806693175001126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1245328) (lf 3342667) (lf 1245328) (lf 1245328)) (node (lf 3288719403) (lf 9150539907251877609496) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 1035951066443415610) (lf 132505178579089) (lf 132505178579089)) (node (lf 925769) (lf 101166210834470) (lf 925769) (lf 925769))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 131948912115740) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1117024657037197376) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584210993) (lf 1071957875780075532) (lf 7584210993) (lf 7584210993))) (node (node (lf 119309428072601) (lf 100064886784054) (lf 119309428072601) (lf 119309428072601)) (node (lf 14161633475) (lf 112155286896684) (lf 14161633475) (lf 14161633475)) (node (lf 122060489179290) (lf 8412679180088710447180) (lf 122060489179290) (lf 122060489179290)) (node (lf 1040507) (lf 7674755346455666966554) (lf 1040507) (lf 1040507))) (node (node (lf 123156108132496) (lf 1035945568885194763) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314784459) (lf 1080963973643829302) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859683) (lf 8412724223781565628506) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163)))) (node (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 9150666008041444212760) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 119852807815232) (lf 6107586627) (lf 6107586627)) (node (lf 130857655943338) (lf 5903624713299868942348) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295408787) (lf 9328361479) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 1080980466318344220) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769431) (lf 1035944469373550664) (lf 66526963769431) (lf 66526963769431)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 126450682773515) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 1117004865827602476) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 8855491109851092566092) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310388927) (lf 909828290536620064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 1117021359777448042) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 8412697182392592056374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6778806341) (lf 8486529217773582450784) (lf 6778806341) (lf 6778806341)) (node (lf 3260711) (lf 7969930285327948841008) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 7969930293024530235454) (lf 1335435)) (node (lf 3288653861) (lf 83567716024344) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 126450682822714) (lf 7449731147) (lf 7449731147)) (node (lf 135805726941383) (lf 9372063008604333998182) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 3539297) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1116992771199516700) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1080980466318344256) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574767) (lf 7010456379322219577356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 9328656412) (lf 118209782210711) (lf 118209782210711)) (node (lf 96111964126363120197550110) (lf 1117019159478976540) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930391) (lf 1035951066443415624) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523817079) (lf 828753600967917590) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858207) (lf 128649974513675) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 1117018059967332396) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699612319) (lf 9150593983432754987092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 981868287690866712) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 1117004865827602490) (lf 62127843418185) (lf 62127843418185)) (node (lf 925799) (lf 720660610626617370) (lf 925799) (lf 925799))) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (node (lf 1515669) (lf 123151745286172) (lf 1515669) (lf 1515669)) (node (lf 103367511432038389123694614) (lf 1080987063388209216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 131407411994799) (lf 828753600296828940) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307280507029) (lf 4295327755) (lf 119307280507029) (lf 119307280507029)) (node (lf 1597507) (lf 4295442476) (lf 1597507) (lf 1597507)) (node (lf 52232909840411) (lf 1144042956669141064) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783927) (lf 7305631313796454940698) (lf 17114783927) (lf 17114783927))) (node (node (lf 35736342732817) (lf 131948912115723) (lf 35736342732817) (lf 35736342732817)) (node (lf 1663051) (lf 954863182198341686) (lf 1663051) (lf 1663051)) (node (lf 12986944728738600517664) (lf 8855446079352376918102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3490125) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 9150566928849641881624) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 1080989262411497530) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 59930565173291) (lf 936845487368699952) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 981896874993221660) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 981896874993221704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488510795824) (lf 7674521155976508391444) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738724379) (lf 1008906381418037302) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 123151745351724) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869909) (lf 9150566957436944203852) (lf 6241869909) (lf 6241869909)) (node (lf 1007725) (lf 7010501426313609642016) (lf 1007725) (lf 1007725))) (node (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 8633995060882726027318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15504023779) (lf 9371954915616207143002) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 1071957877793341482) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112159649513604) (lf 3178841) (lf 112159649513604) (lf 112159649513604)) (node (lf 1450033) (lf 112155286667292) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 128649974579264) (lf 14295916691) (lf 14295916691)) (node (lf 7315742821) (lf 6493920523659648335884) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295408773) (lf 819738698689216523) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 1035945568885194780) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882073) (lf 1144030862041055304) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007667) (lf 828753600833699860) (lf 1007667) (lf 1007667))) (node (node (lf 18143888187405) (lf 136348770959418) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1026937269984591916) (lf 125908377182341) (lf 125908377182341)) (node (lf 105784551419033653416149022) (lf 8265105231896812109908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204243271870) (lf 7231979448788838760480) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6778363941) (lf 83565836730392) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082885) (lf 8486511180285328752694) (lf 114912724082885) (lf 114912724082885)) (node (lf 107598678076771388835266596) (lf 8855473106447699329120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 936853188446388286) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p36253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46862408558a33f1aac3c148259126209242bc82710ad42c601c90b08fab235c3ea519d819204b4085519b81aa00a283ac1e30409418e03390628f6700ec83a408d8f660232847c039211d466606284290145465e0628aa38856028a546ca8d062a2a8a3e0c8b30f81465619a81c6a327017c89f5181868a4602427c8d9109d4646033826901450f8603483e0a31f03040e945858eda1612890c08d224204328c6c2e106650f9603483e4a31709ac0515187832e01748c35189885616ba8c3c0cd059244fa8c2c863088d1ede3db808ca3070b0417551818cc20f2a8bfc30f038d1eb63d6808c9183237c4608706a2fb0bcc175517b8b72112a8bcc311176544663e487d88f13004c04691190f1120064498800a2ef09bc36751758362132c091483b919220ea425c82710951ebe3d7808ca107023422590830f5945ce13786e2a2e3458c19e511d83c64472117c301045d45be2ae84710ae6150a8b6c26d065d45ae02f822ea2d30a1419e516786220cda8b2c8ed1037237c40d47a99002224c3d4513380c602dc8995163919e20b23cac79510d145861358214a2bf1da446688df11b91d2e38b846b0a16157c3a5479b8f3621ca8aec26b2221119623285bea2b723b4442c8df110945661488336a2071c941658223066d1ff63e487fc903320644759102919f234446747b58f6a02328abc87d113a23ca436c8df10d9455619b879f8f3e20623b9c7290aee1dca8a9c1ab06654546150831b060d23a647588e921f9453e21680a2a29b10e42d5514b816644b28a4c1af05aa04823fdc231011a44643fd5147807201528a2c5c509c9450e0f08617041d1fd646487f4a28305dc0e3513f809202348908110a27b23ac40c513b813e0cca028c03700a11e8e46c87a2a0cb1c1c3b49065117d44e689a8772a26f1c5c87e91358ed241944745133807e01e2898c8d90ff544be0c68179011a01d43d688d70f4144b6031803500f11e5604687950f6d1ec63d8808ca25702341ca87b1108b23244225129868a12e41cc5127819a447a892c03900a5448e03484270145447e88f808c8f9323243e451218f9223243d8511f8f66429c08547c591ae1f123c3c0490f0d447613b82d304291f6e45987daa237065408547d791b21f5a420c8d71081446646c87ae8f1f1fac0e4417180ca05c23c5c09105291e1e066808d0f5a1ebc3d887870f161e3c3f587d70f9207240b3857302191fde06981208f971f2c45987f6a22b1fb43dec8d90f79428603391148ff301a485047938f261fe288bc8ed1153237c454511584e608e20bac06501b605d2889c09101260cca888c1e30429443e17a874ea21b09dc45dc1e3042d1e663cc88baa21700ec83c432d80ca05d2195c32d013a0caa884c09f065d205e358877e8f3b1e7440b510783da07bc38a474b892621cc3a5879b8f36234a882c569037a16fa881c8290671440608c82eca1ff057c0c250fd8e3e439287dc27f066d43e6396838f0975439e3b485c121ce237287bc73905ea1d4287ac89b0f3643ce4188338a1e3079c014479f8f3e20a2877c72b0ee543b619c82cd21d720a4408c8eb102143a62de886d21cf237c44b50e58eae1dca871c4810a3a03f425250e18e2e1d2a86fc1090599230e4618706a1bb1f8c437c8d110dd220e44188eb0fbd436e399877ea1b304dc3e9c79b0fa5435e445889d1041435643590d391d6220a868c0c105291e5e3cb88150599433e2a18707110e234446150cd8976432e435887791d621da864c715004600942f850c78e6213e408484bca18b09cc11a50c384e208da860c379080d42fe292874ca17b0f5c2034465919e234444c445b88b6025423250bb8e560c5416550b98e3613bc2348490a16f005c0128382a16b079411a50b389b6134c07250b1817a013a840c351210142be034842f06a20f92856cd510c9e352a852c095013e074a849d093214a1392855c3a30e820e82028c0bb029a0142854c847214f22cc3e550a5834e424c39e85aa83d31da445288d111c1079e0f381e90e2913863a084e1085e0e8a851c42f0741428621883e4a13f1ccc39b85a4a13b02ec0d1814103a1426e37186eb04de426621c80a2a12f036424550958e121c3c2715093834e169a848c0bb034605040e9508f8176054c02741db8176055402841d583b602440ea508d8e661d42845c42b08c5422639a8750a10f02f402950859082420e46b8862a10301a421783dc89cf139c38584e0a0ff138c270874120f941ce034834b20e541f621485a986920e8a2d2c5a9013e169283dc42908c541e605f8052a0ef10a41d15075817e0142839c3ff084e0f72838c429074141be3b4833711ba237c415506d84060804014506b8ac21d6c1e2868120d31504833c7691106419647588daa0c709d411c506183d608d2451c8df1145417e126905d8ed2202c45e88e2a0b71d6c2b083c50a8d41662ae8542a0af232c82ac8eb11d1414e38b872309fe1d2a828c70b209f0bdc826c52b0ea105be071816ea0971c3c385862d0c4e09e410a5049a09236742788dbea09313dc2818d86a08f1c5c392874aa08b11f423f8028a0871d74150830f060941060f58271043940fe2ae875b0ae611c42a0503d8d0e159c1fa4ca7994e13dc27d8c78994f31d42868ca6a07732bc66084f5190540e61468689049940de21f84431acd) (ReplayFast.packedGroup 6 0x4a5c2b4892ea52f267494b8976a5371da437a90e0a5331784302529780ba017c94c86f3061620843f39296a5331d743b487e9252f4a14497529580ba017c3788705118e44f4949c30b12ed4a4642e8888a50f018402d9286a51f018402f9272a51b07fc128528b919e22aa944d2790fc54a1e22083f8a50b017402d9280a5071cf44eb873313e213dc39f896100be267482388cd1036410c4bb52818386061a93fd16f24fb49e4443527b903a49e646790e0a4ef017402f830aa4eb10ac22c80a2a4e3018402f86910d5649c2939c5db0cd149c633389eca4df10cc364526d88d6151a8a9c27322a549ae39e8784a4d3018c05a80a2a4030d241d041c7838e48040395267808201ea191c301064549961f083e50696103a8c3c0c3230d498e3d1884291af012425c88d721520442930c17f00e5497e2f38672863f096419a87b5104a0c7a92ec1a90a9b036c0b6416f8a9a05ba92dc6d50c221a8a92cc0732402072292bc0e102d9495605e92538076014a928c4810b0e154a927c0d5249b06840b651f38692136c8f94077815600b41f88076a49705b40b880e30aa5492605e8056a3671b8423145ef8bde46ca14dc26f0535187e30c861f0e2917c62f88714a48f03040e85245813a074214dc6e10535490e39f877ca48316442e6523f8182074404e8294a47b0d541a98714a4770d3c1c1523988f2128a91bc8a5110e150291ac6b70ef948ce2358540a46302743c5522f886a0ea2916c73d0b221e02915c1b1024148a68758336a44f1b043be49338cf224ca912c1472292488e00b804e8f1f1f143c752218bc2180a90fc6ab0ced487601b8052a43709bc14a521984da434290bc2950142117290ac1b30651484e13681b3232d48460d99098a41f1b3436585e70cf148361a08392a4171ab4051520984da0a52903c047070546ee0d791baa40b048c01283a0a407072403a92018f461fb28ffc34f070d47f62b58768a3e310e48f8509984f642628fdc43509b60e9a8fcc5e10cf147de3df87a4a3eb179c31651f3886a0e828f8c77b239947be8ea80eca35f00dc8d7512f815a05fc015912ea3db00dc02a51eb87e201d28f4c01700a9479e01b91aca25f08fc89751e58b7607228f1c2b30e29478608690a70025477e214845ca3bb0d2426383a0a3b70d241c151d9804e0e128ebc1e7040947563e287baa3a712e408851d18f5a1e3a8c2c7ad2309473e4118706a39b09ec36651cb891e03ba88cc10d2232059a8ced19d065147261819064a38f10dc2d451c58072013a8e1c32b06521cf48cec27b0ef9461e2e481d6a3031cf43be517b90661da28a8c68510b107a60f485fea28721f43dc51398f3a1c1a89bc0b9080a01ea897c0730f5208c2894c76910660ce21a7c34f069a1c52877c73d0b221df282cc8dd113616f281ec12b228d40ee1fa88eb90be2372177c0b900f10b9e173870d05dd239e05a81d08f0f06643c348e58eae44e2471c0a7225d138627084e2845f017c11748e1882e45ea46fc06123011616212858491b7098c8c348d9809a450a46bc41d225123463ab91369193329c81d48c3831e467245ec75d22a122de3ab90ee8ccf1d6433346698eb219a2332c7590cc9198e3ac86628a931d6c2a445458eb615122a0c75b0a8117fe38c85fe82cb01740b2407780b601da118c05f0461059e02e816682d301740b44395809a0e52039c05b00e50f2603083c8872701341c94399809a0e621cbc04d072d083e025820e82230124088410d80920432087c049021d042e024810a878f01841e3407580b601d245ac4412079125638d849489331c6c24c44978e36125a249c71b092508ce02f8232879701841e5476f8eae1dba182c75d0609151e3ad85468a871d6c2a148b38eb64162185c75d06150c263ae8308860f1d7418344918e3612423b8c7570ee1229646888c281a32344068487b91a221ea40ac8d110291f4646887d0913b2344452485991be236a426c8df10b1201e46f88068fc3237c3f0478d91921e323dfc8c90f7d1eb646b87ac906b235c4264833906a20ca411c8351045203e41a880e8fd320d43f4489b913a226a445c89d111521f644e887c90e72274439485f913a217a3f3c89d0fcd22b645e88ac90bb22f442e479191d61e42453c8eb114d209e41388b690d3209c434483f904e20fa449c893116922464598890910322cc44047f191661fc241cc8d910711da6473876891bb23943b448db91ba1da2463c8db0ed123164718768917f23843b44707918e1c1a3dcc8c50e0d1e4645f870681a31ee406840138f22004a3c6c78d00254706180819704be0c7a88dc0cd0092446a8dac18d236900d60598035009d45be3ad916e8ee71d5c3b950c380ce430a862c067218942d603390b4a0f702fc83d43dd80d20f7203fc06300fd0f7e03483de87c701a41f1423580ce08d211bc067046d08e60338238a0c3019c830423b80ce08ea03dc06300f501f6031807c82df01940b7416d80ca05b20b9c06502e546fe39a874ca1470d4485150878072421a8dec0bf2249076e01d81daa37709ec8a751b98346050c09051b7834604e43fb51b580ba032c0bb8164a36717b4014480b917a202a03cc06300f146c639b874ca35f053c02a51ad825601528d5c03f2353018c05a807883a7069c2e381d2a34f069c2d751a58b8e07528d1c5ab0b5a)) (q (ReplayFast.packedGroup 6 0x15c43b752db915e27d438f89bb25b6438296fc8c5115a19a296ec70f0c0a180c023834d07054b6e02c84eb0a0e13ec4e989d725b311e425252d786f212aa96ac2a705894a3e453880480b3016494789d3254715b4497528fa546277423d8059115e27d438f892f0ade272c94790e109d6128c1bc92b5937619344f3528f80b224bc2b789cb2546277423d876700c2016c02f88cd100e22a44a4825103ee4ad41eb89ed251e19a44f385d725930de430452b580b224bc2b489e3254627742a985590b1a4a9e06a816ca5474ad402cc0e700ba016c02c92c0a527114c2ea49778e8a046417540598fbe44f402e805f00b2277403090d30a8e1c14949405980b2039c45789f50e2e1d5c46e87e72545199e34a866680b3039c02e805b00b2119c23d848113a6275c278849310ea1fa4960405980b2278c07389770aaa493c073805d00b6174449781890fca202c95389ef1292114c34789ca92ef22bc4fa871f0ae24b2447690e512ee0c444ce52d390de2072968c68d0d06279c4f692cf8bc219ca966c315133901660738059119a4b263f092a2a5570f5c2a952a380ba016c9604059915e27d402c89d30a064a9293ec7e711b940a62f186028307225c2de405980b224bc0de92a280b30164073805d00b6060c3f4889f0b8614344dd4059a556274c02c85112545060e0c1892e80b34aac4e9805b259240a44ee927d0ae216e402c847b0aaa154c25092cd249e3ad2966c0d5008a100c03d8f51812205b202cc43b00b201740308f51093a15542a980d5137610f432689cb13ce103c1e98603007a4b2e2f28028a4fb4aac4e988af13ea1c7c87088d3113624bc88292a2a05322bc4fa871f00ba01842ba927d0a893d468148f51094603542a88172a5930ee44dd52c78aea1512962c05d00c2119c23d854713b93aa64f68ea90cd14b0e4378492a557039c02e805b255623343f092c1831224ba955c503115e27d4952c71f21c14a1622092838d0e0fe293bc5e50bc600a2938c56925093a4e23d8552915f22bc444880b1d264a9c4f74e93a54a27b494189e324ee27742c588af111a208c02e805f24e23a4c3c152a5a506278c93b89dd0b1622bc446882300ba017c95589cb254a3a4c8cf52a593de1a1c95252bf8e16154a952d2a5129149de93b89ef115e4ace444880b254f4a9c02d805f25122522952c8af1112202c02d805f25130a241275277a4ee4a0c4f1928913964a5e22986e2a51322bc3ad856125121ccc4f887172576419a944c77f061a22bc446882300ba017c95952778d5627b4938c8af111222b49388ea98d062522749c30d256522be02e806124ee119c45789dd256a151a457c8af2506278c95292770e161df435586b70d721e0402c805d00b6121c24084890752275c944855707be114c2e881a524d2028c7548ea3039e12e40918e92a51312243858781035605b293bd277125d49b62af926ca4ef49dc4e988af2506278c952805900c2016c2b6929713ba1554944843b08a2116422989bb13960d741fb885b10de42e44eb873d0f021df40d592bd8d72028a944d28313c64a9493b89d30ada017402d85d10b9a06d4275818725121f8c3c088cf0e7e1ccc4b0904713e14a26186927713a615b402e805b00be061c3ef8977227a0c2293bd28313c64a9493b8781061a4a242e885cd036a13ac28c8525133a275c4f8872321c24ae68b18338a51324bc457928313c64a9493b877d0d6e1ae43c0805908b2114c05189cb035615bc2aa929713b949de39989f10e7e258439e89d7115e4a0c4f192a5125e4ae494492710f064af493b89bb10b613ec4679046a57b17442e686e9034a149c9235289a506278c95288af0e6627c4497871d00ba016c3b392bb1396114c2e885cd036a13ac9448186a5771a3c4a452b98e6627c439f89610e7a275c45588cf137613ec823527780c2016c21d8453139615bc1fc48afa506278c9529277115e4ad44ee92ab253e272a95bc28d049d4aae1eb85572556154a952c05d00c215c42c5859113ba275c2388548915f1d9c95288af0e16154c4ee92b58ac624ba457c9ed00ba018402f87810efa0c343488667115e208c959c30912ed4a9695287810efa10cc958c27b0d914a9639989f1254a27ba94fc56f125d49de4f7928313c64a5c4ee858b253e274c38d927713961a1c94189e325621d744bb52b180ba018402d88dd0fce217c1fc843b125e17440da8186a55f13c493dd15f21c149de94f89d32506278c2c589ef254e4abc2a992b10efa1c7439e873313ae27c4278927b24ed4ac694189e30b164abc2a983d713da0f3c4f792a700c2017c34886c90cce09ec457878110461ccc93b89f0a55f4a0c4f1858b0e161e043be827b255e0f5c1e786c8a55f4a0c4f1858b255b155c955c70b0f024aa60d5924aa54f1a244a4529f93de4a7c39989f1254b194c4dd52a381fa242a93bc71707ae27b43ac9277254322b4462527780c2017c334870324ee25da94fd28313c6162c23d85550aa61e043be81ab04f610cc364866b24ae1c5294bd28313c60174030926d0a8a151c4e9857108ce11c44eb873d0a32137c2e6907d09454a0e94b928313ce1a344a4528392ee4a0c4a4529da27a1f7a941d2970ece4a0c02e806100be1a3c3418689139627b44f785e10d5619cc3be877f0ae20c341eb830913ba20844458544a52f) (q (ReplayFast.packedGroup 6 0x1d424a9c953264d3a960bf81771d493c3696188be93074ad4248496f80c601947864953803a025c090813d0286052c4a981290132018c03282f912fe0ca44b7932d038625cc9168983062a4cbc998cee302fe3a7a997c17702f23a0a996c96f00c601949978973245a260c18a932ca65f018c998932f1dee4cce0be8eb4a66301947a1932f8a1a25c2996cead1e7605f477753298e6e148c3a8532792de254c00e8097024204a404c8329264e25bc4a98097003a04a404c8329011e018c03291b703ae48b44c183151e9a3b4c0be8f0aa64f018c993932b061e4ca2995ced302f23dd2994d32700c60c544c1922d12e6070c755817d02763bb2993c0651e723d340e1830f062a25cc91689829e1b3c347a7817d1da94c9613881eb042d4c8e13588baa6431a0c115931f918e44f4182531d83e207cc38a531b80be095c3da53198b5a02442305317883e0d1430b8398a62b033489053138b6a160a988c65b046d4c3e3938770a61b0304985c1a501454c2606081a701454c1e21b83a6a60b09a485a48e991d2232a981c5db0bfd4c061f583e91d09457e38b915f208d4bfe146906ea2b7456c2a152fd886e1df28b5c4c706aa1df430c83a28f5308fc03987a922d54bee33083c8a5f31f6c3d38074a5ef226c46e51cb8062472a97ac06704e6028a979c675215d4bc606480cd1ce94b860d28328a243012489052db808e00a2966c59106554b062f492a38e861c5294fc25703be08f4118528d884618441ca50338142025410b801900a527d60d480db025127c626389ef886a0e9a42dc42f10b50a760d5827306510a5e14e8093052d278e18d904720ae43924ebc45f0ba1274e82a876e937714ac3aa499d88d213b4249492f8b7e242e44d88f2915f21bc477489f8e721d3a2a4c4810aa9016694689d30a9240cc497805913e2017402d84eb113e278c295851f1216275c075846903124374249489f925e227c938899c913f13ac819892f00b227c445789f50fc61fa4437887b113e4a7c0de890b0a4626ec4eb857708d242e44f785bca53f1fa444f87e30fa213ac819892f00b227c445789f50b7e15dc4eb8523121603ac09b528da06624bc02c89f1115e27d402e805b0a9213ac292851b0a52278c4eb890b0aee06f488281870fc2225a819c92f00b227c42b6856913a6278c29285489dbb1c3c30149ef89d622bc4fa872909760eac4dd49ed88f6128a4e5c275216925262928ea890b70d441d1454990b6152407389bb00b227c44e5870b0e6e128c4eb89d308d213bc38d92a3092625244f792cc939701644f88861857e1d4242dc9490a92216c43089d313de0d6c4dd805913e2272c2778edc93cf1cdc4b049cb8a92039c38d92a3259a1262430c0e706f2279c07e892f12162184346805b00be4a32430c05d00b620343f381810376267242dc9cb253e0d6c02d80611396152442d83fb10c21fa4073805d2581216e340868b13da279c1c5c2c325310e061c0801b071515264dd854913a6216c4f1903312914ace1a58382a067159445789f50e3601644f8875700b6017c4f792cd118a202c12881f72066279c3a692958e121812819c8af13ea1d5c2b2850106c24a5424849ef80b227c4346868313ce27b42f0875513bb0af4302485b937615244e9805d00c240cc93689dd10b6252434686890d1e1a0c4f389ef139627b422985e107ae175430291ab0815216e02c89f1137615244e9806100ba40cc93689dd25461c6c45789f50eae216c4e592b313ae11a427792cd0922124c1ad836113ce231402c89f100b6017c405892f129203ac128890b03ee0be4968c2c50e221822966c8af13ea1d5c95ac87311b94ace39b84810b0e494426f83d3079e0e8a42dd2a300ba018402d835d07f6216c430886f0fd242e44eb892f0b0e061c828c1b50b9d40ce2a489d30e364a8c44687e9111640cc95989eea06722bc4fa875700ba016c46e8949125e1a3c0c389cb036a4a4a76ec9d70a121cdc485896185f21d422a4cea913ba22bc4fa806100b612ac252846708f215244eb888711162214394857d10f623cc44b92b5097a43944b089e30b4a15742de90331dba10f420189ca92c31c2c02c89f10ea201644f890511216042417a8960a0a301644f888af13ea41449668960a56b22bc4fa872900b227c427a84fd13c6242c8288961133a0c548724ea988f61292333c3d724a1016602c92b48a9322bc4fa805d00c2119c23d847913ba275c2be854887ef19f4333405980b24b6c466888507ee278c75489cb25c2232c82a87e1115e27d438f87170eae0174030805b10b2252449786890d06061c4f789ed036a114c2e885710ede151434889dd07ae4b42970c92f0ac615b44ee92ef13a54b1623d84a8a5770c441844ea9a53e4b6c46688af13ea1c5c3ab92bb10b10fde754835b25b623344428059109a0fdc4e98565115e27d438b875710b22524341922113d93aa603092db119a221402e8059109a0fdc4e9926d13ba159428188cb20aa22a443688af13ea017c24884670e024b144e58ea90e3e17841eb855325c219ca962c05925b62334426888507ee274c2b2806100b64aec1fd43f780c2016c97892c509520d6c1bc89bb139610f41fb52f18aba159c4ee89cb25df11ec976c37909514bae4268896a5d30464973c74509d14b963a282eaa5c711e425352e18d22) (ReplayFast.packedGroup 6 0x502632b86551a5d42660599098a80f02cc03e540583ca0812a01c47b0aa950060d692a6a1ff158c87f53ff8bd600a29fec34920e14fee1a183e9078d430e0f590c2a7f302ec02b5243865e490c19453f78862153c2d553f58bda0f5433953f384d6085a841c25901621b7484153f1808201e23c4c05d019a06543c453ef89e613e427f8d9ea7db015c02a809500360e829f5c2bd0c114fa608687c70f7a03c29f3c55f08d612429f2c76f20ae43829e5c02b27954bde97b85c2a7c7171429c85a6a7c3063c0569120838f05fc05381c6a7bf122c38a4ea782fe05dc75353dd867a170c9edc89b10614f660ce84b902194f5e1ff90731d520e0a9eac28d06794f4e0bf80a700e94f463a282f0a79f00ac0be80eea79b1efc3ec53cb82fe480a9e4c70b09493ac601580a71d614f1e38784a8a78b0de43ca53c386f23b7425453c18e8213a23cac5df0c0511263ca8448a77f08ac82153bd8e4643829ddc22720854ee63378236a76f1cdc28f874ca76b177c30253b38e1e1c2427251f78bbe182279fc54f0659238e02e88e28c5f213c3f9462b8c5e1c243154eb182fe47da751cea31e7e05f47584ea382fe05dc75153b188f24bb29d7c71f0edd4eb61eb8672a7570c4487e53a9868a0f1a98ac19526294e9e15f8ea8a3ef01d48fb80eea74b15942df53a388d212429d0c29106794e7e399874ca73b083c3e5811093a7274c44a539b862a22dc9ccc337272f20cc47a50e9a1d21242867c72f219d4e56399874ea7271ccc9c8c2f90e9d4e3e2ef862ca2871cb48a190f8a71b19bc3388626a71743ac19c538983524e1e267814902454e161a083ad07254e0e01d8054a703006c0108027208a129a41dc83b10a14dfe21b83a2a6fb179c33d518d84ee46329bdc34b07b92156065817d02cd1ea639f877e80e7441c10a400387921a8c449885480030c0411f800302ca000400687a880071f743ed88010f4e08bc0018072a6f314fc0b447a984ae1ea29bbc195019a04429bac48326e70d6438a537184ba083a88cc195019a05dc09691189e773cec351536f81d60ce4249936d90de20b29b5c71526d310cc335835907bd4c8692e84e285bb1644877922d0a323d3499a93210b9a46dc16e847909be128c83e86190e294d9e9b3855f0ac62bda9b3cd910ada2c1a9b2c8c5115a198a444c8ad11114d8e091801d0145433e2b1875b0542057c86748838a86220c0c353618d624d7e39d877ca6bb11e49adc7450e294d66240855310b613a29abc47b0b92172c2aa924f1d51272e2f091f9139619ca9aac3d708194ace3028603008e4aca9a9c68f00e24d46462885d07f94d3e3a284de91d715742ba8540916b159c47588b4a69b1a340ff828504a54d2e18a8338a693149c7545347808201fa9a2cfaf1f7619847e1534380d2019c3848678a68315b40758966a67f1cbc2ee9064902f1cec40b533d84923b1299dc30d12b1245e3408916a66f1cd43a75331868a1e22997c44120b14cb697b85bea657147c961532188f2164439e84e2a5431c3c3024f9d80d2019c8fc8063004200547ce47b98f7221cc24851b990e61ee286fc3c5207d432e34887709dc33bb477081791d013e761c3840c9e9b146496c4f3b91261ed2777c243047a3b3a75cceb9047e3e72771c06900c6114c2054ead80d201942c585569d3f0f142a0465f80d2019432f49ad8e62437a4b3c46909e6124a493c56d0e62042427980eb097a432c249491b8eba4ad248bc5db04560f14334465f88f6156209ec9ad0cbe246c00e8097024204a404c8329122e249c09e82f9126d249e9948937054201a4032892710460c1c0af91a113c1249e03288f5124e27840af8f4c924f01a4032848112be156c4fe8571116d245e00e8097024204a448b89670a464b0c09ec143027a249a4d6c65f1236007404b8121025226b44f3c52313cd26b64b3830f13512666341822b0616199440fc8ad103d26562ee8683045625be950866492d744d43b8495f80d2019424085990ab5256e0348067243d25663ae932092a74cac7a6492780c6019448fc9532661197e493801d012e048448f814b028a04fc48d865f267a245a32fc91b012e00740948121123e249c0a58145027e1474081933d0cbd249e00e80970242247c094813f12be249a48fc097003a04a44af932d123e249a4abc7252675254e9978eef02fa3ab2493c91b124e256c39282a10206026404b8063065226541878953059a4cbc18389339036204a48fc097003a04a499692d91236026403180650652247c48b895702be24cc916896b06223b8c74f817f1e7646e47a64933812e023c0eb8958923f007404b812912de247c187831b135a266248fc1030cbe057c03180651dc63a7c0bf909d1e75197e39282a10e2e1d740348067124a247c235855f061e0b34409881b1182216482185d70cbe24ca4b7c7250542040c4b7891f061e4cea4b7c01d02be4cdc8dc896e8f2f1e5c4775331a6623cea99cd3390599256648b895902be4cde0318065266e3baa99ec15f00c6019479c8e9d02fe3b8299dc2cd21c24ce63ce88d4a66f3d0c0bf8ea6a66b16442e7532d803a025c09d8120935b48b44d6532788c6102a876c5750a85257e0348065234125664ac850312bd26664cc8503131a0c3c4ac499993320c3c4af49538e4a0a8418790ec9237254c48d52c38e6e)))) (q (q (ReplayFast.packedGroup 6 0x13dca4e93aeaa674e643b854238afa508aa98c4790a36128aa97c62d0c5254b621b83a0aa57520c18a9398a94311c4a5055298eae1d6c6f754f78eb653daa93c8592a4b20ac19e5523888201c41fc552186b2180a6bbce210d122ea25d3c57722092dce5b98d770d1e2e9aa8fc34b07c52dce343868916e5547643d88869c23384432386531a553846708864d1a753df61428f6e9ef73dd47be876d1ef5546e23885409d2b042474a5519862a1dcaa8bc6b50c5609ac372551597fa32e418a8df4aa271d0ca88c5eb0e29543e2be85751b815436a868ddd0ac62c4aa86c55d0ad22c22a85c3bd07760ed4812550988f6128c754834b2a0f01141c25505998215a456155038e821c52879c7e721e5358e6b18ae90ace2c4a6b1c56f0ad2359a571cd630ace15a45714d639ac615bc585550188f6011c02184a8a9a30c54837530f850a41ba88bc6a129a2445c9874d539b2a15846a94d8b9b1615742b18aee9b17362c2b48aeca9ff1a3442c54fd88d611a46dc4b038ada2c0aa7dc36506c2339aa66d4cd07c153663b794d90b7917de2fb9064a9f31a2c1b289829607157c2b28b02a9e3109ca784d618abe15ac6b054f788d6260aa7ac5031a2153ce2af85651bbd53c622983e0a96345cca58516180324582a77c5770edd2a5e2b28a96a597182c302837d259543ee18690faa2e745cc37554eda732520a8bbd1770dd551a644d887d10e61ca4234857728d153ae4199168a9d30bdc297874ca9cf20b43e88136a8b315dca2c49838e36260a945d28b24e5539624094e38e8a046427154e188a61742a6fc4530b9953760e19281047e0ceaa6dc7330ef94d963489364a9b310ec34886e2a9af53341ef54d5807e01fa9b9c35726e5534e9da862b0dce503c8ae4dbb89e2140c6dd4b6f8cfe2dbaa66c0a1012a5332a68c5dd0d42198aa67c6e30dca09ac6b5c0c505292e765ce868d0d162dca5cecb9d0d1e35aa5b7c6830d022dbaa66c29529810fee03888dd10be0fea570c3830c112b7657094cd15ba159c57754cd8ad215bc6a44ae18ad615942b68ae0a9972be42b78d50a993070c89454c7862a44a2a62c4270b99530e0e19170a983109c21986e8a97f109c1ef54718d0251c2a5ed2b5093152ee1b293a2a9731d0431354b78aee4cb2a5ac351085e0f7aa59d01f20360eac80b54b188661b3a57ec4f115f952be13d86e8a95b1d642ed867f26c952ae39e8714a9531cd431854a7812a0f92a52c1c30376298aa51c15f15a152862be8540a93f1ca42be88e4a93b242c2de549b8212255aa4cc3e5084e103aa24d4491581525e28685111485466e03484a3094a0d2c8cd549583765222a49c6470c9234f293cc71f24f1524692785cea91f070ca46c30f2571522e0e19489862a4ae2a43d0d706154f2e39193caa90b06ac19753dba7b60cf20c1c885030545c68b890e0a4e719fc93954838e560c543b8548186b20f92a3cc43304ea51e2833d06724d951fe39d8630a8fb0d641a58602a8f707cc0f28604a8f308dc01383e4a8ef140c2838d20a8eb140c2838d2282eb06a40ba5375a6ea0f92669c5df19a5062e0e1818aa8e749f40c554718bba4b7a7f5c7270d321dba669c7350c4d332e669869919953f9e7f38f6f0b723faaa37c6950d4237faa20c505288151b627b850d19dd51ae0e18b2291d711ac4755469892212ec1d585bca8cf121438a50d588d649b486a8490a8cb15f46de5463890a047497354619c0a15d46f6545fa1a622528bdd17b067523a647490e0a8bb17748e748ab914a22ac334545b86223182a2cc77312164e92478c8ad11e21dc2a2bc1c325734ae482354558d324c3aa29c1a101454b7e3ac92dea8a3070c97b544f8d0a1da2a26c67d1c2d512e28085031a5d51260de8a30a8771c64a1d54478e661e02a22c1c319ad510e280850309da3432a20c50109da28f2a1fc4f714a150f68b28770a8771d6433f85db25bd50e671086851c254f2e27b927a9107158c4414003883e000a000c25900014d4e2b79352a2d713348b549e38e56278a92cc0a724b13bbe05393ca9d733bbc75c531988564c62989c4172625235e0ce88d68647097c191525b8846496a897c257225d50de06081d6a133018c84c53cf81964f3a9bcc19926f147ae05591eaa61b09b4986492788d2249a930c02b24c14b1e2ae92c6a50f1a1c943422f84be08ba470c0af11c1237e20d88de8b0b067c2c248d984c22362a0ec1ed28394fee20993faa7ef06b49fb4f3f835a3cfa9e9c02b27a54c0e33f930285bb1cf416e518d835e46329c4c0db271150d618a88b6933b15944ce5187834e461a461c049118550ce13990b482df06b40b7506184e24182a18c3e107be11ec1a584a8a85f0e14251542d828a4292a15c43904ea028a8eec43523b950a622085bca84f1e6c82946078e9e1d34314862704ee0b4c21a84c72402444430354258a4a1d42a11c7290edd5086403824ea83f09ac10d541d85a20862a0dc1e304314a2e94590e0a8331c4c1765417817201f2a0ac43903661dec2d5537183c24dc2999c5990a912b7e2af8ade9e87191c31d8c5c9adb35b47a186870d0a35aa7a1cd6d1c221a2c6bb4d6d8cfa1a0433f8d6c95bf15b42b58ade9d4f3a9c9998f42a8271cb439187291c3d50463a287430749503e3a185df0c4d503632a863f1a6d502e3a284db05d9) (ReplayFast.packedGroup 6 0xc4462254f3abb253cab2cc2ed2caf037c38a56558126024419756538e8a519ab28c6790d5e08d2b27cb5f0a062d62b26c2a9055600a2b22c2ad2c8944de0209136ac972da45cd85011705134626884c50e29592604980950d9d591e216845cac8b0abc014564388561172b20c279042d58feb1f8a3b0a2233cab1fc50b0a062902adac71f2b694f9638f93e4ac7b1be42485637838a159cad9563598460c6c5e255b3887a170aaafc5771b715536aaf954d2b66367aaaec745090a0abc38a4bb38ee22ecc3b75415ac6e58d4aae53d18232538c273848307452ed6a0a85ab0b4a06c49e84bb3a9060c445da8575176544063a29100ac771c4c17452e98a6e4ba4296543d862250f41845639a36e2faaaaad555190632842808cc0aaab5554283850318f158de6a28db30a02382ab1ac5070a06349aac9cc5120862ff2a20c311060928b61878a2c983b5104ac94bbf983a0c6c5df5633862a0c445dd5631823e4b9ab17ccb90aea3302b16c81511dd035e06b80d90e29580e38f9602ac57069c2d65629a81a34d43218d40ac4f0bdc174562586223f8ab11c20d217558861068e00a50710fc9414d618b26047c2744d539ac2354ab0fc48707bd584e1378298ac23584cb08850909e63432b0ecdb114ee13cc6e843cd881649941e687f89417282c283850b1411282e5ac851314152946283851314a136166c2850709e234226c2ccf909f63612b0dcc7309f6324ab0cd0552905585e235855f2b2d58563a08628ac27362452b84fd19f9584652584ef14b548ae272922b09bd416e63a8bbd021228ba450c8a120b5583e3938dcaac1b0d241d246638bb6198ab05c3c51ab5582618a8336994b11ac2348ca4abfb0d94afe56078b224d82b02c72b062a5812acbd597118d455e39491570edd581634a828d2a65580e394872b17e558069cb8770abff02542d755fd86c233aaafdc36506c2337aafcc46b08e23622afbc455089a028a444c88920b5360627b8d80a7971c5c9e555398eb21584a9c55f58e821c549ffc5e927fd57cea898028abe30dcc25455ef808e0e14af6c0270409455e8ab84bcabd71c142a154d990da5362474c71f11d149e63b9927911dd3c560848f14a4ff13dc93f528b877e4a2aaf4c3bf0a81579e09582faabcb201c41555e38d1a19fc5d455e18d624d8437295dfa4261b8a52cc50b09e22962aeec33922c6414a939c3bf24e522864509302aa3b11c4a8e55db86ca576aa8ed51d0a85576e1b08ce0a5234a441fa54ed862a1a54a7655c5811a22442bf54f3a9e636828adc72908e215f48ad90e4ab0f511cae285a6a8df51bcac38e08abb315942ae8d94abaf146c96c492f925e4392aeac7352ba70bdc3a755d18e72443aae7c44125ed57361ad840c93a71ca434a89d30b7d36de2ba85771b6d23c647895cb8bb61992ae4c5650aba33c2ae3c55d2b3d571686d8439288d5476a8e84bcab8710c42d355c188664dcc1f255bfa4da56f64448662a5d74bac1fa4b9d8a3646fa5b7cb6f1739228686988a0ab7748f41d455b984f201caac9d59319de13e451d5595ab2a340c2798a40ab6f02542d655b5a1c2415c3b855b38a1e33f293fc72324fd56c604f845cab5f1a3cacf46078bbe181aad6c6910ae2536aad5c48320d956a638d959eab4f1cec3bf55a585222d2aad1c82b22d1568624194aaa9b3225c47694d8ab3f0714aced4eb0ed1566e2418714ab331ef44215597a1a6150aacac4ef0a122962ac9c4f50a1e2942443c88710de4f9aa6cc7290aee53627f5c5771fd556462b8958f861a511a863c4710ae6431a380c3c520b6151438085710cc61a44a6d558d8d2a520a3a9c2f70ea5562e3938d06ab130d6c4c155878d26380aac2c2852735560e0f1862cab030efc1fc557f90b223b43b7557d8eae1d64711557b88620f7aabcc35d217155de240952ea55f1c8c95755758ae21e02ab9c1c50679353e2b89360965f2cbc3478681166d2cbe5ef8683165d2e066a7868f0d022e026a7cd4f0d062db2ab8c46b116555be08c93d0aadb0f1486a556b8032009c1c1556989aa1c52951c5df2545559e66d856719e554a63ac9528a1db11ac87655638c86558aaafd55f2a99559628185070a162902ab1c65919ed2f96392872117c9558685784deaabf14142848d24aabb36842868cfea36f300c2808bd8a0ff46dc83f555b8aca157c6ee5555aaaa325aaabc285066d55562868c72aa9f2f8c2838bceaa9b299c525850114ad51b621885aca64f018c034808f01364c9aa21d54f288651b4aa650d58abe4352aa7d5572aaa553aaacc55d1b25555e6bf8d9f09f633caaaac4f10a0e340aaa9c3a10c555546885840a830715740c1554f9a4a13bc6e0554d9b1213d467e554b8e3e1c943908c10830745bc2b98182aa9310c421994daaa8f1c5c93d55458a2213dc2868a3caa8711e4a555541aa8213fc2898d02aa83290427d8a58a04302542d34f858ae637427c0cf81204216ec7c24f818b6e16d47c0501f9f06407c2dc9022aa7f1d6c3ac8bf8a537235494d5499a9321032a9ec0a10b4d54ee0779115039154e646390d320b54cbe2b3932ea24f0d2c1ef4b758ae6060c81f4b7396e61a04341867d16e937ae0249126971b2e346f58683171d2e3633e8689171935de6bb86830cfa2eaaa9bd5370d021a0c5bb553797521a3c6bc55358aee)) (q (ReplayFast.packedGroup 6 0x551ab8bc70f0aaa15641ac957aae2b1cf43be85992e2710c41ee488f8e261c34271457f8afe059c3eb888eae23179c314570f8ac62162b86c2a10ad24a0418787df227a0c1aab0c7f92ac159f6179967cae17225c47685bd0daa1dba86bd0d70a85563e9cf84eb10b24cb441585712b1e0ce23cbc72b0f2e22da019c3430066004aaddd10704315076a0e83a92b76009c16c8218ae1306742599680ae0f10849c25705817e2a8e0d98aa2ae07106c1a283928473032c0c6816683e708e411a81f30ce53cfe06d8f3ea3a706748e95701817e1714b2156ff8bc219d287dd0fb0dd15bf635586e4adf71aac33a5575861a55d2b7cc5710b7d22d634388b4ade75bcc17856f7a72e59c2b7ac3bf0ce55bce18688e8a853159ca14516f82be45bab78c2a105955bbe7dc96ed89723f02b75c2a1061e0b2ab73c86d2745572e38882f0aa7f4f1c30454f1a9e24992a7fc275263a08da191c197064552f609694bc8cc719fc3314d8b8cfe572a581cb031b1551e63379478a13306cc84c5261814e4982943c567250d314e3ab8c52a09f1ce4827533f8eb24cfa88fc049223d0c7e0c8831e8f0f01743c346078e6a181aa5ec18f2d012fe601c90f097cf1c64a7f4bdf8b7a242c8724b2f8e3652f250bc561117d258e50b896318292a6e2c885d0942f2f0c50b8a9b03765b9c2928be717be2cbc2e8858b17f213aca9f8a16add3011485b8100adcf2f7c59785d4adcb18ac31496e38bd20e82aeec1bb2db9304e399877d04f6511a5efd5dd17be114c609865717a95776aee8a1708b25b7e0958056abbb0f9caee80bf08bd57762ca842d08a2536cb71527b8e761b1c3bf496392c65b7a50bd27b1826285c60a865317a949ee50b89631829285e93d8a1698170a448374a17942e577460a96e512c72f544b1864118165786af08816adcb285caee96e3982a5b7e32a8c12aaf315acabc55dd8e664132a75c04507052fc62cb85d0966f1dec2e84b2f966e2cbc9704bb9834a4672597cbc30b222fc42c58bf908e215c45978c13036a2a6c2b18291067a20ac442854302be2ee293dc2f9142d2cbe59b81b512c62cbc5f394eb0b1616442cb8bf917e249ec3bf92bd039e2a6c50b84f32a7f5b745dc527ba4f653ae59b92e18efa1e0413d92e0965f2cdc0da896305ba2fc4597877d0f0248d413d830d034a028c5e181cf0186285c2e685252bba3052597cb370b8e2cbc3a68c14a4f717242ca89630ef649ea597c5c90b2a2cdc4b18b2f0efe49ee98686e8965f0b745f887230e2e162c5fc953f0b9216542cb89630d724af493481cf1536285c2b184ff24f60f345974b3797861c7439e8733182a2cdc5f881b52dbe53ac46a56dfadbe4382b70c52709495b7e27d8bd4a57b1adc95e56dd8ac611ac075849321ba43fab6dc26f26115b662c585d0adaf070c2b485bea2ef45dc37156d5adaa38843438d78adab19f43408d7aada715d445b56d1813a027c36556cf8cea418431856cd80c601a420656cb80ca01a42ac56c9823a1394b3b84e2ad8f5914b2956c582260bb2b61c70b0e1a0392b60c5e306ee180a000c0a900015afe30586050bc60e0aa7bc55f29ed504e38f9412ad7b188438a56bb8ae2173ab5cc5dd199d28461888a109f2717849598f92ad6f06cc1975567aace15942b58ce0ac731d0c316554faa9e58e2196c1a10659557ea87955f1bb959d6b3a8cd895c31794570559b8e8a566ab5ac57720b1221e44388eaad67078c88052c1854e4b02b58c6af2d3e1ba2b57c22b04995ab63218c7cac37586c278850718e9591e2c385489f47591c90d8fa2ad1308f419b4b758aba2dd2629c75b0eba314ab43c37708fa12a2a33c6a90ce94cf69a786e6a42f1bec8724fa38dc6485cb234f998e82519a7c9d66f2d0d07660d2965503b13e467e7933d1f213b1e75c8fd11d8e09247c94ecb80d25a2275dcebb1fae3b441218fa29d773aec11e82491d953aee75d823f1f312ca618a831116515aae1888306ad5359149ad56a7885616b2b52c08f01320a52abbc70b2aed5a8e315961521455a861348238a6b712049ad5553ac2a554ab46d1a30aad4d3e050968ca5d34ba49a7569f84d209bc33a569d84d208d2b4dc22b06095a6629b82fb200156c604895b0ac8f591cb2486e4ad2f06a409156959fc63b4c1248fa4ad27011c3015563aac6140c28396918c86347ab47d6552411485e0629216a437592490d568d812a0a528f5c02d23d55a2e0f2823aac1736e4b058dcead130d2c01454c1869653041ee565bacb630b42838c40acb7140cb2d43e387c6178c1a58608ad0f4b3c2f0965115c300640138ae0ad0b08346cc5683821a001c3d6568181920432b3cc6e508a259e2b33c35707b9583e17682e9035e048aaa7d54f0a1a599aad5d66b2ca656aaaffc0912bfd14f640d88c10a7a0c1aa09d4132c1d59fe174814b05e159f608c910125ca59ee13b8216a8db51b42ac567984f61b3ab3bc43507454c5625c9314aceb31bc1878c18ace713ac2739442ace30c4419c566f8bc24b3c33c81e52ca159b62b28958acd70a9c9ad5669a0ee4dfc373566797922f3c2818bd8ac8f1bacb2386e4a6731c7c99c92a4ac6b1d0cb228714ac6758ccb1a5665ac9a1c52b31c311175d59863478252acbf190c69c5545914e1992aa0d5452a815976142824aacb7143461355d99942) (q (ReplayFast.packedGroup 6 0x31cc8b38c26a00f2edc37186eb06b613ac26c86a90d2209fc2b89791200e169428d91a32ff65fc43b788f329b2226c67995c90b7e071463957fbaf1e5fc66938cff1a3653cc9f3886d112e16fcbecc1c519095e3e3938cf71a2a4f9c43a8c7d2fe230c2a6cc8f3113623b443693e71a2257242df81c518ed468e5228a3b149a28fc393917f8ede22be45793e6a00f1b8c35691730dd65e448d197fb0f1640ba802c3810e6e1784bc7874e976f1b8cbc897fd0a525fec29586ad22e6468c37549ef9a3e341c69c8cf70aca11a4a6c849089b31bac92a84d88fab0c445db4165819a1e943d087a70f921f543f8911b22fe059226cc6eb0dc61aa426c900513de542c1d783b3200d542e05e815900ad27be05e805300760ed41d783b3205513664f889ef09b21d32817c5250a3616b2813c2bd2531402e00a80212f6e5f641c350058dd6492492a900b02b24012805d50b204e0ee48175005a00a0ee480557fd8a56148c2d257f98dc61bac292858d213602dcbfc97fb87ae4da4bfb57f988160e044e59298afef4acc1c051a38f16468abc8c95b2f215fd61889782aa731a04a9c57e38bbe1ac439d97e30c4d5a36358968cafe711e4a8157f19066459abf7c2f325a95c8e150830f12b13f3e1158fceab9f159cae74eeb8eb24bda764c70f0e165c8a753c46909e2124a74dc22b13930a348fa497988d603ac249492b845601a4031806700ca01c47648e9b078a057c4bc49259d4e3baa490c9210ada15bc2b489c91dc62742490c9250ad615944908ee3125526be2b0855d135e3b8c4dc57ed86f25b32bebd7d712fd5fae28e80fd25b15fa6364877cab7b0f1434095bd0a815a369da90870dc9025e04d809700d20194b4650e98aca01a4031840b2d9a10ec1ad90e8afcf0054bf2c08f009d3bee121823f1df55f8e04d80210d6243bc1d054ad8e3252b29bec06900ce4df2bf0c70d0e22189aaa2d6af0456551440252ff8d124bfabefc22b23e95f7603883fcafb744f482157d98136025c32f85250a36169aa93c5c50dc54cc620d93309dcf15a43ae81c32a4d3a8e7518ee6a8a315a4a2857d784562532beac2f90ea95f4e73c85fb1d095f46047801500a55f3e17a9394af9b11e428c84e4af9705e40e457c98e6a443abe3c099012e0ca2bbbc73b0bce5ddabe2c099012e0cba9e3c379278e4b22a88c7590d0215bc42c4aaf8e765442554d7c5155e159455457c58ad215b462057c3804a121cbe0c5592e76154a55dcc970ad22aeabdfcaf90aca2c4abdec5690aca2bc2bddc3cf0b12154abdcc5670ade2ababdbc06700d247e2bdac5992301580618896012ce15ece2b48858a39b10cc8e657b18192067408657afa31618a2087c0c9021d5eb63d193d2af57064c77757a9908220dabd3c19b2d01433e2ec90ceaf4b07342c985ceaf474af487757a18b4248d2bccc4592f315e7e6d3944b1bf55e6e283979aaf3b3474a258cf4af3714346cb56dbadb61b8abccc1cf0ba95e5e3a182f0af2b1cac3ab831b12d55e4e2f38674af231aacbb5578f8c061814159804704021c541a7848900515dae371976b0dc95e36b93941f0dc95e2e2f397898d7619d2bc3c1b30b4d5e1618797838eba41babc0c4c721455dfe1ab854b07c95df623d84a52ef71564a008552aef31c5431882dba20e0b6abbbc6bb0c4d476600c91d885b709dc16d821494cb00f403f407384ee0b4c0394907920e578453286571481181e86d860729b55dd61bc84a2ad8f5b1c01456db88725b6abb9c73d0b461e02bb8c73b0d7618a2b78c20d2de15dbe23c976d8e8a0464272576ba9b6484c86d553b8192063ca9d483b86860f2441d836caed33d3428c9767808a128a866d3a308d24332bacc31b05420c1274fc4711d3d519e34a86649d3b179ca334e999d325d6474e40d981aa03642aa576588a6101ab1dc6a924bd3a660bf8e9c99a305fc0bb8e98983f1c2cb1d4bc199a2307c18d8bc0aec712d4a5e5761832202bc3db575f84ea08dabaec72f041a5baabadc429074d47d6821830f22a93e6e7cd822504423ec27cdcf9b04463e3279ed39726953bde2e680c30b9d3abe38d856d10b13a86750817d02ee3aba750cea102fe3cf2773cee71d0d3bce36591f50d993bc6838801b00a53bae7468eeb02f23bda772cee502f23bc2773cef302f23b9a74eceab02ee3a72bacc17d1e715d5ebab86430c9e19547065757aeae385c31f8e0eaeaf18e43258e1caeab194470b42d98436085c16c9106aea703340865751a63a08d2ba7c43126f55d3698e90c4ae9754242ac57498d121a145b057478e4a1c8c5e557458122027c22f574381be04a2893c427224d5d060388a0eae7f05b4b9bc0172e6d5cf61508306ae7706b40b657398362049ab9bc02507095cd688585d4ae673ee41648ffc8f5720fc3d55697817e015a8f2cadb159e15d4566501f815e47927c0cf81203d07ae0f582710429488e06d96969bef049c09280912445368e6fb8da30a06383aa2ac42f06a20ea29ccd45505224e62b98c34b2af51a9e21286a6ae5f012402582ceae5b0f5c2ac572b8b161552b94c0d302495c9e13c821aae4b06bc09354c58b1253142a9479b8f364ef2b91c6b10c4d111e2098446ae4315a4996527989ee49e2b8fd39729055c762ef95ab27695c6e2f4839d0c595ace17982a72d6659f2b8cc71f0eae) (ReplayFast.packedGroup 6 0x212c1cb57f98256013abf8c09d042a00640488052afb3024426c8e7f044a3a0473c803905e6013abeac4b12e0e160cbc7c891108d5dfe1a984a8a73b12e41cb52f1801639f41cc860d2649209e1638214875310dc1d446d984ae098473f8e91018a10b48c544d9817a1362352c2df0e2a0d3c06f904509151a8e0aa8056826348f41d140b18c1a02c474582711cfa017c1358e7f04f23a44024825526361eb444987eb02621b5c3524131814202743b5876d1d1e16b42d885c90b8a39dc74683350262072a058c2711cfa017c1358e7f04f23a4402482550142027405884190db21edc3d788270fae1a8c35286610ed61db47448e8f0b5e14e42a78e7525e20c040b440098336012416480070f6244fc3fa800d041d001e003800927395c4612a826b04da39ec74181e105925c1610787cb26ed5a0e063816cacaf0374b2b511d9d02447473c56759d3241dab31d125044239e2b1fc86710c61f24b4155d3817a028aae5c05f04be1ec2ae4c42d0ef617142d655af86a241c296dc34f25b5562e05883ab10ce1b7422355679d1a542c740556582924922aa6c3ab1d0a00ec1d88e8d23460152a6cd4d91cf153ce05e94d9844a39faa5dc09500a5468621091a11d1d074e0aa81d2a8b702ec02b81531d014f7633790c2a7b70b5c7405161a2c2014a9b5c4312efd4d0e08b82eaa51b0b4c740525b843e39e442491bd1d15468e0ac8e80a24f0ffc89351a1883610547448e8b00d25c12847c54f215d420e16383309dc33cfc73a484984b61b640588415009a0ecc11182251d0239ec73c908f223a39dc741819110924a3419f800b068a1edc84191851d12209c2dc83e724b63a3c32d957a9093089473c8e81211e39dc1118e7b223a3a0c0c880b104b610540268849108a224c3d8925b00be196c8618e7c9d33006c83c4c69828e3a02626c6170682108c1cc4c4382b2451a608c5670d1e4d425e0c0a3257a48d421586e896ab1d646264b49aa9a58fcab285130a1a294a59fce991dc12cf619a8f6c9657516c6644b2999320c446214a37978231a41878c108fab2f0418a87d4899b13342618714945b28b45958b3f06362d52516cb29167a0c3c5a44a1b93de28b451b49ef93de286a8bfd6332ce9443e08f874509c531363ad875d18993c1674c8f049e1f443c78783ef1d15443e1f883e91d11441620a85bb0762112a84fc01b0745402e064911e9947165491a444787d2111a623c56927b92fb635497109427003c1c94a11839a173a4f7ca11142516ae3939600812f16ac04b80a289b309ac14a42b1856213643a6874f124f0564b4b4877891e0eb451d44d985625e4426c88771183116402b487785625e4426c85c52fa91e2e18a96628d5b2fb4623830f1945166eb4f86af0dc9136639b870b0856427c2d695b1035a5cb2158d7910dd61b8c8b986ad05621d3439b9343261217543c585ac892b1d5c3ae8c388563136437186a90d2215c4275849524420ac49db85250a56166c3ab89ef0ede23b449395d10ae21dbc476875710ee291451d8a43142a1c6c23485d911820a8450f492799de34144938be716b5249e2b5855f19ba42f468048778ae21dbc476887719ee18e467a48778eae11a48ab810917a221dc5f38b2c90ef15ac2af8bc7217a2f322cdd79119fe343c52695d117b6249c56d42b1892a488427584d90dc61aa434885712f220ac42d290bd0b3614a4bc888771a4e29346768d310ace1a2c38c8c390eba5f64996487793de1dbc47688f3113621dc802d00519c215bc56750058ad2159c56349ef8e52562a43bc75710ee27bc521910515a127be3ab910e90ef338468e868b0e3221622cdc4eb2f22559c43b89ef0e4e1dbc476886d200a33cc681859b27454016393876f11da21b4802900aa21f1c645f38859205f1a2c5ab500b98ea31c463d94bb18e54016393876f11e6226c47696d7200927be67b89ef19ca0d9469450078e72574a802cad115962b24234886d09220d9456348779a7218e469842b189d613642b887370a46146c15886eb2f2221dc69394f3149a09fc5db8c8490ef1b8c354869110ee40145208d1f1a221c9c235855f0ede23b4436849301d62b3a802c6e30d521a44ae49005148a28fc393846b0ede23b4479886d110a226c24988b30b7e05dc5005005a00a1dbc393872b221e2f4a802c8f3113644142df81c5156d21de67b8cf314761c9c3b788f311364414564459babb63472158d7d109b2146c24a90bd0b361bac39b874f0996130429186e30d521ab413f91732f22028c16c887705612ede0e293db0b7d0ac639b82b126d6468243bd5670d2215c49fb965510ee2edc8028c8518e62d2c6388bbd18361c6c3479794a00b40146938cff16d633b461c8adb0e361a3c7735005aace1d5c9cd8bcf17922cb45e3871b2b5d2ede5268a2f2736285243bd5cb0e2a0ab4b2844958dc61ab48b986eb2f22402c24a81ad205e028c05b887727ee16b42d5840b200921de24a81ad20161b8c3569791276e5fe42d744958dc61bac805835b09d6136435486910ae25e445db9007276e1494bfc8495148a28ec5268a3d147e1cb48bf449589d65e4424a8cff1a3634e4687846b27ce1cb44358877097a0424ae88bda892b09fc27591a32f1e1dbc47688f510da20cc9f38d0118ee11a419e9157025a12528d1ccf719de1cb43b788f51066))))) (q (q (q (ReplayFast.packedGroup 6 0x12d446c83231d1e3a343f997d90fae3a2c9f1816880231f2c743808d1cf6185c0258e732cc600443c9822f0fbb0b241948e828f27012c739808d1cf60c8c1648e8300221f6a191c7cb1d0e108c0258e73032a022c02e80490f6a1e4c0468e7b0c2e31a2008c7cb1d0e108c0468e7b0c2e012c739819500ba012404580c7003a598c163822f0f6a1edc89f8793109612e492d820f1d1e39fc0089197072a0ecc745422f8f963a1c0258e73018e0074b3180a52fb2028c745842b084e3a3c46b8e88811b008c046822f30024fcc73f422f811a0c8c01187dd04e209dc1358e7d1d0639fc11782e48fbb02348c64585885617142d343238f963a1c00e96630822108c20a8e911d1609e418fc0bf01450236011808d04ee4a3410a42e58f963a1c0258e7300ba0654063808b227e12d474684b91d1e447c095804906020c7c8d28e76811b3a0c0ae87cb1d0e012c00e96630fba09e40468233882210542c2408d80961f2c0ae87dd04f2045430d860d1ce6065402e8e870092022c0638025002e007401196630f6a1edc04688251096429c11991d326ee3a3c256843901460b941d98395068a3a24191876b0b5e1224b1a821486470c8c9ee8e7c8fbb5b0cbf086270e1e03923edd66306511f2e36c804b004a005c51c805300aa02541d090ab090a468c27146d9802e46b22c0c04b1ce60074b319213018a3a0c8c582c91cf510de3e59370875309ac119c023104d08be163821881bb1f74412880103c20b2411782852381012e0258093002e5fc2025c01d00961b643538e7a81b719ac119404b812a012c74192251d0102162088023086e10e42198e871d1e3a2429f83450751012e36c8e7b0096036c73a805d0116031c0118197010a045406e87db0ffe104421b843908661edc7438e8f1d12215c29f9379068a0c042c083ca8fff1b6473d801d0d4f598c1119808846715541f240dd810a045406d8e75032e1b6473d804b00ba037c06e808b004a02341198e8f0d4e10542098e871d12136c30f94548d4f021406d8e75032e017404586d91cf6012c08a808d003a598c208858585ca028a119c4211d0e187c9bf4115803a598c05297d9014610b4745408581b639d40cb86d91cf6022c063801d0046598c7488115014a5f640518e8b085210ac2138e871d1e3a2430b876d0a7e08cc2588e8d010a22c442986a711be160632d82371cf90216bec8e8b08563a3c2138e890a7e02143ed889102ce16042d881c1285a39da119d3172f1e161208ace9101b639d40cb86d91cf6012c02e808b0466318c04687b1112221143ff84ad022a224c7438c4d21674e0c7424893895a036c73a8197004a136c2678e8f1d1a1db498990771d151ffe06d8e7500ba022c0cb86d91cf6012c63187b511261e4c01290b31d1e1ffc30b83a51d0d1ffe3b686d91cf6022c01196630d4e196c11b8e7d26e20b1c3ff50b398c600949178e871d0242cc0a39738a1671b6473d86170096036c73a805d0116065c3da8793058e31a69b8820f1cfa077492d8e79260a39fa631c0dd01b61094211841f1d1e3a1c74490b328a908ceb3182330e821d0c3ffcc69024d08ce74880db1cea065c18686d91cf6012c02e80df01ba022c0638025002e008c38a85e70bbe08dc73e81e106021ffc11782330cc23a2488e808d0fb605a410285391cf21fe40ff8e8f0f0a1db4631511d81ba036c01284250832108c7478e8b1d0e42cc83847ff80ba022c06387ff22621f6c3d781690846107c29c8e87215e3a2236cd3db223919b630e86250e290ea698883ca81170954011981101160852172c0bf1d15022e3368e9107523a1c17298110116031c00e9663058e0abca7f860d0c361aec35e96bd2ca6037c2448e730b5e3a3c8e988d70f9e3a24425866f273a39f41d986d91d1553fec088255231b008c10b466db0220954011821504ce53fc74143a9b0224634bfe82af05ca6044012826704be3a4473e86230cda594c1d454ffa51a60428c6d81104aa4476011821485cb604412a8023042a60441728e9104ce5ff2172d81104aa031c011911d085a10dc21c84331d163a1c7478e89231a0874163954d05ca39cc25c91d321525c0a172c023302209548c6821d01be0b941708e8329fe60328c6d11d0d8a18342198e8908723a3c21b8e873022095406380232cc608dc73e825f1d060ccc8c682c711ae39ca88ed81104aa00740119663014608dc73e825f1d0653cc88e5813842e5af630d96bcb02339ec1318e8304ba39f401190c48db31b6412e8e7a8eef1ddc3368714b01f1df43848672ae0b1d0c108862884cb099425c86172e09603612f8e7ca29f09bc8a7563fa4b639faa6cc9271d013a6674c8e7f017e3c3e89282251cf13a6621580bf2cc65f44670d18b300e39ea51cd4d906a20d247428e991d16102478783b91472468c74583b928b639dc74685bb0baa338274cce9929b310d4a2d8e772cee0e8425684c709b63a3473998071cf6188c74897d1301658fca6c8e8aac7f1064b1f580bacc6095412d9808a9b35f44b3180bf224a462ca6c563f831e0124bec85bb0daa0ef4b1f844ab013574c73f58078442088c73c90871cfd60163c99370afb302bcbff520d8756483228bc63b0a2d598ebec8e7b0122598ac01d3b91d11600605697ffa8b639dabfed28d1d055fc6634804eafb35f64bf857fb8f9e) (ReplayFast.packedGroup 6 0x20474388491cfe559c042805901023a1c1d986d52fb2108c02697d128b639dc882886710d221141ca8397068a12c425a8e891d1e39cc008843130161eda042c0811d0e1a44058862a8103020404a8429085e3a2c74480851cfe022c84392531d0a102498091f72fa60ee4671408b8102601c8198e7a810b020404a8f0e81035f4400380811cfe088c1128e7b1cf23a0401c81e300520d4c1aa82b30cda1c5410c874528390206be89663017a3382025c43304de574a008ce77032606347708e8e801717843044009818a453a003c7cb1d0e001c21084151d1e3a647454007affe00240408e91011a001c747800b0022012c739808b018e005c0c780dc8103001c7478009001600440258e730116031c00b801d2cc6020473f80851cee063cae980bd0862013c744812b00c24482042c009000e3a3c0408e7f003a4d3c98440818f963a1c042925b1cf5002600880851cf61f2c743804b1ce6022c04081151d22185c0048e8304da58fa040c0a10022021473d80071d1e1f2c743804b1ce6031c04097d930023a2c73f858104de09a40888e911cfa1f3430b9804822b00440428e7b009639cc04580c704f609d47418e7d03360b248c94011810a39ec0038e8f0f963a1c0258e732cc612b425a8e8d00225f64c00800b1d1639fc05085c50b0209bc13485a71d2239f430b93710c5e0452008c04b1ce600440c797fe8023021473d87cb1d0e05a4741801104da09ec73f925b1d21004600882c702d21f6c7414011809639cc256808b018e00420b4c04b1ce612b40428e7b0116031c164801182d20044748808d0db2447a008c169010a39ec3e58e87009639cc024808b018e185c00887b1223e1fd4095925b041e39fc0ee90b11cf100463e58e87010a39ec30b8691000e3a3c0088e75004a0074b31805f00c2016473e8e890862153c1f280a32bfe19c4a3f4169810a39ec0038e8f002239d43e58e87004a598c050816900be018473e8e8904ea153c1f28e910b5e19c430b947f00b105a6049804b1ce6022c06380172ff2447a042d7ff010a001c74782711cfa09e4748805f011609ac73f9801009639cc02482771d06066c3db8857022a1eb43f587b5104a028406380172cc60cd406e819b095a169c2d785b10ed6072c0848320822b004473a87cb1d0e14e42a788df1d1102160428169022a3a420b4c0111cea038c0708023302504563e58e87016313644248e7e810b001c747801d2cc63a2c215831e80170074b3180a52fb2028c2158e8a800f008c0038e7b010a09dc41380071cf6021413b804b1ce606743e58e870972004473a80e301c2022c063802323a61f3c42580b1227e017c030800b1cfa3a241cc860d2186087433882e30e2902c60118114810b001c73d80231d06021405898011cfe09ac08ac22f0c1a085a058ce8301621f2c74380c7009639cc04291d30f9e212c3e480071cf6067425c80111cea0384024808b004644fcae5800b1cfa0e64138860d011a087474882eb25ca1cfc3b689da81631f2c74380c7009639cc04291d30f9e212c3e480071cf6067425c8049011602c489f95cb25e102c60088e7501c6600473f826b05b218341174085800e39ec1d48e7f30020b1c0258e73033a1f2c2b880111cea038c0118219042a4f040584007809639cc00382c904663a0a003c0851cfe1f2c74381151d22185c0b4804b1ce6067425c808b018e08bc003913e8467021473f87cb1d0e0454748861702d215c40088e75009639cc04580c7002e598c1638e81053a0cc473e94db00be08cc05280528467067425c95e7224105a63e58e87009639cc063826904da39f474182c9086e474a08ac0851cfe012c739819d0f963a1c25c808b018e598c1378115011a44fc16387dc811b008c02f8061300639f2042c04b1ce606743e58e870972022c063801730020234748808501bb46b4890408580460212046c7cb24b63a1a042c05f00c239f47448275277100463e58e87009639cc024808b00ba06541198e7f02d2600430680111d1e12e421093150f6e04ac4258399068242ca008c0851d0608cc73f80dd0f963a1c8d080111d220214741877b046639fc06e9663210601740468e7b009639cc0ca82331cfe600410f8e790f963a1c04580c7227e3a0425a8c431d1902161198e7f011a39ec0258e7305920212119c0111d220074b31826f022a574c0088e91009639cc0ca805d0f963a1c024808b082210cc21c842d0f6e3a247478e8b10960d1425c954d072505a673f804b1ce6023473d816905923a0c16380dd0fb505a673f80dd0f963a1c0428e83234239fc0428e8330020044748804b1ce6065402e87cb1d0e022c0639663227e12b425c84b51d1e3a348f895c90dd5021606e980100223a440468e7b009639cc0ca805d0f963a1c024808b003a008cb3181690f5e1ed446d82e5109e209425684b9096a39f47478e8d010a08dc051865b0cde3a241a283cb0a7257fc2d3876b0b8e0c8419a8e7682d31f2c743801d2cc608ca06ed80100223a440468e7b00960574b618e73032a1f2c74380c7004a598c050827b04ea3a0c73e82c90602037417281690842106c20a85391d1e3a2474583e50d8616bc8a68485228900460468e7b0f963a1cb1f801101421f2c743808d1cf6185c0258e73032a031cb31826904da39f474181e12e220c041648265095a)) (q (ReplayFast.packedGroup 6 0x10e45da529b8e2e4a6a985c5692a451e260248788a613121cabb4d618e8a3582285c50b2c214a162b39284a1db157c87642ad855a544a980c3492efd4bee6808d1b0aee3442933c0b524cd215642a93cd279d160e2a78582a1e3010c87852f9814e5f2a3dac1952ea5066e024819b0f694bc62a787f8a5d71c2ca0c529d84ee086a948d3611d02205a1f6c7170a060fb2946c6351a6536963278da487db11ac46e94f711160fb42a05163ace2458c7ca527d8e0a0c1a92dc7fb0615311e0e18c4697bf15dc5ef52458e6e146c3a6523d861e46ca91ac57723c5242e48596d6a45f1cbcb78522b8aee0c6c472446588ca4ef2912c59d2469482e39a8cd3271e4ed413c9110a3ef202c12944d9834e13628f8c56528d1478e0e18f3ca3a7071428293a4a38308440fa51b3854226b28d6c71b1e194696394831122ce4e5c87251a38ac6057cacb46a78e361a9a8d0c42d01b941fe83f84a2a33b4db4b3851938ada03aca138ea6a31b458cb384f3d9e7a50d28c5c47b2a02475a8a7c58b29b53fb677b845f0b993f7e31f8ad29daf0e041c38041081508fe7ef8ed7047e3fb28a2d1451c3a1a8471051458d2a1a6470d51319c3e38943498e22a23b10b48d951158e821392882c0a30b3a44069258556a0bb01c42b7905d04a543f635d925ea1971c6438d8cf4846f179c2f582369aff1a3cbd94a518cf219cc13a86cc8a17142c27d8a508a1735fc27f850b19dd35fe51d84f114793076b6d86ea94a73074aca8cf314a613f46bf47fb80be1fea270d25d09c141fe2e6907f0b9d42f62ef950281a71394069922aa1670bac1768277002142c67d783011f6942960af81bb061e43fc94e973c90c30424792449d8e161274430509f82be5cf2842c2a72b55420e2b2871b0eba45ecac8932ca0b343ac16550338ad22a0280fc59929c93f4e2cc8fa189024aaa7cfc4ed28b11eae016836b0f5601d237bc5d70dee432c33a4f9784ca1c3cb964f958a224a92787c2f726513b866b586e29d3f13dc9de4e9989da0b62748c3110ee53a3e6a28d2709ee343a746c4cb24453a2e0c781c89d1304cc8e54e8789965ce2119c5e104ca002c9aa81e5007e08ca362c73b0b2a1b143be441fa1fa23b440d88852bd60c1a058c41f01613a16035823f1f213a0e91e83a08203006401181009d0309dc90a4e7f8126491273ec023004e55ac96583869cf702d403e4e79808247fa73bc75d10b139d6b1e90e09ce71cec3c04e29a33a1e0270acc2d038a306a6ecc30f063632126e9c42707b90fb61f483ed20b136d6099901f222a472a670c061266131a63029756903f163c2e9842909cd1996332881f0609318e1538c4da58257ca621c68b0d02385252cd27d21fd28e601e807a943b193c6984a1ba3c61d3a4f7c489090e41b24edc6ab0e7a1dfa470cd5f0d1e2e4219dc30f20861e7c19d48dfaabe382a46dc567087a4bacad948d9804e08d411d827527e9235e1eb921e916300b4053817925f2059a449c023002e0812448c75d2a8d214e355877e909358ec74e908127191abe357920a904f1c3c101837f0c1120961bd84a88fff0a9c17980f905891fd615382f312ed1fce37c86f50ada3c323eec7cd04260a9c17989770a425e9419747db8bd20e7431347cd854e0bcc88042d185a20844b2992da8f970a9cb8e4793881e102c1a583e48d4f15b435346d98ada2b32353c0eb1e1919c65d58b9b08822dda317d3ef0c5e142c2888d7e8cdf19bc11f82431f3e0fc47d0466f8cde09247e983f11fa919be7ca83f11f2d18be9f78dc127de14146c446218ae6374a30bcdb50aee376230acddb1b6e37ca2c0c58114ce295c2768a5a8b0706b4ae145818b02296452945818a0650fa26cd0a50b5910de385871305d51046b20867487f7389c71494728753158434083c525223a7a1cccca32f32028a1cbc4792ee90cfe28e92d8866b1a3c1fd43318d225bfa191c2cd096622da190c31b0542042427f9338863f08acbac42ef862a555a172c4f105b10b8e18695b485b311a41b2856b092109c60d985ac84cb0f5c33c423380f2024c05c90bd046d08bebdf856d0ad2367a107d55b2ab2367a0eec40705de10320e5c75b02d31c6cb0b41158e221c2417441118d121a4c2ee954481bb09ec9854085815a0212063c9ef14360c5418d8a1c81630d0c97d408d87a2497a045c093042902060f192da809709a414a4011a20e085a003d6632fa20044748804b000e020473f826f011a1acc05140819e1e001e025860d01023a1c0088e912fa2001c04980bd017e39fc74584150766022c73d8621044a39e474080392222078c16880292d7a4b6c19f83571d0a0e5474488452b15022e04a80932fa21a9a025d7d1011639ec0258093012a1a9a025c0811d0e022c73d861500223a44be8945b1cee598c05880c71cfe0024137804b1d16028c7448415076610e41a28e8f072a421447040c7844639ea058c08b1cf61b4404682231cfd023600896131d21022e0088e9104f2590445d80191cf253cc02940118022183430986111cf63a1c0468e791176024c045408da9e6004430686111d0e184c73d808b80a640cc84f408584b61ec2008c0111d160204743910b1d0a0ebca6c8e8d08460d041ca8847112202fca2d8e77224a5f4c74c8e8f032612c42db85830eda3a0c740922509ce341c8fb8d048023) (q (ReplayFast.packedGroup 6 0x441cbe88028b0034b64a98d3b5070d409601d8053069200ec04780952c8a0e8c1d082110c3a18ba045c03903c6014c045808f0126025445d90250c3a60041a496450c5e0e82812c1e30072022c02980931176409430d95310072014c04782a70e865f2c8a397d30e2a411405f809522965954bbb98010f2648eac00c03920595ffe55b815f18ed54c601c81e300a64094047808b012622ec30d82a70c5e1d0cbe586a5205b180c102502583c600e40458053012654c445d4ed99db240b41f790249bd701746f557fd8a9610c4b3357fbaff604328adc15f22b55fe63e3883906d95fc6142829117555f6638c871b1b4d2fd63918bf4ab3741142545023868244aa317d59b2d8d16063178580a03b407425c84b32035407680e84b5204544ae026842322555f4e3a1917d854e45f264ac47119290dbe247803106dd5f2e38a97c38912121c01457bf982e335c1878c6c86af0d5c96057b98efe16baa98d40f20e950a617c908ca5871a1c22086df0d224e7ca6d84eb0ae250a2069d2c30e6e46fca9892d908f25fac17a85a901a55ed62ea81a70b991afe2f086bf14a156f62b085dd0d2656f2061c7810b9e030c2e657a585ee1ce42948750af43027c1ee579988b21ba2bc7c0910126162c9218782aeff1d5c3ae8c6eaa0341247038dd109da36c2a15cc8115ae070c6915263a0c242841744d65aa022b9c2b48d64a12b12240724077a41a498c03b4d69a12a58526a6c0672855275e04980a113ad2ad66728d4d06c235a2547c091013e118a546ca8d151e2ad282bd04720ae520a7d3cfa704423edaab3d56721295dc6283850316bd022e0458052aedf15bc2b58ac8aed3338c2b78ad096f313ec2838b78871300ec1c454cb8902138a81ad4cb0ada15ac5744efb9df6001a7fbd0350dae3fdabafc05f04ae1ec28a2c4ad2a82349427c8a4aa2634514898575388a61bac20580b727e15cdeaa08a5b1a1a143c6e0540182de5004252571d896212cc794571b8e1a1c4431453f188164fc42035711ae2235bc3478b9eae231a343458b76abc7578c5cf86831c255c2634388c6ae0f1cfc2c58780ade315c483556db87ae497a8a1c4f508e215cc8a15059a0b20ce2b61c8152eb959660de9658ad5f070cb31c15f1031596628296dcaca7057ca795229861e48a4bae563f861e58f69c5975cac6353ccb0bc9332eb9584e0a181d49167146c1cb4307903622141838705116529660d68170839711ac0af875d03963c342db8a5890330c3c40c94f2826f143c09b45a18e7a0d242d083a2ac232b3c2b18d10aae30d2425150ff8f1630e2879d0f321fd517eab8945f2dad57ce05d9124a7c705cc071802527c557ae3d496412add4f8e3a293e302e205d404f81ad2c6206aca3983a2ab97190c5694a6b80d64a02534ca6b14d2110ca2855c9836a44a299ac73d0b221e045dc9334a42f2234445882311e6485aae1c30f21ad443e2c9910eab67039c7a654af865e09b4a5755ab85222c92acac7110e1e0474072558b844e3a72abbc64f0cb231eaab3d6772765556e2e781430346556235fc6bf24bd435e2b6815f08d6435cb9e441f82be158c20f52cda102599c2724ac5886e09dc9754a8d951e2a32550d2cd23852a3e5508ac506362a3aaaccef703a2173a58dcadb0c9a2c6aaa6c1b52d75504e28c94131e9953262b494c8aa8b144499655238df65aaaa89c311242f485cb554c3b95525ee44128c3b0ad22a9aa81cc5b0ad22acaa80c5670ade2c42a7fc1c3269553ce187973c95f72bec2b48da095430c441878aa0a6a31664999873d0f0245aca2a53218e6e1204b2385870a3e4c82597ceaf112e1c6c1ae843d0a022cbc2e1817f26a153be0e19670a4af2aec1888aa8a193495c864816c89c312042704abf83865c8255dcabb0ada159455f54e58cba08c2a6cc03527065a5c20754c783865802a5ac60900165c5aa39c66d05e1506622986eaa2d712042cc97b5266650645398553086649748b592e6a31b4634952490b921650d2270c4e10aa551a62c394de94e712042cc93330e7a4c82534ca6914d619fc539546798fe1e2c69f545b8b324ccc39e94598f0251560d58e289e4b3c2c7ba812d1e4929a6342867d14d1098eb9b97c084bf098c12f8faea88b381ca228b24a87f2adc0e28ace89c312042708548a85b4da42a95427862223a2a0cc4810b324ccc39e8781295606ac92b5359a8324d62a0ec5e10c0a4acc4e55419899649742a45413ac8e161ca4853f389021664bda93330e7a3a4c92e84e926b21aeca5a52fd8d565ed22d0c5a125f94fbe388870d0e264c74861975f0c51174ea00924d0ba54f8e0708172a7bb11c42be84baa7b70c6c45b4bf58e4a1c7c5fa53c1ac061cc460c53bd887a0f145ba53b98ae610f41d453a9aabe37d297cc0f501f600a28d0c18d25f1030e06191a092f3157c4bc51f189de47c28b1c1c522c54e9639494ee87a70f4cbe1539d8cfa519a9cbc6832d5d4c263879308a50315a49404001832e00029bcc41b27514476062911ca41b105490647db8e821f6a8b0c0bd22c10a6e062829aa6ef179cbb853718a3a5dba9b6c7412e3504be0979708a6ab12c4b83423982ee08e2998c76b28254c5e39e97a0a62b11e4bb4453d8eba14f2989c757298d4abe38d92ae8f731c6c3dc47018ac21c02988c2af2cb123c633f88f0976b) (ReplayFast.packedGroup 6 0x30c45d7873b0bce58ec153867b0e2905860b08ce30c9633a20b1d1a3158d058691381610c96345a0b0d22705b635b41fa885d21964ad4a548cfb18e652a44d889b3078a158424a9709118a2374a56943b21a6229c3cc889b0d221a5c116870129b605840b185710a82546c23b8cef21de33cc45a92c306d20a4c3c6975ea9530f142b0836508d64e7c27593e710e221ac45690d30cc656b42a052b58ac2489c16d8d6d07ea21748658cf91a7653ec2358c7f092a260c275908d052241bc17a830f17a9489e16d885d2196489c67a485d985e1d263258c3487eb58341fa8cfb19ea191c67e43f585b635b486584950c66489c1fa8d171a76350436ac5db078a11ac1b2856b130654e4a1d874923910fd686582db0c66489c1fa86471a310fd686582db0c66489c6b683650ad6432c24a9709118a229c42e84dd078a198c36a83f4a44f34ac689846b294654e2319cc2f186a191c61b43598d2225da16dc2db0cf643f4b7c8633244e432c1ac94a9256a56e2a54c359244e432c95a8d1686b3489cb2b90cb18f615ac1ac52278eee5d5a4bbcc272cb613c48778c288eef5ddc84090fc8cf71c2cb3397fd244d0d666948d2d092a5c2440893952eba0bd45e842db8cf642043bb954907ba0d644bb87330e2a1aeca5482db21b518ce67d8cf50c6633da4bbd68912ee18e469a5657985e30d43198c30ac1b33ac674864719c51dde33d90812eee5d5a33dc7770cf6595cb0696f999ca18e4671560d8cf6583433d90cb2df24ad4b99c63919ed4ad62b0959706ca4ad2a98d53129ed4ad624a939f09d64ad49f356f98cf65a264bb8d2cacaf1ddcbab867b8bce1aec33d40c3818643ba3bbc7772cae1ccc86d931d2cd31b0c11a5657a1fa5d5ab06cd131a2e56e63198d148eef09cc11a81f303e21ddaacbc6870d1634b201ec07f268e00f4254558180fe4d1c01f800aaa6313ac9cf52a987ae4aa42ab53f399fa57f4697529b8b161c3c38485530cd639428a2c1c3148144162c58ead018639427c8c51d1d513a7e2758ea92c353a1e0e796d89ca3162c3be4e3787b64412719c5ed2e2527d68a2973692ef18fc3258d28892b1d7424a8c1a8ec31aec9af46ffa6c230c237ac58b0b9d12563ae86ff186e1d64619875b185612543b086fd0dea1d7c5528977185a162c71990e1119a213443689f5036a06ecb6c85cf143e10ec2938c27092605fc32a8c3529c21aac6129581301d27d63b0875d0dfe30dc3af84950eb630ac4bb8c2d1c664a6c419858b0eb230cc37a917106720c348cf89f49c67162c27585cf0b9a29cc9ab8c2909e2309a4bbc75d154a070c2d886ff186e1d6c6158e3312ee2ebc71b84eb2cb6391e07e8ea89c6f1d7437f8c370eb230cc24a87610dea43848b892b911a60a44186889b186a5be48cf49779c660bcc4bb4e338eba2a940e185b10dfe30dc3ac8c330eb630ac24a8a1f03aa144472885370a6a3f4c9f949778eba0a9c24a873f154a070c2d886ff186e1d8472381d51c660ce4186878112ee15c47c88c289c671d7437f8c370eb630ac24a87610ebe20b441988cf25363a7c275901f18511bfe24a873327221bfa4fac29118691bfe24a875d0eb630ac50f86ff185a38547198c2703aa391c17a8baf28b630a427c81091ca238dc74389f5280538ce3ae8a1f0dfe385455281d501d647b471946ff8eba2d043ae875b185612542c5873312e2453c061851f18521d6461986ab186a511c18686ff051a0cdc4168815135a5f3c5d754bb90ae0f2aa49c59909c551be87a85c2a8cf158cacb545398f2162c64250698eb641a2a04c37309454f26b2b8122a2c30d041b5513188d246b218cc68b142d067e2b991a2820f041c0cf895684170a8410583190595410623487b8a04b42fc29293c8a03b4b749734ff98e2612a27f3c1bb25713e7e18796892085285e3ad8a169e5f40747974f9189ee119277ac3151f3d1e6e278879b0ada3bd22fbc5f713053ca6b998f289f03158c73b4f2da75a1c3c9554ef589e24e8a75bd01d1e593ace07e93489d0b3a1470786511a6d3a1632286391a5d18b6388870d0e2618b4adc97e09c2319cc33c82752ea130f6612864d1879025e2278457012d37f685192ce9bef02ec0aa925309552e5e3fb8218903f1b8c372881f1ad5035e06b849f21e1207e04980a108ba45ca3fbc5e503c61812320c3272ee518ee31d817d02f23bd231dc00702ee3aca312c6d50dba3fe226ece111c26524c710433380ca514a000c179000108fe11f864f28121964696423f847a5d546a0423d8c96502210ed7712c9507b66f285751bf5053670394751b3903d6045803b069203d40298055012a053c0ac83a330020e8207ac349007605340f680f50422014c02a808f022600a207ac08b00760d240a681ed2a6203d46fb83a10276052404f9743094903d60a681ed069200ec045839f099e03d4c00804f01221fda0f6c03b069258341d184dd09ae028404a804f0232441c10e414d80760d24045902522c24e0c31290412c1a59dc1d1907710b6471cb34809b0142027c10e81ed03de39f433d84790a3a52ac27183330e6e0cfc0a6881f047a0de4bab423da80e08f411f8b97173618ec5cc423fad2a08fca3791311bfa1904a33423d9f023f9c5168e851f2208f475b4625a70600ec04594bb01eb0d24a988625074211e428e980101ea)))) (q (q (ReplayFast.packedGroup 6 0x49f4a334169892a4cb42b881638c6a4d8467b41618f3201cc865822d02c22c0c0b49555043a1b64346816329ea34620b1d4430e7a125423582db15b2468c2b8877d0d56058a16dc46b28861cf424a850305b62b3c35585d682d32c0c865849502d2344c68c8c7716ba3444566868d0386183c9964169a1961254235899502d2320c5a58ab70d1a353c8d1416982d21a344bb8a7d16be1aac0af945f0ae215cc3be873d16b5265624a8c7b16c23474568815f28be15c42b993611a0a34a439e877d0d221aac4ca8d2a8db3512c68e460f8ae218d49b08d1482c7510c98b873d169213ac235849505b62b640af9467118e058c2b8913d0d6253cc9e88bd885b7510c98b8b4909d611ac24a850328ee2b3c2ed88bf23460b6c2b8954f26c24f420b4c46b092a05a46418ad91a4a057ca2894f7118e1da421d835b21a61fa42a3860f250105a624a86d9156e057c0b48d4f8ae229ae9b0863518f91b66235849529ee23741ad889b0c6a1b6421d8a6b234651442b893611a3d29ae5678ad31a9e16f236cc4950ed21fa441988c721a61b640af91a30a8e15c41df9361081229ac68f46d995a61ac487d881682c308b43cc80732196058223bd3f11c6601e20b0c6ff1dc605844bb80b509d61b6468c863508ed02d622994df0baa0f3405a91a927e238ce00d87f892ef1a3433f8b648db312544bb815f0db11bfe22986fe9adb179cb6749778abe11ac24a8ad913060d6c31a976515a60efc9b0857120d105862298d131a5e2d84568815f12ee13ac278816092ef114c24a86d90d0634ac37fc6ab0dc51b662af846b118e260c869835b0a8e0efcbb243578abe1b62116c799219630bc61b8c1b16821a34116965b185a2a940e186fe845b30bc0398799168230ac2af846b08a608b41ab84eb09e2490461443579856157c24a868d08d6457c4c18635175e0d6c618840726c20d5c3fc422d985e1a34615879900e6432c24a86ab12ee08b48af8bae8dff1254b9085710c6a1bfa4bcc15f12f233be969973c9867089c33a49b38ae62f2a3ccc799114b33ec3258cf48f3308fc865885d272a125417a82f90f32345c6968c8116ce2f5c524855f0d1a5c8c31c959f1a7634d469190fd2eee4edc85147998c9612546898c7b16c22f442af830f25fd1dde15084950bb608ac4cc830b0d22207487788a50e6231d2380c30f29911b561878c0a8d2f31ec5688d1d02be596452182f9211a13ac291945f0ae63412307c06b077e10222ebc77d0ae2468a1f6c6850d1a2d9a1b4cbd70c8e2f6214fcc810c8e320a116d3f50e7e3e743d4877d064a0c9c2b895f720d20efc76b840682c712543be857123462b620b0d2411a0901ce0b18161219601cc66f8c2519b6338c235855f045a339c33f83692ba230943998bc7053e33948df86b125225c6c3158435098e3a0a1b4c67f0bb6157c24a94db0d2225bc1158b56853f0a8499f422d8e661aac42994db02070fb413981f30cf65d32039c1630e660584865822d19e233d42b0868b020633e41b4846708e233bc14f8cf7237e1ac49b08817098e4e54039862a853f309c639836908e233bc1e2868b0ac212542eb8f0f14760a7c2c88cf3038a23144639471225222b486983010e01175e6138c73092a2f24b6188be86d35bc41e28561053f1a5ca6d4103984e33c439986ab07ea214ca6d81b307da089c139932506521aaca6d85710e66214c1868369053e1bec87b82f509d60bb408184cb19de54740af8ac886d3125498f422d82c60584865822d06d226dc31c8477abc234521b4c3650d1654c2116cd1308d608b49b083f50ae241ac695422d9a2611ac2b58d29045a34ac2ee83692de2536a1b4c3c50d0212549b2422d9a5230bc63d8d130e661aac42994db061a06cc2b883ed044e4c9411682730df61cb419483051a0a208478790ef1136290c8e98d1c845b1aaca6d85710e66214c0d9830d185e11ac24a822d08ee0da418285d7104219cc44595e888ef15c414f90f705ea13ac176810309963414a51951c87db487c71996fa845b0c34617849517a20ca4150827306d2175cb7d416382c2432c1168cdb19be11ac6718c25092a0fb49b0857107ea339c33f816287eb205c358873b0bce0fd4b1d43ed99d6338c31a8ce485275bf414986e286d3229491b881d077e0c14113921e85b70a8439288a4845b05848658495045a344c6788d192bf61a2c2b588bf119e21bc1728d010c6a3454b038d110a0639d2116c22d02c2432c2b082db0d160da41f68cf9078a176c96f822b16b10fb6865847706ca1a2c24a83ed0daa271caf043eda6c215c42b084951a7a0fb4a7b8d212c0e361223bd0cb08d6125423b8d3d1a6e176c1e2868b0ac24b7ca5695390606183c83246978d2252b223bc68b092a1b54946436985b61a2c2b0822d02c2432c24a836919fa1da4411863519ee4d84b1d88171d3a15c41df830d044e41a4382830487eb420433d977886d30b6c1b281610d561a2c2b090cb092a1b8c21d8359077e40ea1acc6ab0dc65bf44ad980f0ce6484c384885285b7158411681612196125467a8d2f08d60b6c6958681078a54e4835857126c234a439085dd239251c216dcd2f0c861ddc69442938e7e1ea4909877c845b05846178c371856309c1b2856b0d1608b461983c529ee0d64a56422d9856309c355897727ce21cc4698635208e) (q (ReplayFast.packedGroup 6 0x3a4a4d9cd2d18f62f4474d8b6093071a1461a8d411cea2f5a46bcd1f09ee341a452d3c905e121c668e8d0524fe344a2ebd7212b225322232c0b700f90d9631a95e115a5030e39985910a3e030a140c1bb067906162b9846482d31a2c3428ce882c7162c955407382d231cc5648cf502c6061403990cb092a0d9467c8d6d0cfe0a04679436598e62b243998495051621744298cf319b60c344524169830a01cc43a81690bae061403981630e66489446b8d6d13720d941e983a1136621c44c149b38d62205c4ca862b05a64e52438c977136613b431c8ad303862ee45b1436580e606140b1816911ae35b45e689b910e20d944c1c6391a0d21c68df86b126c2205c297859f2baa0ca4948809304da18ac8ef86e686cb21c42768469092a260c1b28639156926e64dc95e11c6f18e468f4d6d8e6648942c58ead0f024d8468489711a2b114ca70930d0dd534260d5816d091243224b8c58b2e56587c2ab48d7830a5e440b148a58d1653220b4c18500e6229463d80730bae058c0b48d1d15a2070c27688d71a562d843418bb891af432c039818502c605a468e84ed18f62b440e184950db221742b88ce32e421a3c5b0416995a215b463d87330b164c8488287811a0a13ac295830d08d2290c0dd936e82c725c467a8073030a058c42e8cf90cfe2b2467e90cb18e6235c6798569038634540b4497180e6061443a8073030a058c42e88d7179a175c8658495288625c43278c831a1a349469e8ad908d219fca28898308760d6c20383bf287608ac5b4497180e606140b188d728862f3486584951a5e31ec68e8ad11a0a464c2348a4310ba2d84695868328a2260c786915f08760d6c0738bd1081e1bac89997ee91af162c756845326c2537ca7086630a66073c0e692bd0dc5217635583d711ae4eb40f9870905b309cc4294163830a175c03990cb05b233d466d868b19fa12546398ac92ede058c67981c302d21c044b841638b16058a2fbc73f22090b96851863085b306142eb807321960b642fb8d0905ca16649b0864f1d090b96438885d092a216444b88bf10de510c6b686351fda4d842b882e5205e0d9480f95da85cb0b946384d09a19601cc2eb818505b217dc42e895b25fa510c71b8d08a05f125445f898310de1be4aa38d6c9a134bf435584951d32342445f4e378142025404f8e369d331a348174d0990de34246b6cceb1a1a3a646924d0990de233c82386351a121cfc2918d6d1fdb339468f8e991a0d34265e38bcf1d322f2a36cc6ab233e1df438587090e7e155414e96fa8bef21746978ce30db217dc452cd0510eb16649b086628bef1c8c5b0868f11210b6642e81850bae01cc865858b05164d843318b6f05b217da438c68b0cfe339a331c73d26b229ca16cc58b26c20a2c75682d90e7e489472891050f021ae429983270146116474345f796de162c24a97691a5634a45b085dd045625bc96f8691077e0c2695f8e5085b30b6424a88bf118e21bc89e830918e2320c172c2e518e90c26184822b20862f645e382e517950c266738d3d05ca342216ccb690c6a2d8a145c6ab0b16394494d919f0e161cfcb7d829d2e550a062b481c32b1d061645282d907ce08fc2eb90cb092a06145e68663137e26f46968c811a4650ac56b8b670d1a5ecc2fb88c70ed220ac846913d0fd213ac97b9083265a0a2c1408571082e511c8c2830d0332537418446638cc6192c63d46638c9606142eb90cb1a3a2b44ba48b61051a3b9a2fbc68d0bee0be452445f78aca1254acf418585b208fc03987330b16453c88286910a3e14ac2fb8fed190229246858ad70ada06ec075896710e221d445687e9030a05742ab83bf07ae198c69d503b87ae155a7f6c23f00e6192c2fb45f9845619922fbc733220a14ac28f84eb092a34b46828a432e9217da16cc23f0bae01cc86585f91fda33ec67495970ad60b646408d23092a50acac742d999d21ccc2c589b50f0213ac28f852b061a342c52482d910d620448d997cf17ad407eb6b8ac69fdb192c2fcc23f00e6432c67a8c7b092a338c2b595971a5a216445c88970bf2347414892c29f3b071452145f999c6565c24a89b509d6147c2958d05148617de23486a715a117d63918469054217dc2fa85f90f7139d6640830f28564ae268ac4eb14e6510a5e6c5650ada2b3a4dac58b220a3fb438594c492e313aca218b49203e553a42ec56d0ad62b1a2ebc5d710b91e6624a8be71681148e1538e8280e71e640398cf5136a5784b9941618bb225c2039c07302c21e6486585d72ba2148a5dcc2852105148e4ca852318ee2b346888d15179a070cb1f4697841a4162291c6970a4626ce31c8c7c8a47148c3074995abc25f1c40b460f9a3e2f4cb578ad28a4711ac24a85d90c1e057c4b88bcf2cb2285417c908d09d6148c4d9945e92e30a8439791cf29e5183e24a8a9105421cbc89c975c8baf25c42eb8c2e80e7183c03981610f323b8caf090cb132a2ee431c8d14977357442358ee32bc22ee42b88e7518fa2ef48678ab69ceb18e45e995c315a52ee6399944717725382719c15f2c6126566898c7b15a234a40af963117a243dc82784eb2bba290a307c0730f3230bc77185d7abc218e461842dbad4a1b92116c5dd237105863cc90cb092a05846788c2719ea33f45ac868d1592087431a8cf6843b158c463913d02be4d8440b8571061a) (ReplayFast.packedGroup 6 0x260a444ce290d56214c194809304da590c374460f824e306c6168baf1682287c61481ff050a07140848f13231e3c6a069c07302c224cc45581691332034c44489b70c1e31da069c16102d201cc98b851b01a526de4cc89af0e32222431989b7147b25dc71b8ee7050a3c322ebc1c30bad26de39986ab10a6453ca6d49af8a5250a24ccc719092a306c6168b4118561a34142855d20de0c3431c8817186124ce0b080730e6642fa455c16902c231ec6178b611156245eae88bd091570a14187833723ea20b4113822b102a34acbae8e9d1a512286049845c8bf30c3c2fc4889a6c2453c40b48838b3e511c438c1ab2805183e31c860e8c672adc3198a908c1f183c63e47f5845622aa37fc15f08e2222210ec3c508e2057ca43854682c3058410e8d2f0dfe1dde3468b688dff2da456c8719186e34942b48e771056320c0c2c1c322d1058610e807305ba34340c28a4b0a4e33e468c8471186e05a456c815f1a5e03f42558b6902c20d6c0ff8d3d016a22846754365886a3a0a19fc59714210a7e142905c843b0d9463d821d0d1a2d2a10ec073053e08741b28c790ad2125419f97eb279631d21b2c64f067e0a7c10e8b61185e34740b4807306ca1a3c3418ce31a562174bf58d1302be21c21b2c5690e2e12549e594c91a0a0c3418787f517a10cfe14f821d02d206145178a43148228243468717092a532431a830d102e291214fcad100e6061410e8a0102d224cc14f89af06c90a7e03980fd092a2b3c9e5833f15950876327816900e6266414f80fd26921c5c24a8c2f136e344c10e83f58c8634a214fc18500e60b7451e8723148644e45048a1f02d20a7c2b186ff147e291c2c58cf91d2608ac275928a853f0b7451e8723143e1c5c24a889109d618d467c8a45043a28fa0c2ca7d053e06146928569190634bc38c849516d21a34acf418594fa04ac14f81d500e606142b4856318f234440dd935113ea14d49d38f78830b1c5c53e829f02d212543bb8185169631e434681bd0a22353c99641858376220c1fa818512ee217474c48838e7a220c8af897691071c5c24a9129061a18d440b87811a3e15c4aa24185837604ac4fa83f50d1a2d7c5ad818516b91dde53e812b053e31ec68e8d6d03762d84142816922e22edc390857126c234a214fca7d053e15bc2b18073025605a43bb8d1919d611ec2c584532f765caca708e7f06660304375477794fa0a7c2b185b102d21dac3bb8c7b18ee514c535477794fa0a7c37f856300e60b740b48777110634042c593610c6a341a441c1bb09fe1c8c8299171119a09fc45494190ade337c6128b5719ce162c11592731d251bfe0b4828b0dfe337a3bbca7d03760a7c2b1807305ba04ac0b48fed2ed2344c617948d08a61bfc23d858b2db22f44b95936103421cfc86443f58e3212540dd88592252233418690530c6a205c683429fa11a245c0398a7d186e0a7c16e8d0d16d205a41fa828b08f65cac2c5877726c22f6439f8d0887eb01cc53e8c37053e320c0dd82dd1a1a2da409581691a3211c40b08d3d0eee22245ec8ceb0e7e114c651879300d6464c2b8888282c301cc16e8d0d1a3211c461b8c830e3205a424a86ff219e0fd439f8d3702c22f62684cd090f01464e39f878129c20c9c473491780e60b7453e908d2272464c0b448899112245a8c9c719092a216446690530c6a30a4683821d0e761ac47288d00a27344e40b4508d80e60b7409584951a5e3fb468287232a8e26de0b48b610d1e1a0c84649af8cbe26bc4db515fafa21cf435589db2dfa577c3be4a7d95b226663278ad092672b443468a7c8eef24cc38c82a10b621dac63f85db0eee08ac4cc847106161a4463b881d28a620543c1830d236544e674c86ff12ed433e355828b0dfe040e42981030ef9423667186ff1a550a7e0ae815f053e346278ac4792be905a60b4939f047d38562ae8acc9adb34bca4b8d1c99f311ec754972b0b16524266fc5630ade337a55ac561158d05a60b49395047d260e5208d03179e06ec78a436981fa5fba0b4c16905ea08fa14fc47b2e5505a603981690a3614a42928cf91ada260c38c8495053e0da44d9830f0c6653243258d2293071a1461a8d0b1a4629245dc8bd68c672b3c5008bb915950da68af8495152228545e781bb2b1d0a7e24a8a1f185a137470a958e82d313ac0b48633053e34bc63d8ad11a3a523c5e8429f8e32260c1b4829f211a0c3c89c49b3952215a45e744dd954a15a4616416980e605a427582dd0a4e5d5c31986c5219e26cc26e8369053e0a841878ab50c8e292c56c8b69037608ac8c2c28d0675433e35d90ce956b3504685949b14911d265528563185505a6275807302d208fc28d85290a4a33e480287190e9235b455a915f861e125442c882b067241bc148942a956b2ad45eb514f836654f4194508d892a320c6928ad9211a5322331c5990cc544e695c8647285543ee2e897451c51433e9fa83a12eed423661b8c83061e2f62841c051058941ae3c181a5248541a639d86bb0f0940be04a809f03a105a6acb816919c5407e2cb8780956b2ad450a4fed9a5e290c27f8d049e1b3c345af4ab5892a2f3c55a8bc69e1b2cb45ad8bb9141139d6192927a9adb192c6404933861e53cc49991b299f330bc63d8d1d17a234145218bb9861e07149c591b2936730bc4d98d2a956b0714ae749b9aa12))) (q (ReplayFast.packedGroup 6 0xa148b346a788d21a9a4dbd309258126be2b6855f16090abe15796c493330d1489546d38aee1c5c36949838a223e5486c88d28da75c2c369885892af1d5c4b546dba622583a369c6db0da654d2455d37711234184bc5481daf7a15b458547fd890657d20f0cbcd03c22b223fdccdf156a2b323c3c533099a52e23bbc12d2a7518ce18d96d30aea057c18388ec8beb033461b8bd91a5e01cc6a28c830bea349456c81c30e320c6c24a94c923c62064345867f0aee15d40ae8ceb1a7a343468c84812e5917d60668d2f0eee01cc6a28c83186e1c645ec831b0e5612542fa84eb15b218cc68c860f0ada260c67e460fa252553447245f5819a34bc11f877700e635146418c370e322f644e189c5092a2b6431985f51a32266467e45f58ada16c438c831b0e5618cc989906f2f2a22fc47281b5036e06fc12d842510de15c4ae294e12bfa4e8a12ec47904b9107e28c923884bb3d3428c907e83c32f342b48cf2820b161ca6540cd847e01cc2eb80cd03c217d4082825d083e183c63c8ca70a225fac517460f8c9e2b4468e81c30c1d107e039825d09d61c5c24a8c2f18362a9461694c923c649e42ba868b0ae230a46158c2509c20dcc4f6425da54a23a44f188cd1196235440d88ab10665cf48f2815f18ee53bc688410583c21c9403985d70e2e0414275825d05421e1c63d8ab70ff615c420f879718ee504c74f80fd20b51fee24a94df0b9e173463893570d1618cc63b478789d6193c568860f036a173c94985712802107c689874988f65d2a307c8191112183a12ec495185e306c552825d036a173c9498571184a4394345856f226909766178f3d04ba15c43a494df1371041695288e9119a232c2b8881b0f0e22acb9e860f2ffe4a94466881b2e7a232c45588e90ae2522408281b50376057c2e78527147d1e1e60d89572912149c82845f580e628720f0c0730bae1c5c24a8bdb17a22ebc5488bbd03c22f3ca64868d165907860f084eb0e3e1c5c2fa9671036a4a4c2e78bc70ae21a2c2b788e48beb1c5c415882920aa4eac2b894df178e1a2c2b78e7683c323a48c68571036a06ec0e18a15179e05ee29385ce819b08fc066817b03c217d43a5c64f2f3917d627580730bae17d432782a119ea31ec2788d050e9622f440e881b102a20ac881474b82ba591c30745f58e2e30bc6138c1b154a15b412e81b506321a2c9498c2486335aec468425d892a3cf489485710d16537c61241e182f61c940668717047e01cc24a8c391a6233fc56d8c85282a13c42b68d0f03c253cc40e8823102a1da431a96eb0cfe34e41038d3f0e822fb20f0c15d02be591c68d417b8c9e2f42066c0730bae08fc18c87250e96438446688cb11aa206c4368811106626bc09589b711d256d421289e3054222f4bac93392e5e0b2c02e8195019a078412e87fb0bea52243c3833729de05dc0bd93e11d4e33ca2fac72521c2233438b8495157631cc4488be70bea53943fe87b493c7306c552948b185926de56d8c8528ae349a4d7c23f0e9601cc2eb832b2d311d2e18c872500e6175c24a874b025626dc95288e92b6a233446588d50ae2109440d8811106626bc15088bd2eb24ce4b9782cb032a078412e87fb13c652243c38337037e05ec98d889117ce2004a7249e382ba1c5c24a8ab718e6057c2b68c770bea591c63a47fba54a235441988e92b6a1094466849519ea2b4463d8eaf29120cdc32e8241037e1fea4d7c495185e309c60d8aa51d5e522434581b5135d26de392871700e6125461c8d3119fe2b6c642856d257222442fa81b50d16343c676852125251d2e39285d706424a9447495b5119a232c46a8425103621b4408883312ae0a8445e9759059a0b2c02e80cd04ba26dca4491670e96280451d93e102f605dc75349b782ba2adc82d815f2c8e31da3a5d48903761d2c564495798362a94a4a8a1e86432b6c6428fe714990c6603985d717b62f445d78a91177a2f2438f88e90ada46342b88891036a070c3458bcf29c22f1a083d2fb0aea15f468141058b620a8438b904713c6415c8c6878712ae23344678571020e10940da8321020a206c2e794e12d56146466e83190afd1d2e1508725208e278c82b918d12ae1e1c4668425032604b48b18321020a206c3a5857f2d551e1e150904713c6415c8c68957119a2354212881b10665d64b55916704ae1e1a4d7d4e1184926b62b894e0933322ac4c188c692670424150831b126626b24c1cbd9190615a4692888903763acc52548ab8636415489e88ab116d24ce4098797103622ae2b888832e79222679e88190ae2220e0ae94028f0f02b43c3463382be158c319478b83d65a8a319c8c7227a22f2307d4a31a250d5e1ab860f15910fb61f697491a59183e2b6856319e1175e2eb8bbd0bae376460d45d7a1fe0c3c3c58bda85cb0b9492f43fb845608720b4d31d047505860e1812780e20fea039c1612ba201ca069c495185a2d0461595c7143d01ce45581610e6605a403989af01a611ec912888328b6462c09388892b76175c63e8bbd20b62d2c10681ff1e31175e039816902c21ccc069922528b622244558933135e220c8c5860f0e32175c42e8a3d0c65222639986b125225b922ebc16902c21ccc499807301a6220c44488ab1d3226bca2d918b0c1e049c912847b0e3212540ea863321921564b8b950928621c5427582b50bae) (q (ReplayFast.packedGroup 6 0x15c43488a3d0d6228749d788ed0eae1aa438b93e509d62d7ca00874916de216432c87fa81a705cc08f8a3d012e549c0694173823e15c404b8a3d05c2186c1bd411f854e1d0c51e97d1023e05cc07e85272dc25fbc2558b5f08fe476496d4173947a0b8c35a817328324344a704173aaee28f49b08a1d012e047c17186a9094613ac95286912b6a0c4418688cf054e13fc91197972d7a11fc23d817289ff1c5ca0187db1879128e348871f16be173c4dc81b52c022d7461e8b6f09464f94b8c856f0fe5128e27f851318510b8e08f8a3d012e034c2938a3d0e86025c0828213176a2bb491886e4828b03fc4e240d3a52e1e1c069411f812e1d1c170811f0a660dec51e86b50d661a441799361143a0a9c3a197d1028a0b8c1754145822e0514311437b812e28f416fc743299e041208fca3d2fa23bdc08f86b30d6a028c508874a823f28f404b8743020a084c3a582f3023e0b7a1b9c37b094a128c1b992f886f711f482292f906f612aa26ec4dd0f3230ba3f9caab0afa2ab23edcb6f142e30ac3288c4a81a71d0c31380d308fa55c23c3c70f0bd22edca174107943a19640834623814611642e844df8c5618a421a96e2870b101c73c840a85c319643278d0509e233d216fd7d11dee173422880a3039a48740ad411fafa21b8c08b845908a2028a082c62b0c5217a4069d0710dc5025e08f809701a64dc431187cc81a728f404b86b1143a1a44153811f08f20414abb874327ca56d42b8830d0622230428c80d30c461fcc27440d3947a1aa415384790e861c5cbe882f1023a59ac63180ff104a2dbc9b48e930cb2034a04bc105147a5f441708571012e0c344748a6e812f28f408f87db0f0e0b7c17084c70c56084ca5c85e70ae255dc23c81052fa2205c50e87570e3e509c26f8c6301ee56540d684a9070a025c37144df81fe20945b78c3b2a8d0b8608f8a3d05be147415384790e864d8450e82e109be0b5c5a0966a89bf55dc08f8a3d0fb61e1c16f851d020a287495288d510660a9c31584cf2f2e0c341ab833885c328f408f87db0f0e212423c874309be2b3427482e103aa0d5c7bd4acd8c3a133226fc66d09bd21263a1971b10920bb408e8bcc8f0f4c5428c9239252e0e1208fc105147a047c2b8861b147a5f443c38a6fabc228723c3c11f020a28f4a6782a70e862b3c315461b8d221ac49f28a1c823f047c08297d1054e1e1c53782110c46186c3178acd00721ffa566c7470a6e139c16b8acb83aa0d5c7bc4a6f947a1a441539361143a1d1cada830d2f2e2b345654787947a533c51e9361143a047c08287470f9a14dc6b481d506ae3e2c7c4876d1ef20b547c14357aaee193c32c8f9d1a39047e51e96070f0e0d5c153811f0b26132c26096bd0d6a0a9c3a1832f05e1047e1538357147a1e1c3548743023e188c30d935b0fe613a424195c114de2b7e2298aa59dae5d92537c2a7023e1e1c30d83570a424d6c51e86a92c0e04145b78aa48fe70a9c26296bc823f0a9c1ab8a3d0f0e1aa43599607020a55dc3a197d126da047c1788d150a421a4418695b514de1c5c1ef92512a52354c58d81bb2252310c3278d70823f0d5c2908a3d0f0e1aa4b038105023e133cb1c87f32832491ca7047f38e2e4da4928952916de1fca3eed419016e0f321abca3d0f0e1ad4be882a706ae28f45d787dd05ae188c27347dd947a1acc35a87432fa23bdc051811f05e203742e74787947a1f74a938786954b54a438b87f395be1fca3c3c2a7147a1f7429087430e8e2a9410987870a42047c5768bb588a24cf2576d7d10146116437392470ba11e1e5a08786954b1f7415387430c56133c1788aed17691fce87092a514de2a943f98b1a976b5f445da9219246246642e84bb58dca28f2576ca0b14792b7e3a38717119a233c56f90ad1b4a544450b8aec95bf2b7c42c4b418e1e187427448498e8618acb8d84cf05d91f7651e97d10fba164c5a08a3d0e860a9c109862b09b6282c17847dd947a581c3ee874b9dee015a082ca3d2fa213ac082874b10921ac423c82a711822f6c5da8ea926b62edc07b93fe918311e43a1861f09bd2126082874b09d60b7e3ed97d105be4b6407b93ff2e0a00a216fc479176d04162758743147a2d7c08288c10bd24db41ce97cd05be5fca082ca3d2c0e1f7451e88490d6a13acbe8810506af164c93a97d1183a1752082ca3d09d62d7c42486a90cb21ad435995770e865f4477b80a3023e04141ab484989d628f45af87db118221242c997d1184a084c5a04c2589d628f45af87db11820a9c42485930e865f4431584db05e2282c5a0d2750dc5282e13686e491834c545a04849947a581c3ee8a3d0cb213ac2e684511dee2d7cabb87432fa2230410980a3023e04144248357892a13ac38b85cf036a282c5b783572b39230627588c11ad213acaad4bdb8c46186c88a811f05be4d6c8a64bcd88f25f44b0a93ff176f5d9c252474b8e8e19643a54baf8d6a1accbe88ef70146047c88784e70c464baa50ec65914392d7ebe88b5e918328f4275971b0c56502c46085cc96bf114ca6f8c1d25252ca6594864d184d2d7650f864d14452d061c29238959f15c426d96f2959b1c3c26b96389597187c9744ab5a1e212a2552ccff0c9a36a2537ca6f0c9a293253ec1b301451fce07587f294d71d745f34a3d8e8e08fa4f1c68f20b9271607b80289387) (ReplayFast.packedGroup 6 0x36e06d87cb0a2126e63218ba0935b19543218dff0a0636aa467c5e3119d0a6604e80910531234e08e8a1c9183024c05084608a2319643a3940d0c8634d2272c6552091120e17982af20d90b8632a8c808427177c1bf82e0829b14340a640e9a5f25b8206dc0e9012e084c371869122e61bacbe880db2d82120cb22829521a217442ea857109d61464aff847b27ca4a8c46044dd8b1a1742241c01706fe0d34566421381d2114c04b843b01b65b04be8821311821d5c241835b11a6180a241c717090511463218ce4873f34cc3418b62869b5b04be886030e1e1c2455a421388a21164b6097d10e861e549da85df008e084c05184dd05a311e428c910e81b7025c1cf8f93012e036c2f1860305a2442c37542d1812e036c2f1860306b60e7c07482d1069a23043ab8717269e45dc21d84838cb2190c5b18ce526a62b4a06dc09701d20b441a6839f2fa2144438887090bca2b2c24180db0dd61b9422c91bb05d20bcc56440db812e03a4168834d073e144424180db216e53ac30097ef2462048a06dc09701d20b441a6839f0a2217943058203057a036a241c5e515961784384871105e2120cb3c86ea890709b414a934f08b245da1cfc09701d20b441a688c1252e2d7ca0c869109d609bc86889ad27c90d36be88795276a011c1cf8025069a318a1cfc795276a011c2ef87432fa254bc288964504224a5ca0c97532f961aa4359913329e10b4604b82d102322b22168c09701d25f44168839f0dd61b8c24191c709ca4a64274c9b9143913961cf91770502163c80e4483a442486a1cfc74508a6114496e84e50b8a4b9c1d1907d20510b463a297d10f2a4ed42ef8213073e4db41ce848305a213a415396b725c90e7e9da8aab0dd644cc1bd8795008e1d142ef839f2fa21444b5492652ea52aae2ef82130e8a0e7cbe8845308b24b7428880a3073a35824dcc5e12ab9235e28184f11aa9234e38785e505c51046992841081b7036c3e946b585e618143ff86b4822b179410b81148d6b5f443e9811324ed084e3a186b5042618a2424cafd15dd139696e88e909ca180c1a485108a271d14b6445118c06481c30240e98f96025c16388c110925b042898aab0a221964b56864300b2347c0748ad28a27234c4dc88d70e3e144a4dcc47929c659dcbb648d38e3e13ac28e8513a1c2196446996ad1136190c68f8d0713722b4a288c5110a265a4246bc6590c86235a424c0970f9621247c98fa2947b1c4451e47d38e221f4a566d7d10c1618141bf927690932124564809682375f4493b92db0c05036ebe8870924ee046c56581152caa036ca574acbac82533a564d147155b4e0c3054aab8c8619645224a6f86f23b74bba4a3d8bca0bc4b2093230dc91f4e38487d2943b41b42f19084942f19645644a11afa2271630583752595233e2f2814490930bccbe8809710920dd41be96450f96233c3a389830a5a2714508811320d92846be89645138a26dc079906c938b5f4430292cb0e1e1c2408990b2936f57cc0ad47d385da1f4c17548498f96025c30187090e221c3cbe889b724ee044c42449b98aee5b5a4dbc0970406182a4c1d7d12d820de49e186030bca4be2467c097119e14741cb48e98bc6559a467c7cb2d661f2cbe88097119e0dd41be96451cfa59f222bc457089e028a467c0970c161f2cb5948c18cb2597a3e9c7f72cf51f2e2bc80970f2a4ed43e580470bbe1d0cbe887d32d82137626e952e8fa7011c3a183830692022c9c747cb8af2025c3ca93b50bbe1d0c1ba808b2a5d15e604b8293afa21f2a147c5df21090a0e39f8327203d0a0694b845329625d4a09ad7d10d560a4a074cf9511aa20cc469889b0fa60714b6b8281130615ec2bc857705060a3c074913f0269212617990b2812f025c1fa47f38d020f140af95be8fb71d74996957522f51e663218da28f0f009c00d82048e9711e42744749804e08d21fac64f0cb20fd2326c15b006e41e2313d2530951188e962973f2805186e23d977a873f1acc1cf862689ff0244adb44dd84220b82251c49b0e290dee35486e286af11ec38a42e3828a12a2170d0452c690b7eb7388ec82e70ba40a382f0823f36046cb4107817a1baa082ce9d20c22fb206dc2a72fa2045417681af237645b437240d3890e12241ef924d0aad025e3a18a3d0e2e5f4404b82a701a6036c08280fd2fde224c8c595e105be287462981070d221ad435493af11da047cb5e9075010211f401f949916de2164571864d2009041606d80d3012e28f43a385352a820b8c2b8861b0e865f44082821105c210d40b942e381a6025caa087470a6a036c51e9361143a0b8c34893e5020e11eca018e93055a2edc8cd42e3947a034c04b87470a6a036c3a197d1020a084c10882e105c605ce0b9862685c7025421482950dcd0b8610887432fa205cc291862682e71c3c2f481450949036e04b80d3054e0dec51e86b10d6a1d0c359852301b6047cb5e869108ce0bcc50e87470a5a0b84abb92a52b6a403446683111652495c4368491075e137208fc2f3054e1d0c17482ed035e0cba06dc09701a60a9c1bd8a3d0d661d0c29182e10d221ac450e957727ca15c408395b5061a036cb5e8467254a233443683110e8e14b45948b5d03aa0d5c56592571f0e0b5c2498f1701d612e455540db854e1d0cb1c9309136e0bc491180db0ab5034e08f817301a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c985488f958228140e28b0a9093593cbb8850d16f9140e424850309ee2baa3a3c521245a164455081af111d188e04f8622893f1c541a7849f29d505363a3814c95cf148499a45e98bd25682567cd9b0ad22bd2565c7132be20aa2412c47b0b165164b9542a985520514412964c952f325464949b98b164b84b6c48c18caa26e2312c6251fed1b2e46086ca8c6b319431a8c5e952b1a549d24a918e765f2a4d6c9ad21c128f607e8f4c946f009c1a9904a942f190c6b94125824a5ca423f84a492ef11c42be91a291d300941ef48a184f21fdc10a481d8e7644123facc010a062fa23eac7d50aca15b458647d59b3215a457947cb8f962bdc2b48d9c8f9715942b68b108f3348b495890ee8d9710b436546b38b464602352c7d5146d1a062cf8e928c2f17741e2829e8bcb551c37c87250e422f942f28bdc823f36ec08f45e5a9f230121a6c721069915ae30b857528c9148e327864318b9141e32787470f3113c60d981af09cd11462b58be30ad22a521cfc15f2ad90c861158f6a85d7560c8254281af7a20746cb40db81b60a04288429f85421fd2140c6430cb20a0406d8681053e572c2288b630ade125438b885910565ab4aab830f18610a0606d82eb05024a5c35c941908a6434414a94e12db21f72175c04501b6196417583210c86078424a8bd3073e347c67b87250a06551a1a6c7230e4a2fba190c3792786182c07b834c863301c428342eb81b60fd2170c70905d50a7e022864317a5036e18c8659008a1d1c06d85f5278a0a7c32c80db09f6125438b84f1118e44f417087cb2086195461a421d8542087214fc65501d333a42b78ad681b7196418c80450e2e5f4429195e10f2a4ed49e296c106fe07dc3408201028a411406d86a5053e1acc07484a50bca13ac34885d72b6a0c82359c3a12e8e1d1c24a8717200a1accaa388c70d22329cb0c8e8e853f12545968bbd15220a7c5e3468191422d5c3408b6491431a0c3478ce6903f25dc5b086831a551e6e3cd8ae70ac22c1a3cdc56f0ac635722c9c59304b91ace2ef955329a6228410a46a581421acc9a782150dce10a4315431986321a9432c865519f51a9618c865909f6011417086a50caa125438b8bd716ce2b5c2b68eaf050a4abc415906f2c12342c186922d1a851a9624a80450e2e078442c88cd0caa2f5ca3a90468a0f03ac00344fb89f634ec3418b6689e3011427844fb8cfa1a245b244f18caa2f5a18cc523276a07dc3ca835b0e8e011438b831909e213ac06d8a171b0a586ca21875916be2e0427d8b59053e336a27dc71709f62de41de8aeb26a6351a278c52306325f44af0804501b62fd487088d51066011432c8c7319fe2f241778b5886335f4429195e1008a1d1c06d86a51b0a586ca2184eb0a0e13c45af83188d4b011429180db276a1e541ad97d12bc2179434886590bae56d435240dba76a08043ca80472fa2177c3a080db0e2a121496d46fd8dfa124218ccb5b1a1e1a0c18c474b8ada159458a45e58dca45742f246b585420fea352cd0f0f362b6a2f2c6e327fa18aa2b5c56d152d0c663ab84eb0e2e13c45e58cdd062a15acae483188a470114066c7470cb2033206dd7d1012f18b41ce964c808b025c5648045012e5f4429180db054e080410190452546144206dc523008a036c39f80972fa25784b6097d10906080456544a38c02128a291c097276a1ad2289c75d0eb22d0a175c70f0b1650b472840df86ea180a040c327268501162898511008a036c06f808101b6025c02293b5054e4a8cbe889ef0d8a1cfc291940f2b821cfc3628523271e503c15392a32fa227bc10182011cea177c141860325ba1a94afb840b057a49a459b82ea8103144c04085108af35bfc8fc86c107b9020602280db0102037e87e90a32eed020604b82a701b64a8c2ef8513008a1394be8873f0e8e180c29685a1276a020486180df0af20b4c2f24579959e0a5cbe987cb03aa15e22f2c7cb1fb516862ef938f069254ba2bccfe1167a3f5a289d7d1012e036c39f95e10a2608045658203054e046c01284831591144e04b97d101b6578435a8aac85ab1964b564045812e011408a8511012e036c39f8045022a11e416e97d10c824c5c57696c105aa079c289860315de28741d1881f023a518c3bd8a3c8a270dfc30096c685ab1cfc08a82dd0c16181456683790b421c442f2811d0e962b2c57e82f0822b11e42ef966a808b025cbe8804511a6011406d85790a225f4404b874716e22bb498b86410c061c3c38885e30bca23a41d18aef25ce164458d4045822a036c2bc8511012e1d1cbe8860b0c0a144c08e82d524ee011496a45138c0a179456585e30e221c3c30585a127664b9c2c8851316372c6c29b41158af2025cbe8811516ba2dc6300908496bb036c288873f012e5f4430185e3147a0474836411581b615e4288873f0f02166491695630f522bb404b87470c1618142d087110bc6179408a95eb2c8214dc17885132d7e53ac02093e32c26249432c95ca96831954594c6431999144ebe88aed0c82115c371873f0c0a2844387851328c614dc3bd967e96372b2cab78afd8ef6207a577d7d108ae1bac899840e95db0c9435c87a895c70de43014acf8cb20b82369c5690da52ad6344868716e12aae647868f16a1084e2ef87432fa25b04301952f0422084a3e5c6550cb234ec61a822b16cd) (ReplayFast.packedGroup 6 0x431404e80a10d863c62789cf131e193c66bdc878499c32c946368a7719c2335a789ce791d3d3c363b4912910664f545a3830f16753be65a98b47141e2cec54590a51721338660b90a51be11356bdf8ce0890b121426a91490f013b760b881ab035a1e0276bd0c504e60ca401397a09d3f28ac1878a189b4b36945074e998d1e1a246bd43d987b21b043394e8fa42a1df20a2c37702893a1e59e95429d0b3bec77c434f869e4f7a73fc5f70169382614192bc9b475b641f2438780420e1cb664cf9a90a5adc2aa4b4f8d562d3c6a586e90e125a74b7d444f8d56114c2278cc72df61c2442997870ef9331e85a90c5013a30162d3919e969f352c6e98cf896670a0c2c895588bdf17bc5998715004e425a599c5ef00524dcc33996690cf12bee0e28cc6950b10e4528474b9b463092323c74b15f518d6b8382830b162bc4192926f2201090631a864721c2551c46688d5169e206c6028833172a2ccc1879043291a0cdc0e18241150937e6a798e0920852e566fc8689172918d67a186349cfb1aacb7e86e32d3a009c6e94c07a54e493cba296d896672ccc3448c0682071aac39e92fd020517963ae85e49a971aac08141638b16058c9548b36980b1a145f38d4b168a523459c46478e421c9460287210e4a191c6064d4b9a96070c6b44cc783762a0a5a7cb4f0d121a346634b4f96a21a145a74e79838a06ec5894e518d161da2309c7190e5621644b588130c2538de5a38a0f17722e22704c22702ba3e5a687cd0f1b7e07145894df7ac925e626ecc0711c4d36fe51a8d0f158536ee503856914cd36deb38960110561a4440d93bb2dfd184e30996ea9b5715c46d4c6911e591a9e27986a69b4b06ec5454da380465f024bccc6d164a305c53b8db112f237c26c2ca6d1b4e37946308b192bba33226c0ca7725fe28d2682c45f1ac1329e6538bab0d0a2e7a311cd05140d098e31182629ae74c1cbad86e29adb47148438d6c9ae31aa474e969d0dc935b622c86ea9ad31a343428b989ac35ed40e885d49aab05ac2aa4d5389fe440259ec37f1679353e630822b173d352e342868d1511351ea598d47202a0ec48094d47875a0edc80c4623aa3e5cc431194309a0730fc6488be116ee4efc6bc4cdf9b5e36b43508db297b736bc5ed8c448c23184c3088fc491b3340c80983b9203117b62f688d919bd34ce04980950d9932f6bce979b2f3d2dfe3ab957e8ad715ac65e4b6d96fe1a2c3468b6c9a63367c6d884411aa134560af970c979b36c434a8db2977f34546988da696ff2dfc3478d4a97632f346c9856315f113862c384e08d5b1ab45df8311062a2ec267cc70919f1309633c8c250ce534c61ae83611add34561af83611aa1310e81b8c429a2314a42524a558e321c6c52a4d0f837a06ec6604d09967e2a32682ca67038628d2681c3b3075e4052680cae9187e2f846af90a5192133fe8a28a2e99f359443394cf3a9fa46b25e3cbc71b4d33c63ad875d18a133b63ad875d189d339e70285771b9d338e6d88a77164a37c4b6e8c6c99c336c460b8b251be2435c63648df8b4a237a66fc3d50cf13376a36855491bf237c808456b8ad637a42b98dcc997b15ac7014ca78d121a3470b48dfaabe237c9d485731ba932961ce862c99475b048364c9589921c52649cfdf15ad128625096e8991f07fc5b44c8780e25982310c0470c41318e2f387fd9f321ff40144c5f81924fa262ec5e72fe5314e0ad80349887350467584411a491e2e354963b0f163a7261ec56f17cd30eea5d87b693eb296c52f857d14f113f64fa954109f930e6807900d07564022615cfcb1f920eac7e64c27a80a19da612c275046919de33a867700d217ba5fac5dd0542450a5f6cf8d1d7e090c7d742c9a0063c9c1648fc097d334ec32a8d3c8c4357b41c342eb8e1e1c2c17544fd89fa143c27a8a5a89fb299c27e8dc08c2b188430a4be59b1204245f54bddae4a5ce43c04bdb84562e0a5e6c56d0abe2c225e3cb1918c2302486b8de4976f5b4421c85ac961f10f46bd46159b7e38242be86148c4336dc31086148e63028489d422d933a11a438d8731054208b255ec43507420f4c2d3414d8ada1d748d640b9a8ea053467d403fa78e0de4b439499007e01e404a80b907ca4302473d29308a62c3cbda88e695732af4643856315712ed6141873f0b163944880843307be25c45d7c02502d92bc639f8e50935f26bc6c6856315e12e0614186c51cea57dc74380a2961f114c1e694de959f3fe41624747959e15942b68b0e89e3120439e949288ef1484949845328d2537c0e78477079904c639e8ca32c0e48b42c8852123861d1c09884f0957b15bc2b08abc9523177c5484b79861e45625b8c527095637dcb9a4a97994a2a5a5aec58b26bd2c563ac8b1496b3165c3eec7dd2135271606f906d13892d5e2b894de96870de44f64b3d86ee593259bc70b0f012c6e1068f64953743bc3cc842d205e2a6a58ac6832f65233e96497ed119e4f1a447c88f294a512465e42a98e260aa21fac3f51d091c8e39193c095eb1ca49ee4593803e2bd2168c2d10b252c36229840e96175f8caf04afd80e634c206fc5e301bd2bde38b97d886471ca4191496f8eb225ba19ac04d19c1065e2b7833482cb065c0b2457f833215fa57ac0191cf92bce21097d495df249c7cd403380c200ca575c2a72cf92126424964a9583)) (q (ReplayFast.packedGroup 6 0x1c640ff89e30512335a786d50d194e33c455387190ed23b943ce882303863f34559975d153d2e5629384ab02a65cd2120c767172a143412040e581ca5d5a26acf0d1be213547c28e069e1b3c345a98689033d3c365818291197e1a24786905b95f22acc54f871b2f093c363448cf11606414438d81cb118a3c340bf91f6997f2cec5d18b47151638cc5c84b99973232fcaab4a978cae58a20cfccf1197232845618caf1846330454b871b033d415e5898af909da2c02072c2bd01c9258e4b18c6a9d7b08340388ebca0a3364c5f58dad1c663112072d02920a24a6406d8b551aee543407288cf139253f4a2195890c150396828929901b654346bb8b5512562ae47cb80e513921c6c829c769104618fc7e6437fa8d63812072d53f06fe1814387870924ee129476e814b01c9414682886050e1e1c2476e814701ca2842828d29901b641444e4871b176235dc5aa8ab90ed2237441188731a063e54b145051a5425b82613c893184d3e4e9268f92a09757bc962504987ae272a823ca8b272e2aca74cc5dd053d331e31f8b1e96ef1bec1fd872d0e5e2fca5a7ce9916ee1a1c5d546ff9736370462d8ddd1c0a2c4c37f8d6682230a24088440f8dd244cc982840f008e19da1ecc6ab04021784b7f8b4f07b2331a2bcc5792e2650cca3c8782a06f5a1c3c3502f8a66239a4b3c0db139235dc38d8966a0530bec8a382c4a03f00e41024b4f969e113e22796fb2d6242d280ec01900a93c5607f8f149eef0f147bb5019a45a591c0d58aa09aab355471450159632385c5cf8d4f1bf633246308c09038646125c0cead15e22e0435d8bb492c7258c59196531bd9259e5d88eeb11ba21cc4b38eeb17623694671501398d6258c53a8b23214a37b2680cd01149d35a6362873b1ad13e8e6488fa3149d35a62c5897128aa39ca5cacd69172940460e18ab0a01f070c19d5009abee102a71ed4390cfe5132679cdaf0ada2c8a107c20f0b022374679887d17d6295c6c48d9f218e364a5f2c71b1c7a2f9452b49c9988a2fac6508b831b622f6c4e44fdf98da2eacbdf8e072cda38827e5ccf1041e33ca709cab30ac63142040c73f01011fe61f297528d6f2bdc1178fc52bc601cc31b8fcb199d0f963fc83e529c2028435b906a9a2b33c457b8cc918c2383c6d38c091a2a384ca7e872f054251727e5ccf10e321da44118fde9e873f2c66441cb99e208bc45f8769039623726dcc34f0c11072e437888b10464024808900f03963d0c6dc501195f22c044ce8b128397403c6dc81cb02be53cc6014db99b7226746ee500f9b12364c8b78d9ea0133114624899d18b53fde5928c6d2f7e305c84f8df0978f33247e58bc6959703f4162871315965b849934cef97622c946e88c6d2f7e36c460b8df119de35026c2cbb116762d1c5458b5316d22e0c5c48b91061e33be85c815f19dd338e66b8b252c3a29dc0dd8ce28a0b29b42828d8492cf28d47fb89669ff31c44b26837d0c1138de71b8b529f3733545918c6b1bda36bcaee8a7485b33e2c16c8e8e9d3f43bc91685910d720ca40d294e09b4b3b946d288c71d3e20447cd46f5a20a162c37a870b2ab206842aa4ff7958628d40758ca099f309ec67c4fed98261b2265fcc59197e0c3c6004fe7963e15bc6ba4bbf977e4fca0f4c71903d12cae5958e18965f358c5618c91198232845978c829fc32be4a7b8b089fbf18dc7e64fd7a96a182403292769d971c2c38486092ef655ac76543fb87f6319a35acc67163e372c6f38c0f1aea1ad45d14e8f8d563a3c4294c078b1626d460385550e1627327e6cc67163e379cb298c0e892f125c6d64fcb98c20c3c6044fc59992384c6308c092e462e7a6a7cd4f1c253e567e295791b9e3e545f94d159a2a3022131c47b04c64b127cacb89277e31221fdcb1f1b96379c6ba83fb174534567098c61277e2e7a553cd6f18c22c646048dfb1bca2e7c0388d1493c319e433986c3216905860ea8160939b162c7ca492b93ee24dc4bf894d139a24ac4f04a9395260c3c5534fc9afb6231a7cacf9d21f513ce6e28a6d1b0a13cc6d34f6b9ed61c647ca4f6b9ed6216473c95249dcb44a478697be86330c6451a4d51970635440388af89d433a8477280068c2f33c45a98bc5199e32446508c23152e32e466a872f0e36185a7e2cbeb1b5e2e0c9df8c4492cf32bc4b38ca09d2b29dc5278a7114b6297c5338a7508e215ccade4e7d83aa2d4c5618bc51cfa32420b0c161146939f66578dbf00e23a5271bcb3b1c6e2e6a093cd011ac607545dc8e79024d23a63ae94c881a70a2c06985330de9034e2c5902f01a625c42a988e924990d661ac8d4b1cfa1c24b7d4bb9953e2c045598bb916253e8e6b38c3f17c22ee46ad4ab996a62b0c5e28c91195e308c55c8cb90d6a33527cec5c725c13e6e0dd8f9a86332d4c5618c91063232820b0cd63141e293c503816114cd3e6e54f8b01247a2aca7cbce211af6305c6e88bab164a1e6c6f886b518d93e56664888f1ef53e4e385972a8a0b369c2828dfa9dd71d743ac8c6a8ce354dc5d486711dd62e6a7c5d06321421dfa7bdcde516323184b318c089ed7299c5038e9f29913a6e115833a943328ac53b8a0f143228d474d8a748f331e649168591013e470a7a1c1cb19813c9e62d830f18053c4e7898da5a5fe36948944f1b98da29dc66b8c171ba22ee47034f19846a) (q (ReplayFast.packedGroup 6 0x58c0728297016a0b14a0d90290cbe3aa49628ca309460d6c10e83bf1d261a044e5859d0ef21dd4b45827d014602ec54b80db1c425114bdf8c6d06422eaa10ec4eb029242540ae8511169e08745ac8c82843b2a5c56694451af6236c6a0416381ca0b140b180db152e3e5a0b1c9cb283a5a1c2bc40b581ca0b14814816311261e1cbab823b08a602d44dc8f932db102d6229821d016a0f942938aa48477039416281632eae1e1c449823b0b160a2ca6b92ad2f8108ee81480e5058a058cbab941b043a036ca668ab9197e578c5b88af717620e7c1fd416381ca0b14814820102c608ec2298ee32ea60a7c13b858b13de5b641e782870aa909de13b83e4853f0d2c8a58b0c847708ec756858b13de0a2c2aa855329ae00940b68091224908ee5b8941b0476036ca9b94cd15722ec465f839f15f21c6c1fd4287839e45cc19942778bc2113a11dcb710d565bfc4ee80932249058e07282c52052058c11d80df229657cc892808f0126024404a84551b46402211dc16316e208ec756858b13de0b8495985528477036c6bb82770c2d058e5b885e11396058c4e5829716e2144411d922106b6100caf9912519de3614048828902e23c14663423b9396178411d416382c64aca11dcb712565039607283f4841718e466741f5850a2a9c773863918cd054e59d8b4715162d4c3808b9a82971aac90f86730e120b620a3c0c508b90396244902901ca07d40a5898310ba036c775815304160efc0a38ca116a62f146678caf1846335438d872f0bba11a4341829e828f510c29683d3074a036c5ca914b028e24940ae854f159a070c7c48f871e2e12e46e58bf32c623122105d14b2aa210320fcd25d0ab2155c2cf9742829740a4072848903ea052c47483db17ea039481481f50912052c47483db1ac608ec775953719422d4c5e28ccf195e308c6488cc119aa1c6c11582a10e5e08342ee846909da01c414f87070f720f0c1e0880f0f3a208c1b38251049e082c167830b03f20a1c3c4423ba05203940fa88e9288608ea121d187183908ee81480e503ea12240a588e907b614b415e953715c2086411d940702a624940ae8acd03863db47b38f611d6a393c10f82431dce2d1a1edc6ab0bc25bfc96789dd07b62cba5facac3172b2a2c1428e32959b300c700963118b5052e06d86ab0bc25bfc96783db172a036c35592cf1d521b640a582bd0b0642545664b9593ba2cbe049845d2d61277685a8ae1046912262449756936b0a145a24489a05203940fa902701b635dc4da8983139208bc38d89dd139a12224eec0db13af333c31f8cd6939b036c7758d771dca51140e18f27181526d647480db1ac63bac6bb89c9165e1c6c54b94451dc923a60ac8ea8891356ac82d445f969e0cf46d897bf18da381c38d88e8867b2d3c14883590386311c19e8d31088220ac38d8e77187d0d665cd8c031c023af46b341f583ea0d641fa845305c227721acc58b2db2055c2e641f5aeae162c756902703ea0af44e2860509121c246aa41f58b1626d44e681570e165b644eb8553084e117c364978e81cb03940fa83590ff31bfc06d85f50ff22d663228cce8ff3578c65f82851c661fe45538ee703861c647bd4aa79c0218e46fd47f98c8a319a37fc6ab2dfa1b8c9a79231018a482460246b58732036c5aa95e3157254345538cbf0e321bfc14287691c6620cc0c243998d56352c38496fb0ce63b5c8cf84312e26169c013809d04690d660729029043a0d642298ee3016a055c5ac94e086b303940fa821d01b6578c55c8cbf06b22bdc5d88d1507f60e6431c86b486b32e54814421d8d564a5c1ac41f581ca40a40fa87f901b62d5410e898328862afc65c8ca1178a333c6578c231982320c66a871b17e92afe65f8285157e38ce5598a9f2fbe2c8a55fc28516aa414438d83990d062afc7738ddd1b83300c7198e00957f31446248c5b0ae62afa1ccc39918d508760fa80e50ff2036ca8695371572533465f82851d320af4570821920b6414417e871b07323b9c1158ddd1806370410e8d669d33036c55c8cbf1256258ca9f81f7283608041019045094e13ac74c8b0916262ba45808ad9277a2c8a74cc0db15720a1417e8399272e08ac40290d3227a340c82195931806437c5f9496381b62ae465f835b1d32258c5848b1315d22c0456c93b91645258e06d89629d33314461f8c4918d6316c9dc8c3692c70a141cc822b23ea300c5ec8be117e64ee45fe4399873230523fcc6ab07b2002c967907310e507d6072902903ea0af44b180b502ae53842ca8e9906ea1fe274cc60929025d925bbc39918d5258e22986ab001621ce92a86e883eb40a4072905d1f0a24ac55c81f504ef32fc5d882768d730f8ca0d839e87c72b841f18219073d0fee6788b0915d22c045598b1f153e2c8cafc83c50e5a3a621cfccbf050a414417e839f05420e649df961707f50e7e5ec8be117e62ff460a835d09de0e7a1cccded1c66386a17ecc671776314461f8c6b041a0f140388fb308ca3b0a13bcab92a6e09dc142905a84ef2ae46789537050a414438d94fd118a1da446e906f1016208c43989631f9a340c5bb85dd1f2a01c48328c3705fa093a0fad6e10a4e1c2c3878827208a0af419f82d9073207d435c82770efd417606d86ab252e3e1635592cf2dfe178476b919f2e9e4faa786ccf11e1a33245a98ac31922) (ReplayFast.packedGroup 6 0x162c4dc8d691ce638a40d5972b0aae0ffc11f870f13de18220acc297027a036c39d8f8b1dba05640facbab18da2c947108cd71be208ac0af82851e8d056606d89c90e362ec46bb8eeb02b22d4c59d86d5168d056606d89c90e362ec46bb8eeb052e0a240ac905b1d5e231446386571056202c89e8be917b230dc7cf939682b32b0c6118cd5041632e2084c109132a002a084c10902c207d4005873b041e08b407e92c51d5208ec8c5826302b22b2a11dc65f0bbe2cf41ab422d852e0bec0ea8f1b1c6e28641448d0f1edd083e084816103ea35dc775950d041e405438c88c7227a192c7fb420f9aee083c14b8eeb13062ae47cb821d8522543422d8c431cbe231c32b90d3186e34646928ad922de3432107d50d052e35dc77582fb03aa3c6c71b82891cb23dbc7898dbe821308fc005873b0d8a177c084935f2b4e3a0431883a11d060ae4b43410980161cec41286c502c207d436381090a4e260c07e833f09565cd40e7892b014504260fa816100161cec7c58825052e0bec5ee820f0212195c5ec4109841e28646bb8eeb0212087418782911cb241bc32b93c50ff508765a98cd505123f3a107cf9719c2039c01f4109989231b46118e13021238e46d2420b8456057c7a341f581b60586455800a827b1d842cb86bb2b4e0ca41399792824f0a7c65040d381a6316a08fc1c3103104460e18dbe81a733046ee8dc11625002e1fa800b056e034a01fd2ef007d034e3888604816b2e240388d5a8017034c05a80e700160a1c0938af702c2047c117813d022221740fa4111850e049c05a80e70486034c0058161023e04f41178af7022207d60fa8fc4827b082c6644111ae221aac1178af7027a03e40798c270cee089c16c86d90ef20444142820f1e863994837420f850a07fc729905e83970a14773411f81b6217456e834d023e141c2f28522823f2db40e5811f0d16235a0e5d0e1119a21b475381cb0c9e2e120e5c68d0d1e355a0b0d757024f0a1c00580d3048602d4073812702c2036c10e820f07a6510c29683a5058608b4a21821d01b608bc5ca8153050a072a116d00d1f5608b45d18b89071e2da2116c683050a091460a8c6b06fe0cea10ec0db1dd633045e28ccf195e308c650822d19a9083e06d9537045e039c5ca8153050a510c0e5415381b63bac5c1871b02a5072e77581cb0e3644c48378bf3061e31220e5cd9f188a2fac5ed900e82c321741ed4127824e072c0b089d703f308bc4e48b950e3627320b0c5e102c1072e0738127045e2d3c0e58cc1195e308c650871b123626720e5c12714ca072ca808b970475072e0938b97045e0a5c22f823b1649049e06d85e1024e05861eb826528f63092093c34d15ba049c5a0829702c21d7472d821d136905862729546824f0d340fc9501155607e487088cb11aa204441980d922d2555c5cc868f024d04f671b81d52e52039c5328fa302c239f45dc8e7900e23aaa093c1c31525002e06981cb024e04f409381cb01a602d4073820f0016036ca21814b01fe1a0c170414b81b6305466a8b771645002e355814b07b2002c1ff8872841f034c0938b03039602d41cc80db157254dc65f828505860f8c82d41278396034c05a80fd024e0b0c46787f8824f039c532839901b62ae477c9537024e05820e5d757050e034c05a80e7041e03e407982fd0642036c6bb81ca86435edc2f685ef20da4a5217ec28701a602d407382fd169e072e0e5819f0e360a7a17ec0b5041e03cc07c828701b61784bdb85ef252a4acc4f042e19f960a7c0cf420f850e034c05a80e72e5214c42c085111c6e3c6c6788be50d12083a167c2c3119d0a1e05a80fd23d9034e1fa80b5050e034c16180f314210a1e05a80d301e603f407c8287059e0b841618fd71d96127a167c0db206a3baca9b8ab9197e0a7c38d83fb20a63e5ca6686b8853f414457c40ff997e2d4a06ccb51168a2e84bae8b3881a702d406982c3119e4a6406c85330de90366817896681a7090c05a80e714ca0a1c14f82cf0b16034c06c86f501fe0b0c2508fd6859f036c6808ab91df2533480982850642507cb5082cf04560bf455942cf9d8a0b3c7ec43219fca3b34167c3c501c90a7e53280e7180e0a5c06d8eeb2a6e340455c8f971df20a447668e5901ca15846d24287871602d2121c2bf016904f637f828682232d1c3ae815281cb2c240388d5e816b039416280b5022204f457b97570486036c1178fc5041607d606d8eeb2bc62e540fa8152850f036c35b42438d5600e4613413d91265d5c09e87f908f64b14be083ff02c7421c375413da0961ad2088c0b501ca0b148148201040604440b1828701b614b4a2189b7027a497414f97c30aaa452c121892517e90a7ea21852d2836036c55f8fbf178a083466742878d5617841ec93ad07b5058e08880e5058a080c10080b52052260cb43816329ae0a1c23d8ea9258a3a4c25187750dc61b940628626850f036c49589632b35058e2f096fb0b3608d2088c0b501ca0b140fb902902c6260c28884d52092044413ecc6d182e36c4150871b1fbd044613e8b53199e308c0888cd484fb35dc11782970522416c13bce59139908ee5a78add052e0a4411d905b06b218fc6e584ed1b5908ee14b8291169e2b7422f905a843b0a4472d41f98c862ad20b1c163016a03941629029043a14b4a0e89b724ba07e4b8b92b2843b)))) (q (q (ReplayFast.packedGroup 6 0xd475d80451756192c5cf428780161cfc8839641048101fe0058ac904ee01fc126c2a7155e407a03fc00b054e09dc39f871504c62b240ac84a504fa01fc5769361102e0c9c04d96cb2bc1026e12185a7052a026c5e0407f95ba160457b85e716de0a5c126971700fe3aec14380db16a639e43384287850e241a03fc07f00fa005c7a842878a26283c9e58a0c84fb098c00584a504ee2b241418e752ab2079413e86b12f32015a13ec5f7049909de56483f484c708b4299424d808a338c32584f284870244810424180164b5416987a884771cfc17891750f0108b69c184a8841f5af4b20420b852e075476e80350076442c02789251d76024c04a8a890d9218920fad64103cf59ec3bf41e5ad4a491c8cb85d48397026c364415982b205a6005873f1f150566830800b0e7e0a9c0ac870f02d2079485a90c5013a22920b4c00b02b205a40e581e72eae07ce3b0854b21f9079e576885d0db21aacbfe81f28397002c39f901d1e3105a600592a102b105863878609093614ca0acc73f2e9a5d4436187a8829b1474971414bafe2335c098d7f102d1049e12695e52aad03e607980f9005104466488cd5078a32e207fc1e70be1039636186c1014503661a3912a81a75d7459d400b80161cf406985990f0238a40d5854881a7039406c800b0396036c06993612d1a15c4bf58bc70ca217d2069c1cb00160394bf580d902621cf406d81270e36034ca868b55029603fc088868302b205345e291b703860a143ed414d8e365434150814d04561a0ca868fc92d7225ba0acc6830e36308c0e1959c829b1a4499d877e8223036c5fa40e580164d4400580d901ca4d842d188170652024c02b40e5829a0364005873d0396036c09380e51d3e0754069815901b62ec417d8edd05b204420acc2fb184628ac55981f5038603ac10c81011dd903960e580db16aa0bec06c800b0e7a3b7498b83e101ca0754069816105b254dc0ac40e58396002c06c931707c2036c17d873d21de48b42c88aa12e4e024410580db1dba0b6403e814b01fe08ac7ec8f491d8a3f7429f80e4841730fc6338bbb18a231ac10683c51f75072e06c81cb0015053606c800b2fce21d406c95e1029907e66118ab32992316a0a6c00b08f21cf4add80d91dba0b7417d81d505b2072c06d814d01a607d4088cbf503aa044479c8f691c8a057c18083031bda25645c841f59846319c5dd8ab303862c6a0e5c73d1d1e276c3558a0a82c3308c61f8ab318a231ac0e18f7682b32fd40ea81111e723da4722815f0602532465c41539bce29c46d68b1f2cb2380206cc00b01b205840a981cb01b63bac71e97bf164a335c70b87192992381c16e81f482a7054c0b080d9001608ec0ac8c1718da2c9466b81f903eb5efc80c8ae7266a13ac4bc4159801603640a985df0e7a036c35d88912dfe0564318415382c2036400581530416335a0a9c16101b2002c0a981cb01b63bac71e8e212f7e31b45928d7b1c2e1c642ed94c91c0e43bc16e90190d2236c43f98df082a7058406c800b02a6036c60b8c6d164a07d40fcce07023e05740af93331be107d60b0800b01b2054c06d873d21de406476e829720c607d20a9c5df0e7a1aec44892cf02a618c20b0c23f041e058432b8c8282d30a245a94161841e058406c800b052205a411681f90477177c96493b105765fca116c00b245a0b7480c830d176235dc11641698522083c0b0800b0e7a08ec14881f9052e358cb6a8eeb08f205a422d8c431faa397c42c876911ba22e4411885f0cae1b7c6818d3d15b22da46928661158108eeb6a800b245a0b741869035045b3bac837871b1391058606c85df00161cf435d88912dfe4b3c0b08630841f0364005820b81b6072e2f386bb112258520b0c15302b3056413986b3065105661ce86bb26fa179c39e906909a652acb3282031ff1054e1ce86bb2e290536331950c827b1a1c3428c8881b3002c06c879901b604f45d58c1718da335ca228e21050a3a6a09ec0d901b6072c00580d90f32036c14b829103f22e54bf5866305f6543413b40d9827a03640a697bf1c3a305c6368cd7288a58f20a6c0d9039604f406c800b02b23f4c07f82892a1a05340a9816120b5054e09e80d9001605647e980ff051233c4a86814d2fd6054c7b5415981b205640e5c63f199d056609e80d90522002c0a68d6302b2416c14b873d02c2120453995bb09d6501c19e416181a6049c67881c30e363b920acc13d01b2002c33181531e1a034a0a6cb4f0d123f4c07f40d9827a002c38b8655029a3f4c67680d902b222fc581815307e9036609e865502c22ca406c8c0d16721fd454e8c010e42061614294c281b31c944d688cb11aa204441980d91732555c8b4830f2021058632a800b029a3f4c676813d02a609042fa414d827a195438b8d65029a056441688bf0eba31645a28c21030a2ac20acc717102a190c06c8dff18ca2c740e58ccc829b19540a641538bc25edc7439220829b23043478a16827b002c2c8922d23860244573805682130424584856115d104262b785631abd002e005873b02124d8440b8e810d62137a084c109001604f40ac816104fa35dc775822f02a627240fc82890e362b0c5e28c23195e33546608769054208ac23484ed101e208c185824f02fa05320acc73b01b61aec44880db0bce0b9209ec10900161cec09e81591d5a) (ReplayFast.packedGroup 6 0x1c5c38f896a82a71d14ab492e482371aacb7f41039f4a3ed410f8fe2820307340e786ae81ff0f5c9d68a511a6610b49f840f98dfa2162066c0990199026e27c8ba681334a6406d407f8d52179c372859b1ad60dea00fc5e70f1500761428fd08017007c10e83f500160a9c00f807f0402080c39f801d05e62bb445d82af02350206a70897080ff007c005801d15da040400597ef05e61cfc153813b05d9007e00e801f00161f34045800b054e01fc00e801f0f9a08442f497ef0ffe026c07c401f8132022c04c80810f0e002c00e82f30e7e0abc03f801f2fa24c245fc408180160a9c00e82f301021cfc157816d00fe0ba404c801f2546177c4f7862900d21dec2ab401f8132022c00f82c30131007e005801d05e61cfc157809900fe0a9c00f80ff0f0e122c081801523ad040e00582a700fe0074179873f055e007c04c80ff0f0e122c5fc40ff8bbe040c301401f8016026403f873f01fe007c00a82050bbe168430140ff8016007417982a7013240dc03f873f055e54bc38785eb25b612a204cc01d00fe002cbf780fd05e60a9c3ff80f3047e1cfc95185df1b7218240f9923b1702498c99391c1152101fe005801d00fe1f3457596b303de31a203fd75700fe002c153801d05e6020439f80ff221a080445d820322fa590404c80a102261e1483692772f72121c38a40ff8016007403f97ef0ffe03cc30281ef24ee026410b407f80160074179873f054e0bb409d97570016007417982a72fde1cfc1578201040601fcbe892772f9501fe00582a70e7e007417982af2fde03fc08197ef0406080403f902c826b052417641038c020d3a07fd75700160074bf790370e7e120c101809b811e014a00ec09b043a08fc005809b0526007204dc01d00161cfc04d80ff03c622ec886964101320274576926b0b3205c4bab82a7143a421408e91832b2903fe07f83f482031fdc10b40ff801603fc04d873f020604040fa4103a5420a1a07fc09b003a002c39f82a726ba11e40f7820f03cd026e8f6809b0016007439f82a702c205a409a916b02b22bdc3c3819f020603fc0e5830d01b6578c2828b5502a5072e39f8c1f090a0bc2081c00b003a224c3208aed0206256c3558457081d067e0058b33003904d6005816102d2007404d873f054e056457b88930f0e08ec18681cb026a03fc2408b55008a578c0cf4135826a002a0e5c00b0e7e0a9c87786ab01fe131415e82ec82b30074005916b02b205a60b483f4833f14140a9c1f90c72054a0b4c00b02c205a409a800b003a4d4498b873f054e4dd48a58793221610320b4c00b003a05a459981d502c219049a881710136040c022860b2a6e0d6c9a38b49124a3f820b4c01d00164d440b0931715da190404d81690a6e43bc2c884530d565384934879282d3026c29b800b003a058404d8aed0c8216440b484590ba243443754169af460054b5f4161aeae05a40b0800b003a067c278895f11a5067e0b0815980160074be8815882d35d5c0b0800b02d200720acc2a7143a056484241698e7e0a9c15e82e905da0c94265811d09a21df450e85e103950586bab800b0e7e00749a8809b0c0a178454d816902c2182c2f08b490415058600e8a9b0a6d056639f9595023a05c419382f082633b84372409b803a11e4116401da3da007203fd7d124ed0076098809b00fe1c3c0ac800b003a5bec73f816126c2205c1938abd1d9105861fa800b00fe1c3c00e8aed0e7e0a9c0f28262803b08fc00e914727690076bab8161026201fc3878605003a4c9c4f7401d80fe1c3c098860504060584120800b0e7e067c00e8025049a01e4049809504865fa2126d3832931007600e89c4833f01fc38786050402002c39f82a70822067a120c131013612ac1bc83f482c301fc04d8131001617dc14195590b2a056438781612f1239d49b5823f007e090400ec01d0042122a120d5f7201249a42ea416180fe09341fa413180fe0584387800b0e7e0a9c09886b104ee022c12042778d624d841b2947e826308fc0b08131043b1ac416d95e08263058403f93b5040604c4bf289ee826305640b0978b16aa04c414f8297276a53545b980db19c6087418c4131801601fc0b0809b0e1e17dc585827704fa142ca6a81f702b20584bc58b7300160a5c04d85f716aa1cfc76e82b7206a338c7cd81311e1239847688f4b0ed205f44079046856f05640b0978b01b509f6005873f054e09f213bc16116161b1404d807f08fa11fc13b906d011e341213bd3b502c30fd403f816104c65f444f7416180fe1c3c005873f054e0a7c0b08aed04fa079645d819f857a1b6a0b0c15900fe09dc14f816101362dcc14b858103aa036c74a819f2fe239e47b9416187ea0794005873f00fe1c3c14193c9013617dc153827d0402058400582a70e7e01fc387809b0bee079415e827d9b7242dc30441e5853e026c255800b0506556439f82a704fa2bb403f870f27920794372877b05e2476410b429f80fe209c02a427daeae093403f42778cf647e2131d2a100fd0936005873f0e1e0a0c9e4824d0c09026e8a3809a849b080415e81618e1e0a9c36d8ac5042d026e29a807f013614cc362816108fa0e84764823e813701fc0b083f480ff002c5648277049a002c13b873f04c601fc2528ac902b209f414f8aed26c2205c358832701364894b6584572ba61ba214fc581052e)) (q (ReplayFast.packedGroup 6 0xbd464081d516ce0a5c7be4437adee3a42212c437084a33ea21bd7cf1a86413c52482f519024cac1e98ad7268206ec8ce442585ea0c9a208c0451a5d0f5602987ff00ad0f4e63a83d51a0e2d6c14283d3179648a4614440f87ca0fee17a83da87cb4e5400543e38d0617e21f0c73507bf57441e743db85f2041a1eac3d307aa1cd41e743d98c0e01ca1eacd0d01b6179c32a878b1a150f4eae880451a190f466fe8cd2879f4e44083874e878b1c2c4b043c3850a2e3a1cec0bb24a50e2e6a28c83062230da000cfe920023f6c76a8f7900023d3a1c3c57723490b962819056826704cc371936902d50b5e5598b01164e4694561416b8dd6421c302413380d2109c16b85e124424a64099937b06960b9422c97f70b36500c891816b20d90ca698286e485cb109c05f845c85af52fc89395208267488494c804700d20d2c2f082d702660ca4b5397fd05ca1324b3243298b3649d2172c42724424dec2f097f707163aa216bc42724424dec2c695b0826704cc4298733001504cea3e83df2af610cc3c1412d9a6e35143508d3c80ef04b419480770256089411191e7228e3e3c16b82e4825b04ac924812d02563fd409991ed1e0d04b6095938300ee249c01a950b23da015c02a8ff31d9e3fbc7838091002e0fc409693d31e461e940919387108a12b49068ff0865301dc19495e680ef04ac01a81b51da60e1cb4b93831ffe3fec8f68f2500ae01548a38091017a005cb4a8076870f04ac1ce432982560ca41c3839da00204cc8f68f0a870f04ac8f6832902564e0c7fd96df017e3ffc01a903d017a5a540da80911da63c948f4807782464e1c25680771ff90ca6095914705ea04ac09091e705ca015c02a8093003208541108f01025a3c82172cefd025a3c72090c05700aa024400b81208087002c194939505f20f0c005939505f222ac10e93b5020e0b94399874d09d649140398a5500850ca6095800b272a1ccc3a68329006a4e0cb4b839d043a4ed4083807326a23b741c343c3a76e041a1cec39d03a90ca600582f9020e015c2638329288d0f069bf90770dc50e7e1159397251e362a1cbc703036e1bda0fad1f903ea42d21c8ce431cf638aa1bfc4690e4e15942bb84ed274a0b7c8ab88ed11de23cc436887b1136267425d85bf0062230c1c897f886cf283c1158a2a8653024c048832885d71f1442084b90842284c9ec4237ae3a3cba083c2bd020d0786159873514360784175911101423a0a083c367057e08dc17d9025020e1cd402b93ed00aa4e0ca8589270126024404a8019258a08542d38e290c561bac77940438ca2010a11bc2bf05f60d9c083873506fe00d402b93ed00aa4e0ca8589270126024404a80bb0c5a006400b821502da078431594d90dd608dc9b4920f00e60e1e08e86510cae2c5a1bfc7350c1616842c9821504f202849008cd2824f0a14093436785f646fc08341e18e2a28dca974107857a078408382fb23da00d402b93ed2706024c04880bf017612ac962832902e2149446c9587070d086e3998e2883c3041c1cb82bf006a015c9f680552706024c04880bd017e02ec00c8017043608d40b6811d03c2294c2978ebb185629ec1068a8683c3015c05f81e106fd041e9c18397020e0786a8589270dd5041e1b38397057e12ac0f0805708b2041a0f0c0730656175c0ea8a5303c23eb480b8f83111e17f40ff839f15f62d2a1cfc0730bae12545218a4d142a29145178613143d0e763998f9d273d0e5e1b382bf006a015c02a8093012202ec00b832902da0e5c1ccc6570c8a1944706439780e6175c48f8c92870f047454643819412293450a9585145d0d9e9c1836686ff175405d8d6086f74a74b9390da86cf0af43054365a87e06f40dd8c7886b31ce43a843579f7210847e0401dad4a019c4d489fd12fe25341ab831100390d5ebeb89f6808728145188a6914c500a61ab8043040200a48424357854e0b141008203005218ba1a7cad916d20d3614289e2868f3864595915b18c10cfe7f694da823b3a8475183ab0c763d0431d8ea51dd100a638785e30e8a591408e802885532b14154433da4624d3c2d7433b8a320e5a193c73928490c9634883238bc24eb2190d1f111e50c6657e85751a250c361ba837d2c890c0e07b8f1486030c442ba827d02be485a082c7430209027e153809f22f90ade15b8b7d0ada2a0a003c0071df6092478142fd969214dc5df838105b2116c81542ed812a0f4422693f085cb1d743ac8a2685b71c6434282da85c31d5cb5a42df85be4e9216dc72d0d3215dc5bf42d99886381c5878d4085774aac9d682652e5a13fc0d68d4c8573339c71142b78aca40ca157d7a922c1027e88682ec802b00541c3409d813a027c36742a9865e10da14fc01f07e90a4e5428672850f0f54014427d82be43b213bc2a918b9098e41982ee849b520c6d594348487090c2ae85631621090e6ed8569160d090682a88110645033602280cc837f01c49a641b7844e51020acc7170eae4c4c18a906f036e06fc0ac88d104b6109479d423b895a1c8a116c47d2811087e3ab860e842f1ca436942118d0e4cba107c7292455082e3a1947283f306546f541f581421afa0f9c72917bd035606a85d283df063445841e7975e52fa08ec11d2165079634896f483971a3c6ae40f990da03e20cfc0a1221105a62e884c10ba905863e9860482b3) (q (ReplayFast.packedGroup 6 0x9ec7d882291f6910861a5803b27ad0e260da82af09d6056c78f8eff01960f143d98fb723961eec3e297630f6a3ee425695ae845302b48ca40a9884e16c405282291eca172c0d0833304aa02a40ce854d1e3d02a67df805b084e01a415780a5084202a47d8800923224c347e18fb50eda2bcc7db834b20e6449c1ff8ea92dfe0e22210c4b1084201343d895c5108a14e49aa90731f6d08a602d8421009a0abc77f83c5014a064c053817f23a2072412a87ef22461f240d48f1f09725a020ccc2af1dfe00ac02d8421009a16c41e280cb033205f424d8fbf0b963d9405391a124b247443f682550fae059c8da85390452374c3a48fae89370abc77f80cb08420f14258857f0a7241cc7db8497a6aa56648e5448b895a12e424492231e3d122625884b9064a3efa241c0a524a6120c05286a309063d9485184891e3e05241de44899f6e3ef47dd83e90b620abc77f83c5031e3bbc242d14b1d7d120e7db8fbd1f7e0edc1578eff091e428c7dd83e90813102466d447fa4ba3d121dcc5df1f310e4e1f3840307721112086c18f1d1612d43f588410f8a0e4c007810c88fb33fc50042b18dc60ac49ca8439266e45da22fc0a524a50abe052921c805b483401683f1055d10268a5840888930fc43d543c582560ef605280568773104c7dd40a5817a0292059c4ad241902967d880bf1f7a029436e86eb0171029605f8fbd014a0ef47df40a5817e3ef404a808f078a0ee47db80bd016602ec01d8349240247747d88ebf1eca0e8c25684cf09863f0436e85b903263c7c02480a504b63f0c30c861f2c6a117a052c0bf1f7a105c02d80a5089257141f383eb0a7242047dd445f84b2095c7da8faf22261aec9f7445182fe1e3ca5e43c5817e3ef41d98fb8872f3d1478f81491d190c960a48f1e861b0c3c8aa8df884171ce43a695172e36133c10542b78e72589a117c5db0ece23c437d866483c30adc11783970f962b7458183250d220784323845115760c54186824d0e8e1b9413f83371056206c18f8aa8872f0c9434881e10c8e2b7458186990d2a1f54b6d8746864b2aec0f08647045e1144a4182b7061b23d441981e10c8e08bc177845085030af499b41e1845e2c0c0058733064a0a0418687d526a2177c9da81e10e9d0c96192864b0f950c9649095e10faa0c36117845115760adc5548305850a48a2129c7390f2a177c1be830d0e2a5f2c3fb9308845f574411742478e7253a444f422f808a08ba122cc67078a2c7c5d18253105241544158807048a3f9c6ba8247199e0c440ff82850d1e01c47078e77049e1bb4113822b0ee20cc470d4253999e270c5d142459746091c0fb8ccf06221d744e181ff105620a4707881b20aa233c6d68eaf048a1a0c95d83051c36057c37d8de7064a1dc2123cccf06222c7c5d1845f13860a144158829100e206c82a93971c360e5c6438d7508fa3804129868d1c1e1784123824b044e5bfc13286911bce54cc0af9522848f2e8c6678b1f08be0a144e1882b1052415440d8311100e4e5c70d839708fa3804129868d1c1e1d9c6438d7510da01ac1238b0d25760c141ad837902fa1c1424b4253900e321c6ba88a30eba3abc1298dad00d62c341ad83790bfe383a23ecccf163e2e8c14289c31056201c6438d75272e386c4149055062215a41838e9114d6379c6e5844d1c1d0c1e2ba815f060d117e5d18ccf050a270c4158807272e386c414905506221dac4f98e1d052e40e4344822704a601acbab85e12dfe47e434891cd2a66520c75c9331210a303a22bce5d2f0511560fb860a889b17841eb84810e9507962ba88eb03ca2dfa212c8af2da50f160058e1e85ef0c4409342ed8eae5342120c72f0e4e306211bc2371d6d07662bb949d274905660de85690b85001e0038e84828b14fc2bf4125804232943fe40e981fa0f1468840b995ae32040748d23038604946a0800b1a86270402280db047e4a649108bd70402478ca44857509d602e468b81451d5103a60928d411902002c6a189bf137a076402280db047e58a43218bd70cb605642b680e9278a33ea0ecc1251a82002c6a1871f1902011406d823f2c522f5c2f0831516ce1a3c1428ce92a66037c17686912aa606960f596fe824b2b5c0928d23048207646968719092a32041f694c8824b320456b81d9092a049429585250a3e292467d83d307da1a9a092c12521ee2f5a092cad704820bdc6a182c7084a29240dd8f3d0ae2113412e85cf2ab20f4c1ed8125034a2182226cad70482109452481bb067220ac0ec849519f60fb47574425884a0f4c17c932a884b0b1c25683db0ea9090661a82f71a860c4464041d999020bdc6a181d9062230d20ecc1d9149209047878c8105ee350c0ec8a490482413c69183d30ee623d4419955716cd09060ec8a49089a0bdc6a18bd7186a0a8418d8c81065610941e98455105241541209519200214ac691445585ee32046a18c3513862d9a212c1d91492113499441d983b20bdc195829705ee350c64081d917ae0c542268fe3050a2d9a0eccc810256113417b8d4316ce0a5c1428c35084a348c0e28f6f03b25892227c72b059658b445b42798bbe1cd4a979111014209e41d08cd2889b0be456442f7986a0bdc5eb844f16cd0bde17b844d1491113e640828523ea48a41158d351a760f6635d83d885ef0bdc9ca444d884a2b5c69181bd0256) (ReplayFast.packedGroup 6 0x3ee403a83af1f6d01d67e0842b0b8a029422e83e700563eec0448fb9083613ac1578eff078a101475f80a702fe4f4c3d287bf0f924e0c0b281491dde3c7c0c194bd096e01d487493ce81533f0422f80a8801f0abc77f817f001d02a605480a7090902a6070842b00563eec0448fb908360d140548fb7024602cc3f687c7055e3bfc0268061078a02940b287af04aa04bc78f80c90216059c03180a3154606b47da8f45062645020b3c0a501c210ac0158123081a1172097c1b102924d8a070c02b1f7602247dc841b068a02a47db8123016621940708395009a01847de80af07d2111c09787af02cb06340c78396825f1b4430682af1dfe00c40158fbb04aa1a6c7e184390d921b3432d80730be620ea091cfb700563eec0448fb908360abc77f85b10b8a3ef405783e9088a21943d193d309090386054802b1f7602247dc83450836210c4228867016616c42e28fbd015e0fa422240b39072213c1578eff006200ac7dd80a501c23ef4215845d07ce02cc1e340e19072213c1f493fb01670db429c85f300e61692054c0891f7200ac7dd82af1dfe12b4265970301c23c7a044c1b5055e022426391dd086a0e841a980a90952120a054c9f1266e02a426384350742006c05282af0112477429692c50b4e01ec0d68ebf167e02ca054c2af0112477401584068113131c21a85c5074227c498093370a5900ae015808902465e047e04089a2963afc0448f65055e3bfc0bf800f00560664054412381123d940c9914b1d7e0abc77f817f001e109c053802b078a029485184ad099e09ec78f87c708a21e8c2d8816708b9038e1e28049064a23e2070d0a9297902ae24483bc81130294351802a810b0554b4b402d9d7e029403e402b890a3efc1578eff078a00ac0168f65014e05fc0b2800f1f82109c0428f450a9e41cc7db848f1e7e3c7c06487771d6216c41f393f70b061cf49664085805a3d940b28fc1055e3bfc0bf800f1f7e0e240d880850f7e09b2042c7ef010900b67df82af1dfe0f14016835108be3edc24780ab20e2065412484ad1e3e02247a293cf23aa1ed2044c089065902ae016845f1f6e10bc7df82af1dfe3ef400783f102fa3d1484e8f1f05d602ac20b84b304e502261a8842f2156216c85180690046005c07180e109c6318c847402d9f7e0abc7dc802d1f6e10847de83b102dd00b67dc8fbf02463c7c25a82af1dfe123c1d6802d0111048e7df82af1dfe0f1405281a30282013c00b803b02463edc971887681133ee41a082af1dfe123c0da802b078a395472b84b5025e09a49c2808918bd09a6247802b1086211c41c888106d614542b383f321cd04be09790a926a905be7dc8fbf055e3bfc1e28fbd001e02ac0be8f45213a3c7c200816f1f8216d4134416f8a9e10c40b7909288030abc77f83c50b6209a4175cfc10a9e2962134c4b5019210540ce82eb2ff6218c43f8517089509260a083bc82cb0abc77f802b1f7e0f1405280a7032605fc2db9203001e07241f384210fde3edc422935502ca3ee20cac2af1dfe3efc052816507fe3edc24783e706a210bc855885b214601ac1e281951f82532c2a4824908c616c413497ab1ec909a60d481412ab109267e082af1dfe3efc7db848f25b22c348df8795169232f43278d9f0b6e05047b241958a720abc77f83c509b6153c78f8f45032a21520b2c351085e428c84084e108b9012e7c682491f6201ac5f680a5009503b61348d6a801f117c007407580920abc77f802b078a029403a88e302ca095453e8fb48167003c0ed8f652706052478f818f1f7a0abc77f83c523ba10047e090a30b723eec1f58eee801f3ef41578eff00560f147db91eb0f4a21143df800f076e02ca007cfbd1f6e47ac3d287bf108a0f141578eff0056003c059cfbf01da0abc77f80c901963c7c7a281492712488c0598fb8801f47ac3d287bf0156123c8e5800f0891100605582af1dfe00ac1e284c7099e3f0478f827b01921f1c3d187bd23d601d40778fb707ce123401d91da84f70abc77f83c5095a133cbd88f1e84e7016c1578eff078a0294064819d22425a0412a87c706661e8c9e98f6483070abc77f817f005610ec1e280a51e3e03240c781ef095a09ec3df80ef04e60f9c9e98eef0f4213b441a818326f20d5e7788fb884e73c7c0f7818f055e3bfc0da83c506ae3edc1f78eef0b6209ca1abc4ad1e3e0abc3d993fd02b63ee4b8096ec84e70294139427b83de0abc77f817f014e0f1405287a50fde4f4c74583e70b6209ce8ef96432ddd07be1578eff019205fc01583c523de52f20ccc3e7055e3bfc1df83ff0802059c7db8ebf0f4a1e9c3d1805b014e1f243f881ef1e8a06649c495af1e3e12b4a5e41ef855e3bfc275843b078a032c8d081ef16ea1ed478f81492d2d06661578eff033206b42a78585095a132ca5e8f1e83333ee402682af1dfe0f140528fc106ae064c24587af2d02095478f81a9224502a67dc8427014a0664b80845d1f8202a413941999f723d1421380a52e0211747e0819904e701f475f426d855e3bfc0bb80cb078a3efc8e584211f6d059e1578eff07ce10049e98ebe810b02948918427055e3bfc3ec91b5010a3ec48c8826d216102161578eff019606343ec81670a720294891827b1f860f141148fb504e602147dc8351215e4bcc2f39076810b063402e804d0846021213dc3c504de))))) (q (q (q (ReplayFast.packedGroup 6 0x13e15f816080971c3c82282010c0901060058e24806b1a44a9940338f2a4ed4905804723b500be5be802f192d00c6bb5800a805f00d40178be318820c3c0f0875d0066365c38c8031261d00d6018802f17c63104187875d03c2367c38b930e806700bc5f18c41061e1d740f08285006a00cc6ce92ff23ea0cdc3768227045620b46cd88152f165a14b754035805e2f8c620830f1b421caca9991f50d22089c11596ff1b3500ce0178be318820a844e897912bc25dac6cd8d990d2217741f14031805e2f8c34686830d1e1a246cb8d9b1a9236740198d9f25325e44910966f1b420ffc39586eb04fe00c2019c6891b3a1a3c6a486831b361a346cb802f17c61c94142803197c6310418791f5066e0c34113882902365bfc82a8da10d222eca017d5d1008a367a016c28500570c54a9940138e420902007d17f1ee90026049826f2f5d001622f82af1dfe3edc0158fbb00123ef41f480051f7e123c1db8409000a0abc2554005800a3d9405286a2801300147b2808522163efc0048429000a3d9401582af1dfe0f147db848f001e3c7c0d181412122481401a84ab24a23afc501817502fa3d12007cfbf1f6e02948928f8d090a0abc77f80c90092123c0158fbb068600c403083c5005a003c009402d80563eec1a183ef055e3bfc2478031005a07ec1b8402d855e3bfc064848f00620f1441e800f8f8203c2004c0051eca09247dc80051eca029478f8009097212d47e081d31f7d0026004802b1f763ee400787c7109e4de429c802d1f8214fc7a280051eca06840b8402d9f7200ac7dd8f1f001200b4b8180051eca069c05281d7230e171c7de83b11f7d003e0158fbb1f723c7c004834508360abc77f80c9009a01841e280a5021e4f643da97a7058e3f047a28fb5224a3e34017800f079221443c681df053a3eba007c0a500ca4844015800e805b0abc77f80c900563eec1a2841b078a02944218847109e429c1e4810f27b21ed4bd382c71f823d147da80652422003e14e9344801300ac7dd83e700123edc1f7802c80133c7c0048fbd07ce3ee40028f65014a00cc7e0819d001d00ce2e49642801f00147b281db1f7e12d41578eff00563eec1e296810f9e212c1da970280130f9c0158fbb000a3d941f583e91d7e499c7db400581121214007800922163edc0158fbb000a10740c98061055e3bfc053817f07de038c058400f9f7e0abc77f802b1f7600148858fb7001e3d1492e804a801f032c0bb853f1d124f3411c4009814a0024256835701560012004c00f1e3e0abc77f8009019611fa004c00f1e3e01047d890871f1a021c041910b1f6e00140c9802b1f760abc77f83c5014a00247d7825f04c2077c7da8fc3006646ec88e87f100ca018c2d88cd1039100260078f1f00823ec412a910b1f6e00141578eff078a019c0048fc304ce3ed40d791991f72013c24b95651f7d013e1578eff02fe1212004c02b1f76001420e82af1dfe002488e81a90b623d140bb81448083029412c825704b63ed47d78fc300ce46ea007c1ef090900160da8fc100ea00ac7dd800508363ee42098fbd00823efc1578eff001e3edc247804b0362136c8fd9071211200949c08cfd008a04a2025c2af1dfe3efc24781b500563eec1e28f1f02b6032401a81231d7d01067df82af001e0eec7db400f81521eca002c0751f8206d400280411f7a003c0708ebe808301048858fb6808301d47df83bb000b01047e1807b1f6a01d47df8fc1036a00ac7dd82af1dfe029402780050096096412f8fb11a9a4c140d681b11f1a3d140ad80cb02ee02b43d98fb70bf60d0c744836f107e1f0a056c2af1dfe3f040208fc3014a01ec7da804f000a012c12f8d4d035a3d140bb80cb03623c7c0c880751f7e06d41e28fbd001e16ec6da8ebf021a02ca002c0751f7e3f040da802b1f760abc77f8049000a013478f8fb9015a3ef40078ebf025e3edc24783e901dd02b60268fb900923c7c26d8fbf055e3bfc8f990711f6e4e0424789b0809f3f0403a81b5055e02bc05380ad1f7a3afc7d88063001206c4629404b80823f0c03d8fb5032200ac7dd8061014a1eb43f5804b225a3afa025c191055e3bfc1e2817f001e08a414d8fb08083010475f800f055e3bfc053810b1f6e01ec7da8267032201d47e081b500563eec03080a50076013c0ad91f31f7201343d787a3237a012c930404182163edc03a8fc1036a010407081648083042c7db807b1f6a099c03a8fbf1f8206d4157812f1f7201340208165a26e3ef2020c02b1f76018405280af0b760104bb0412fa3e6314a085c0751f7e00ac7dd82af1dfe0f14247810b000a048c24240ef80563eec1a182af1dfe00c41e2836b106e20f441a87c1078e03bc29c817702ea3d12091c3ef1d61042e0158fbb00c201ec7da819104ce0abc77f914b1d7e029c1f780b1af5a1eba03dc2af1dfe01d47df807b1f6e123c7e0802b1f760f1405280b11f8642649088ebf00ca0fbc75880cb1e8902c61578eff00f63edc0188fc103660294044842b25ea3ebc0da802b1f760984058921300ca018c7a28b3f1d7e23dc1f788e2816300ac7dd8faf0cc23edc1578eff1f6246f47c681df253e44bc4018ebf10ae02c41f3940680f7442c0444041808221a41c9807a81c33efc15783b7076202ce01a8fb71f7202a68f9815a80eb01d4044c00f090901d60548fc10112) (ReplayFast.packedGroup 6 0x4d3c39a85df001102ce0b580b3141203bc5178285073e287a0b5c16702d629345048a2f005a574450a416b9412059c399817102de05ac51741718e3628ec92283de82df00c45208569140105ae0188a410d06059c24a847d2b1d05a63038a4482cf196c06d8a4a82cb14941bc9775093a12aa0b0c5e115c500a61478028822b0454109402d8e5600b2090c149024104be2b7812e82b7143cb1b41558abe48ca046c6bd0119051627b821681f31c6c07c41438e5636da09cc75b12ed04be34797dc825b1a2495b4129a65614ac82785d50b9e41e43268017036204a2091d67121d648f208dc2f5276e0f6a071c2f50582575c1ed40bb853e08fa019c0e30f2a02ec1bb8032821f0a5c7f1410d903606da085cd251a8a30dc56c8c8301e3070c21b40ef985e03bc69780450be903be63d8afd16c2270c415882d1036205448b80ef15fa0a848219623277e089c6948e9d1a5503be63d810b08222b4408580ef185e0fb407840ef821630bc57e8311017201cc68e80ef05ea10dc1e982911e1e07547ba8f6f053245b2085cc2f0bea2f441f68ad1021634a439a810d1a3a4edc1e7410d95fa0c4424a91e32992070c18c8889219503c624a810b01e234a2085cafd06224e6405c40f18e860114697904f276e42fc52183d30d4e33d2077cd1d03862b42053c0a7253103a6b108c0281cb1bb4a9940e3a76a037c13c40e186f2411417140cbaaae508441540b3948607fc50440a381ca038c06580e118ae02cc051824681c7038c072cc5b0cb230b2071c0cb248a5b04ae880bb18ae03863228c2c81bb2e741f040d78a5203a2065cc2d0ca23152059c79524160d2405d92450165030e39a939081831a441e840bb84f24ed2051c7370e9e0bd461680a3016746c439b89730153177c3ca8033241600ec1ba84c32cc9028e3228c56810338941888cd6806f002c0408b5d0d8e1b1475680a9014602ec75680810d8a2d7436380a90b161d84b6c95f7006e25c2054c081103a14ac75680c30506041c9ca40819d5a162c05496d9018202cc0058733288e304c06586e108b22f040d580808197162c05496d90016511c060833f01961cccae88e28819706ac81d9744816b02d458040c18b16109c21683088103162c1458080815302a457882831d5a030405d80e4818302a431a8ead15e238245da80c1283102ce2c580b28153162c05485570aa606843858e288153162c05480b3a9b6002a054c58b086602a405980910436002a059cead0b160ccc06e8b372e5502a62c58c130015027634a81d8809f176c0f4403985225fd201bc1e7249500c60658039009e00dc01885530b121634b6591732ba61baa018d47d006100de23d92dc8063013c01b80312af652fc2e840798a32173a01dd6930c0900e603c804f006e027401c86050c161c44384803b02f648ea01cd08700721bac22c8052813b01e401b8d6d0c161ecc2e8407981665f4403c809d2bc246fc19e85c50dd5027603c80b32fa200c4207833d01ae02743724079801602ccaff804f067a01f405497d10ae200dc01886e501ae1bac0d6809d08764ed43ca835b00f20af41618b3e81af57fc8c4909a8167032c2c880312fa202cc2c791768197116489292530c1502ce3a087950bbe4ed402780b31e9a5b0406b40b3808e177c1c192dd2ad659ac09240ad8c8a0912054c03101b501e65748b2316020ea4584404f806e114c02796d917e2538477180310fb9013e01b94e108a6013c9db83fb0561013e8a5804f006e114ca708031276a102c2189176809f00dca70857108a63b8c018804f08162c341e6834b26d64bc42188601008e02b426e9419213645dc13f96552c6a036c8bf82c3123e0b5a027c45322661baa025c22b05ed00de02580370b923074b5286ea806f00dc77b91248097172c375917321a100de01b8605276e1c241ef40378096055402793b501320914005804b039a06d401880370b9a52bc0648079086a02ca03cc39d1a8d00de02581cd276a00c422985c900f2440401b907720fa02a201bc03108a60264a9b804b0b92013c9da8245001600dc0a182f309ce0cac11b8dcf1baa582c88b40378096073c0299253006e4b42064c12d1a8a320c2d58c36809f0264005804b276a45fc17992d50272013a05bc7272a6502ceb3b85a901530d543044079a97e449c2f18608809748fc02596970dd1012e9da800b006237dc04e81d08063012ca0c80310096178422996b121a100c605985e1009600c489980b70c120df403c40318166012c22985e12d620a54025845308160f5ca708b0d2f6e02a4aff86ab006102a602583750bc2114cbdb80a88167506402540a9810e02a2058c49519d62da456c8c8300e20a14715834e80974a6402589ca815f293cba08a068097012c37297b70dd6116435785e10b36180c09997f729822a8c438404ba53202bc0999219040651f42f086032d3e5edcbfb934f1ad6012c1ee96d919f21b8a057c5e10cf24c1494c40ad8b0e1742055c28522e102a62e88169192a1752053c3292dfd02965a38bad06222d4a044ccd91c16070c5934087855641b47fc40858bce30ca041c4f90aee274a03dc7290aee11a427687570e3652dc89882e111ba2dfc4728191015e21f420c8267201612f203ac3212a31019ea4c8079294e0772032c22b045d018e885816a803b002cbdb97c50039)) (q (ReplayFast.packedGroup 6 0x7049438049001a057417f817903f202cc942846708e60efc1e5855b10ae26443db400d8aee15a403d8687088216c4256872907ce020c04e869d0d3e1d5c026821111ca083c87384f9063a231c89e88dd10be0704943876b0da21a6427a87e7009201b473b887909da13ac09c800d250a0ff40c483bf06b6408c1a180e7201612fc06083cb08ce497442b84a70ab6273c3db400d8aee15a403d8687088216c4256872907ce020c04e869d0d3e1d5c026821111ca083c87384f9063a231c89e88dd10be0704943876b0da21a6427a87e7009201b473b8879062222fc0378071038e003405480ab016612bc060925d20f63d52060d07b1e6502ce25f80d90f2102ae3ab8577042213d434f86990e521c1415184bf20460cd445a40a988ea0a94068406d80da01c40bc8f5924ba3cdc006c19b223e200400680cf04620c2a036c3e7280e3b6a024c3e7095a4c6427f80490b5a10c421a806d02f20ff41ad9023280e3b62036c06d015249747ab89991ea502a679a89991e6101b625a911f2d063d4a024c3e7035a06c40368f110092402c88f8189001a033c038925a80db05dc0bc81f91dbe28e474b404d80f60f9c3438441013a1a7c34e85b1095a1ca42bb856901061b443b580a90b4a4c6429c806d037a07040dc804d04e216b473381ad03620c6c72081f91c75013621884351cd639a4030804d068a30ea036c4ad0ed616c405485a50a7201ec1f386d126321bc43438441013a1a7c34e86990e5215dc2b480830b82393444b8899112a58ac26c87e1109a21ec82a8431086a04ac94390e527b639ac734831d009a0d141e5885110ae21143e487b7072a01b427a911b097902a603d83e7088216c42bb86d108b639b204ec6d10ad215dc394876b095a16c49d28b7f11e6226c2e0809d1ce239b421680bf08c1027698c84ff1cde10e42d681ad1c8205dc0bc8e35147238ba041c6d10ed6196c34a8b7f01064c645db8e6e810739c43658e6c80f702a406285690aee1ca43ab80830e321a1405388e516fe083c44b83110d2a026c03d8cd514665e945e1407b8ad202a404186850e32083c2bb872911ca0c445bf86950eae029c44b809b133e01ec64e40838152020c2b480ef088613d404e81f306223312054c0a9015615a42bb8729095a030405985e7011a1cd407f87190d0a03c45bf40ff815203040598735015602342f384ad010615a4077844309ea0764078c69127ea19d433983a1271902ce059808301e223b47488cc30e321a1409c8cb281e302cc04185690eae2214053916f1bc1030605480ab01061b443b584ad0b620f5c06080ff0e1e4aac27f80dda1164fc2060c3d70bce023439a82bb0e2611ec1c28463151e354a054c0ab0166020c06285690ed612b42d882450bce02a41eb96db05761a44385871308f60e14a21843b03b102a606285690aee1ca43b580c1112e23b48728b2b0e321a1409c80a91a31030606285690eae2214053916f1bc902ce041856905b618f4077408381560304188831b018a1b442b48577095a020c221863d09ea02740ec85bd112e22148b78691016632e41918cd481671a4405989a1199632d41298bc281670c8c1e88cb2810702ac0608311018a15dc394876b095a16c404188ed1fd61dbc54a8691021631fc1e88c7c810722148b780ab01820c4406285690aee1ca406e80b3013606f4041889520aa1dbc3488c77064631fa06ec311063617cc3b585b1021631dc4c385d704a65e9463e8c730d320dfa060c5690aee1d5c3b988ed11e6226c04d80c12dae07cc2218009130631cc5a586891d5d03063b988f5106623b418384eb09da13d4a778c77168631ca055c0c101e202aa060c56901e23224638813d0e32110c27a82e0815703742b484ad015631c422184f5013a07640608c8c81bb03142b486d10b6233ac16c84f503e60c4464840c58eae0512055c729015603146728699298e31c2062c0ab0ad2110c31e84f503e60c4464540ab95ca18f456340a9888613d42de40a78e324542019c033014e002432280dd144900ce01980ab145100ce00480c5144600c405380a9095a19141238033144902a60628a23014e24045108737001219148d895d101522892062c651001102ae32b8008814f28ac0558a2301b6031451480a70d52190c51240c58caa28aa055c64f145501b603681c1030d00260b48a2f02ce292c0048a47018a03bc2f080b3017200c4482800b01324214526847d141213f438f80aa82d3059c5258009148e02cc05c801f0c8629120b3ca2f0012291c05980b9018a03bcbc88a4d2ba22854504802d0d22029a062c0b301720024523807f0c722912059c0b30caa292a059ca09145e0a443688009148e1a2414b8a1f2ba228545bc9229061e20ac522881b2e7a0f640ae8a1f145e28541878381065615c47f1845707f614ec2a48a3e8013059c00480b90cfa282414480b3018a2854517802d149a4e5408d83fb248a28ec0f0871b2f0a287a059c00901721a540598073149903160b38009017218fcbe48a448167002405c81670d221a5434981691499012e341804a801302cc3488167120a2824341816b00e603bc52687190d42291439a86e50dc609fc0628a2f1ad648c49a7920904d6545c004971b1d061c3c9db8b9d041607841768a1482d702cc3488167120a5dac37186e5149a1a845228d6b2462) (q (ReplayFast.packedGroup 6 0xa14030806914ae36ec2af866714bd01ce0348a5700be28d4019800b14f2283c4e1882b06221d5c5f381ff0d1a18e42af807280d3017c51a8033001629e450789c310560c44503806914da1c640ff868d0c723e04039c04b024e091452f8a75044e179c132406980be283c51a8033001629e448788cf06f207dc10182012b36012c0ee80f700d229d202fca350066002c53c8a0f138620ac1428311149e1a3c02f8a6d140e02bc2b78e7701961bb411383672a660cc453a40678e3647f2030ca7914b61ca451a803306224694a9985711b5227d202fca0f03fe002c53c8a4f0e32281c51a805d8eae0d3202dd12507a9016602c804500ba016c005898080b7016c409805900ce017c030872500e50186005896880bb018403c805d00be019c02c871f287a1a4402d882b22ce09fc36b86e512c901e602f806700b21c7c02d881300e75bac11191f480c3018441087e700ce01cc0519271123101ce02d805900ce254447694831056193c4ba80312c121b5c4bd406180b6019c4a888ed290620ac0308073123253fcb0480a30dae00c4067405b8152206c039880700ce016c03c934d127901e6005881b00ce017402f92bb00f203fc4a7407380ce017402f80728153201c033805900b6017c04c81f7001601e4b2e893c80f3206c403806700ba016c02f92bb2cba253a039c97500164aec4f5406780b219644c240618c9e016602e806100b603c407d893f00b2240c060898b001626ac3ab8067134604ac09681d5132e15a40de81870fca1f7c3f488ad21a61da406292c71c9638fc713899f13260f5c2a8803c80cf019c07380fb0182262c02c890301e201e4094880d10be226c325899b130a01cc05989971312149496b406781f603044c580f100f20174030805b00be019c4cb8525025a268c0948805101a229c3f381890ac615bc4c980ab131227b423d8ea907ee5dd411680a9133d04b603c80fb0182262c2928031237e04b2033c0fb00b2240c078805d00b615a40c487e30fa2019c4c2412b81f603044c5893f0d061a34347899f133605844c4412981f624fc02d805f0d124a22060c0fb130a03ec078805d00b6016448180eb0ada06243ef87e310de01e403090d324da264c9a0898f2642265c3e8806680b303ec095895500ba002c4d580590fbe44f445e896c80b303c407d805d00b604dc4cb805901ce03f40c4856d1315016607d812b12aa01e417c904d0e6a0164106870d001626ac02d82c506560304a0d8ec1235604a209bc0fb001626ac03c82f90256255402f896d01825d6441188f50ee64ca44c7412d80b218e44cd412ba00e01e207dc0f100f2017402f80fb0016253c09681371276413c0958946826f03ec03c812d05f203c409b81b5038604a44a3413781f6017440c893c825b03ec005894f01e201e402e805b11fa06ec096893b269620ac3f09271030e06044a385630ada039c4a28949128104b607880fb11fa06ec03c805d00b60bd40968947064e0d64995894109d6250c2b680eb08d2124c86e8186825b03ec078800b129e017402f812ba4e21f7c89e92bb127903ee078805d00b6017c14280fb025a093c3b381870fce20c48b440fb850a03ec078807900be06d40e181bb027a04ac8fa80a2825701e407d812b036a03c40e181bb027a07fc142805b00be04dc484800b0062244448683150d12032a09bc079036a04da09ec95d11fe04de17c812882570a14078805b00be092c09681bb025504b6405882f22d104ae078828500b6017c125880d0fce49c4405882f01f601e4005812b05f2244417788fe825704b409588fe825b002c405882f100a44f402f904305de2602095c9bb12b903fe02e805f050a07fc4f5897525761e7c8b340f1923a244c02d805f001624e414280fb122a0c540788767019503eeae8807881e324740058939122603c4491871b050a016c02f82ef05da20ac341868d100e24c4496824b03ee4a62078c0fb01e224a448e807900b601b429481d511f607148a58eaa81f701e448e8913050a46fc87b8059122a48a448c40f1923a244c142807900be149487b891523ea246206cc7191ca1034638c944e819f017402f897b2576268a059c06100b615bc94140799296269c03c89f900b6017c09680b3100901e649a89a700f2279493887df016744f40594079934e01e44ef803713f600c44f4805f129625f40ff868d05ed01e603c888d104602ce059897c80f324d42b1805d00c249b42a2854713aa15c4233847113b2146403c82d104ba3bdca7181d08167269c02e805f257602ca062c06100be1a0c33486ef0ed1030618a831b12d902ce00589fa8157264c4d58037132d000e1c680028153541c1eb977a813b2ba464881c31acd003e195800e80d301a414340839a1e188a03dd60304763752039c50f08860562033c1bd026d01366e283471bc900fe116803f06f203ec4f6806680873964837400b80164e4c021404981720a24ad24043809a020c024807b00e647b4021839881075f3c005407b843a002c9cf83e505ea0be41bd804924922bbc375406f80de08841128f6280df3d741118f5a80db0bd417c851b020d01365568049857a0f92006c5690aee1ca43b58757095a16c4368807b07ce1a1c2208083013a1a6434e869f009a084409c88e51cee231c46e820f21ce13e427a831d062221e489e87e710be) (ReplayFast.packedGroup 6 0x4c434880012f1a0084005824500b2018c3228d4480c70004010803100c62e6c5458b3b2e3e53fa031c02100160a148bf80b680b34a640108001178a083415e80048027008406d82450026191464140138042000400580db048a004cbc6832b22fe01640318c6f18320c145d640598d22184437186e501da0162031c771016e23bc142881501a62d1a007c0010016075417d800e8043008403196970dd5018e9c8870900c6180a007c083001d01be2ba80a280bb0914074820d178a070c54f405b80b6370c32883d280b72b246558b8700b600c46e4828d0d12017414b904f17de32ac00582f901ae373472c8d8315fe15b4176405d8caa091202dc05b048a19641e9405b970e2bfc02d900717dd016e6558dbd038645a4414905510560a1400580d71b9a360c3ab939b0e3635fc2b58b151ab209346e34059806235cc42d83c1073647e406f814722ed011663980250cae327a014c5df034a18a2013c2a1089d00960128c9b0c8a31ca012c98d004a31cc01386511931009e1f093370bbe4ed4100803b05660312012c0011942007c06d4021a10e4954305401daa12494200dc05923c100464e180a28003004400d801d000202e432580ef0402080c02297d100121254153802105ea58a45b48ad9254603143449045004a0f4a010c0010036007405c864b01de004414b8049008a5f440fb8009092a00a472c83d30042227cb148b6915b20d3c2ef868919d62b8c012c6a719f9008600e8001017218fc0228c832f9231f200ec04500020044004801b003a00840128365001657444e38c831a8a2b645b48d2522d220ac418889b004d0096a0c923f0049009e00d80010022002424a856901362f9c1e984e901dd0096153800b252e5d4ca7082bd07ae19acb47815306790086ae8801b03ee00040088009001653540228c8315b202c40dd923f0049007600095d1003607dc00880090016007401881d506ca0084a6a8045004b320c6a28ad919d62da46ec805c804300040088009003a00c41b281d50036080410195d1092a037cbe8804501c2320c5b48d3d1a4a14dc5a481e10d06393cacf401daba2006c0fb800101de193c005809e8037574400080110012002c010801b052e012400e805b27f2595403780cd071601da00ec0010022002400582d3008a320c56c838b03764fe47b8401b8002002c012800100220024005804519062b6412281bb019218e494c80ee802300443ff97ef01e6401c00d80990c0a007493b401b8036401c1fa401b80020044803801b001600969da810501de0334647809e80370094b144011802201cc00d80270036004403980012c51006e00880730002002c00d96b307a601141fa80310215006e008807303ee0004005807f014100460fb80010016004400d808f03c601e4ae88d710143011404fcc831a8a34f45b4804b186d01e6ae88078811f0bcc153813480f3006c013c297000202e41798495054e002c0248e592fa2011411f8c8307162da495189ef022a2ec497f401b80220bcc0a4809e80231d0c39c80012c5203040b1400180020bd4179801b0022002c8a5805b018249248a3805527f247b404980910032005c19794d902da08d4066811d15662a2c5748b2715860c4433782851d9d000601082a700b603048a380af0116009c000800b2caa0b9c0a485d4804f0a9c0059655056d0006005805b0042451c04587cd09fe024c15380af0182421c8a5801b0022009c85a965505ce307c254925d0292510c00040278276054407e967318710086153800b25aa016c06091ed015e04ec0a880912caa0da407985d521ee0334154816d25ca510c66e88de80370a9c00d9383004e01e43ff97ef06d204fc8ff90f70e86008203cd3830036009c08b82f30016016c0a4813b0116024c1978621183e1292013c01b2706044c08b811905e60a9c005914b00b6442c92a8141029204ec04780932fde42d4197808b24ba0adc0008ca3167e17541724025a76a08fa00dc01b2705008694a83f48037002c00d82f305ce00843a187390e12442c92a808b0dd631a2010d17d0016006eb2a805a802300441a49411054e002c9c1805b01ea59540b9401180220d5400d82a70042009c317802506a631341d3809500b5004605e800b0022067c1d084c3074601e406082f5054e4a8c30f968f0141004603c82f300224fb2050c6e7047d0046a0882a7017a133c26182f101960e8c0508010817b030403c82f505e6451c9fc805b017a47b456484ab0dd653642ea80cd05f9032e15384cf099a1874bcb40c58ffa177c10240c1817e016a03cd4110016016c04a83a30742595415392e500f20ba2059d793048902beaf9908281530a241488b4c80db346c03686591be901b60578b9300da02a2057c6451bd1017e34481c32f66017a054c00b015237ca055c1d51edd02a600586571a3501b639a800b19764cdc9c8807f237e046c0368a612a5237bc6ef81e11b2a1a0cad440439cb6010a03cc4d70cd901ce39c875280d30a5c7214061964a2c8c34a8b2680bf20ac9ea40338066002c53c8a3506221d5c50789c3050a20ac40d88a900d2295c38d807314da017c53a868306ce5a6c83787031b764e740188a7680bf01cc536806914ae1c6c02f8a35141e0a14019800b14f20c443ab806100f23604018844d14ce281c1808a5e80f3002c02f8a35141e)))) (q (q (ReplayFast.packedGroup 6 0x27e240972d255605742b895128137332418886ed0de62bdc872944108f215c40f692ab1a9d019e41490551056206c4198cc906221d5c2d8868f0ace019c42c8da70dda1bcc87296ab0ae2220c0f64021804201fc6544021804202660248cae812f19fc42c408f806e00a2010c021005632b201ac8a1006901e6000810680db1a4434c80b280b310fc004404386c20022014c0290092002402186511bc9010e03c82f900b200a40218d8d266e18e46c740438012194403c82f900b200a45828cb1135e010c0e189bb1bad010e005806d196200045fb83150e364c4c9a5882b105a20a440d881520aa520c6259759245e010c6f0407f8ca2002203cc05900020024014800b00da19445828bf7196229746c683150376142407594e70671016600480292fa219443228de100b24cda02fd14723da4e0c567405981ae000408395d7056a0c0a014c05f00520164015879a80b300a4000800900be195c14b800b00da1d5c5c78bfb196e0f0c02c8315261e01a61958e5c8053012402f80090052195c6f8402980be00a4015824302ca4d9a015c657001100a602f80090052195c65b402980be0a5c0008049001601b43ab80290056052c0348d931cb2260c17d402b80020024005806d005601e45c78b7b27320de43ca8b8a80f3002c036865717f63644ac288b314de149430a402b8002002c015806c8053002c0368001005200ae18a91788053002c03687570092017c000871b00d201e45c78b3101524e64605872b00562e2c5c686910e6a00a203cc00b00da1d5c02f80010e364c3caab92ff171a20ac5fd881b005a1a44b7f82272eb2313a034cb911be2545497f405f8092002c0368757004200c45c88b091bba5434004800117fa545465c872b2b0a0bbc91a857b2abe20ac41688311066205444d805f00d2364c38d8b151bda007c0564069859e4ec202fc8070fc22e441428d5f11c201c46bf806702b6321c0c586f303fa317c166405983962e3a024c6590011010e11386910cba5e4c6f1403b81d6369a01ac1eb2f25004e31e8653048900365e68dae8013004c047800d00160004004852b01ae0be43a8871d0e6a34e463e8ad317a633dc2b683150e36087c01d8b6300421a340774009801a004c01a932b07a60024000800b011e0f8469c8c7d18622b4c5e981bb024500ee000800b0656175c024810e806b004c1fd8013276e0036000803b008600d400680ef03fe2d2a021c00b0656175c0098fa505f200240ea83651ebd00ee04f82810025003601a8c79156e2ef44c3800b190a027c00980210bbe00ec05c8c1b001a18cc1e98c770902025c85e4035801600d4693809f0026125456d81c3008603bc010829701722dac024805f1c86396417c81d48087070c2b480130e6a125438c8043017201fc9c88b6b00f20282021d3a11066034201ac06900861cac18a8035013e016405c829122b253b4015882b1a421a4440d9793044e5d64051405980260f8402c89e7105600241b2934a80d3010c005809b0012071418a809f067220a482a803510563cf42bb83d300b202e4ac694830d22075403485e724be029c04c83d72009029e18a833910524154a418691105a205441584952252029c3798e4901de42ec398947d040e554a034c0b9038a2b545b2856926260a340344059802612540108b9d2196016204dc09f0186004a021c09b01722cb414680350016004c14b80ab01ae0be40f085d7008502ae04d829701722cb41468bcf006a00240e29573105602ac04f89b30026125442c8be70e3603bc5e480e32769026e5e780350026027c39a8495004203bc38c8b2d07c24e4404d80a1ab3e002201ac09f002600d405080b9004201fc077867f17a902863448b2c806b027c0098735062a1cac05083ed09f6012401a80288143004c010807f103d027e005808f1a722f4c68f809f01de31f418a8719011e12545b1868d29922b4a04fc00b011e34e468f809f07a615dc5e98c7d23c62b4a04fc013248a002c0478d3917a631f418a8013004202e424a81e119ee1c6c97f8b62813749140f04099ac2215a470a408f802618e407780210c7e02e203ac74d0eaa1cdc1fd401380ea004c06d40799a7e1a0c5b54013802601e2043d1a729bd004e03a86550172000400f801280f300042fa407596d2002c0008d4519062f64142802d05de1a44415881b186e17d48fa831f044e5bfc69e407382aa546c6c340638eb65c3a02cc1e110b1011e00581ff1c31003e02c871b276a07dc018800f278a018c5c1804b1889003e9da82010e361e5402385df058e00c40078383005e2e0c09295850aee3622007c031001e1dac16380fd00e601d403c832b02663a4c2b8958480f3557cac24075ad824ed43ca80470bbe1d0423c87152fa25932039cb9b1516478c2ba857717223e445c440598f2a4ed4023835b00620804039805903c24f146b140738bbe54dc9e280df00c61a0c5cd894d16d221245c18087084a01d45c88b890e825f2a031c0df0ed62ea44fb9585138a021c1dc82b880b31d5c02c875700622e6ca648a8a80b3098c3b4401380260b5402c401380b2004c2f0859b02621a440318073005a190c32c8b6280e70004005954b0062190c5e98a99166a2ffc286818480c7002c02c80010062018c3218ba480c7552c14286431a72380c590850d2985016600985e10b36) (q (ReplayFast.packedGroup 6 0x2c04480010012026404b800307ae036c27f80dd07ae0464044963b02f2052402e8026812f062c0a3800b01121d5c04180e911da23cc8f88045130600ec38c809681d3046c04440db9192051c00483d725563cb474984870d2254b4022852d05be07641d590308043051c2b8816f0aee3e840104025805605fc00580890eae020c000800901b602fc07480c50232062c39580ff004a1c6c757876911ba23b441191f1004204442b8816f0a9205740bc973d02910446005811081ff000400580890106036c05f80e901fa03fc08ec16f0aee3e4401040ff8016000406d8089010602fc074898301fa002404e843d01fe23b408dc1190e5604460bc90e481ff031405f809d00e2062c044875701062134bd9812f07f20d6c962814d02de04442d295811c6103a63ab81c3050a02cc9cd82ef0aee15d42d9882b016e00a442c871b21c602c206dc00b01121d5c04180f5028e04cc395831502160bbc142882b105a201c7578815005e260c0b0809d10b2321c37981f705964ed407440bf825a070c082401b8012006c07a81472b0a042a00dc50101b6006c08c96d7038643d200dc501091a078439588b7121624bc47688f302b206340de817710da47c424980bf0e0a11bc2368363089e1e5c104801a81b702cc0629585025902fe280848d03c242e49f3849109321be4382892f02ee44643cb80b280a70e3c0044005800a46fc4939336800b5a5c00496750002442c05f8053224a006410c82f9000a3e9c11083af1f51036621e80088173002c07180f329920302001c00300560492024c32b1fc5000e07f812b000613ac0248129001602e400081232b0a2d5c08f4049800613ac09580ff009204a400580b9027a036408e80090002143c091803323c6391c0b84003825604a407f8003027a15bc06c811d0386049a06cc56f0252002c0b580310076036440781be8007036c0248183252606d4001811b282611dc4734183830604aa06dc12b01b6060e0d1811f823a04a400580b923c605c408f819a824f0024094800b017210f4a3783150345036e095812901fe0124005816b0062149c28c803b0066046c0dd8003027a30f4ad14003806200ec38c8009030604ac36881290092002c05c816b07ce000c01480db1112068a001c7290ac6018c2be88c7293e21e45bf90d3062e000a024c0490052049c0b480db030600c408e8129001602e409581c3086e046c0d1811f801602e409491e30ae2152406d815d023d049e07f81270e36065406d800b02d604a442c882b138602e2024c00b017214e4024817101fe04a400580b92b0a068e0008122809301240c181a1806205a2024c12901fe049c2af871b001602e40b588591056270c06d400d8092003201dc049007501b6024806c801f0124007405d80920172023c049008d067e0248d5080c301240304033809200ca03dc04900f50276024809c8103012404040e9809203a205ac0490169020e02480828083012402040a580920292044c0490111067602482448337012415c4111809204420ccc0492fe104260248108832b012467941938092540a0c8c049169d063e0248bcc83170124a82418980922ec20c3c049194d06160248cde83070124af1418180925dfa0a5c049029505fe024944482fb012481a417b80925c420bcc04922fd05d6024963282e70124aec4171809251820b7c0492c5d05ae024957c82d301246bb4167809254da0b2c0492a1d058e024950c82c301246b1415b809224da0acc049134905560248dd082a701245f941498092308a0a3c049198105160248cd6828301245f0413f8092356a09ec0491af104ee0248c90826f01246bd41358092359a099c049162504c60248b24825b0124545412b80922c8a094c04919a9049e0248dae824b012471041238092305208ec0491c09046e0248dce823301245e2411780922faa08ac0491705044e0248baa821701245cd410580922d4a07fc049175103ee0248bac81ef012470340f58092300a079c04919b103c60248e2481df01246be40ed809231ba073c0491ba9038e0248e0a81c3012460c40df809236ca06dc04918d5035e0248c3e81a701245a340d1809231b2067c049177503360248c448197012459d40c98092305a062c0491585030e0248ab28183012459340bd80922e2205cc0491c4502de0248b008167012454f40b180922be2057c0491b6102b623d802881573e8401440a9a58a00a2053c3a5214658ea050c5530051027ea018028800711c457a90f90006546a04dc35d0011019e2778008809b4594b9e403b99922c640058e19007637ec5cf806718c100ee5cf803b0016026c01485631c32318402689c302be148451e882b1b4e2bdc4428f8108d6150c6538b572e2100ee005809b005200cc0dd80a118c22cac04f803b21e50286005809b1c3237ec0f691e30141027e005809b0052158c6308b2b009a56cc879409b9c32318459580a71b8a1ca458c875701362e7c4158285234a54cc2b88691013e11ec6d38eaf2e223cb4af1409f813620ac40d855502ba027a053cc611c322e7c0338dfb2c8e057404d882b1036027e45e80a08137270c5cf406799920c442d882852aae0e1c41588291b8a206c82a80671ade026c04f8ee71631027e66483112aae019c6b7882920aa20ac40d8285070e3714af1809f00525b4c050c0011811) (ReplayFast.packedGroup 6 0x278a00ec2c702ea0524082922f063e5d640ce958b0005005600a800b032205ec0b38031003a1a3c07d80d3004202f4069810b0bc2041405f808f028600dcb3580ca804300c4039810a803b005400580ef02ce05ec0c880310002050409d809d0286035a00ac015010201bc005801d007619fc001868d0ece1d7c08a80fb1092042c02180332c7606742ec8727006a410405e80fb0e4e00040528021019500d6150803480670efc443803e802b0204037801d007619fc001868d002a114c08a85ed15be0efc01f809709d60134949803302021b8a04bc03b00861a3486a815f0259020600e803b0d1a034a039c105017e10da037c01d030d00861508763041a48bc22788130ae214f4055401d804200c4005801d0002020400f8073033a01bc0a38149018a03cc319811880df05e403780c101120384b3180ec80df023caab882b00de221407a8117016609f4067406f850a5614914806e811f0454069810b060204b2040c00b02f200c4001868301a6041408580fb019602fc39582a1001e041c82c40738bc2008a010c01d01aa002c039802102d101ce068813102be01040a280d10226270c415881b117a025a010c5e1007e02ac8fc8c25052607c4088401d803a000c341802100cf002c00080cb022a02f408580fb020a02fc77a40358002032a010c1a1003b03543b385e1006a02bc0aa8469003a02040338609001602842be80730d22508c47688850a820efc010407381aa00d40578155003a020400580a10afa17843b38673077e01cc06a8035015e055400e8081001602842be8729111623cc87280d500a5019e06a8035015e055400e80810ece0d6c03393a310d6434c04783bf29420102047c76701aa00d40aa835b015e019c9d1886b20aa007404092cf0d22508c02040818ece023c01f809901424b3c033835b0e521a449d1886b20aa1dc4029c08101a1007606a803502aa02bc07b8053007e4b3c348809906b600740204099807e4b3c2f0867904ea42d4304405381aa00d4a8080af0bc21d9c029835b0c05014e07b81550ae64e8c4358099021100d6018852d2886002c2f680a70002007c0bc8035065606747e3901b041a014c0a94023806e008a06ac6d1001602840a58689020a19f40018001019654ac036822723ea035208fd4171cbd046e3ac8e2d2b02000a041c1d501063de2088c0372179013e001816b009d017e92280012fd60bec02f410f811245a206ec71b01b904260ce872d00a64332083c20d033903fe17780c881d31a640ce40dd8abe419a04cd0d320aa179c07b815501320efc33990fd0d224e9407840d581a61a2406840a181f61a24078409981ee40fc0aa408d81de030403880fa810f070c713407f815a1292032c05100563032014c16501c615cc0734023807e309401480a100465cea030c757118e434c0f288eb0e4e0efcb1d819c80bb02b4050400987660022028c645001101362848008809713d400440298ab200a201fc3d7005100de2408028803b13b400e4035806a2e5a010d66f03e900762b282de802700040bc400d8026007401b856f027e0084084800d00ba3acc0008033028224cc025403780260174084801d001a008405b8eb30066000405989330185004ea6c800d0026008429380650052197c23d8037269227b4bbe804d055a100c1ff80d5065605e40a7805112a60084006852700ca00a49a4800900a24a4c030803f007619240984065804200342938061007e00ec00485630c920372030c013011a00740068021001653642938eb300c2021c9494061801a00844c18eb30052158c11e8130809b149c1b9401d801a008416e801d282600a42b180c1009a00ec28c8013018601fc04c8003018a04b4188806500c25fac47340998e8211e42f38e1080ff0034010801d282600a42b1815b0a3208b4009874108f209dcab0401d809a00340108519003a0422026c00d0042107c28c837906ee13840844013809a00841fa803100fe004c004404d80160034004819d0042013419d809881bb2d7c09840db833a18dc004404d8012067402680998c6e00ea026c00d00421d9c3b28031009a260c068813102aa03c40198139005224cc04bc001019101fe098856f026d01760108109006e03042b780ee8097035c2b780c2801b0084025803b006205f4006807f00ba15b408a8001008a00b408b405d8042012c01d803102fa003403f812d0002031401680b280970174001804b03fe04b42b6811480bb025c325805c812f05f40c483d72ea60082025c07f012e15b406680450096045204bc0c3025a012c062407f8042062401b80df0ada030202ec0af0ada04c2006c021031200dc348832300c215b4006404d8002008419d86d10016260c083832b029605e40874021804e058c0b081e106f208cc001847b25da00843b393c50326186c0ce83bf222e0c440c5402780fe00ea010c00b01c615a4060401b8012051c00d8003004e194401d401b828e000408c80c50016022402680bf0d1e0274010801a809b051c062800b01121d5c004802500761c6402685b90042017404e404d804a00ec38c8147018a002c04487570012013404e843d00bb0d7c9a980be809b051c005808900020464062801b803600a43198148804f009434180be8037002c044800102321cac04180272fd601140bc814921ca006c02640278316))) (q (ReplayFast.packedGroup 5 0x8e0178191052e052c005800d00020514064831505da3974715911300f900860118021052e052c0138059006611544f14033823e38aa017c00b005603c2011c2970296002c011802680430a5c0a5800b004e003c1bc802100471d5c046811a80430084013800f06f20644006800110b200ac4158145008203fc0894021852e052c0058001002601a200fc0fb025a041408591e301950076007805f0a6a020a00ac113026e01c40984011821615dc05e400f802a003c0068011015e051438d8199001601043ab805320dd004600f800d002a0044022800b01be0a44066801d0072459c34886f315ee20ac08696fe8023003400a871b0022031400580228023003400a80210e36002c0798149000205e400881188043002c00a81811d5e20ac000817922b1007e0058003004203cc00f871b002a1a5400681492f2a01ba011c0c10072030a010c015003e000c3ac871b001a004c605401f801e000c06f818f003b01140068015019a05cc14880e500710046395801101d2255a008c72b0eba231c4ab913d0d221a54bac80850005003e0078031004d003e00e800b002a0784008816b001e0454085871b10b220ac00580fb006e034a007c00b003a00440b5801f03c20054019871b15ee003c0008116801f002c0168315001e061200fc1e1002a037c38d88591056043a008c1e1003a00840058015002203ec06f871b050a007cb1d8e9d007e089c3ad905f03ee4ed4023401f80220074010819d0086002c06f871b01f6078400a802f0182505441580f900c60d6c04c401183c2007400a8011022a008c37686f315ee0004012801f022e067418a869680471d5c00a8173261d00463ab81e1003a008400a871b10b220ac011963b0bce00fc03080110215008e3ab81e1002a008438d88c721a60674393804d021600d401d85e100ce079401140358be600d2026c19d0eae078400a871b10b220ac00e802f008718e401d4035800202ea017c02522d1007600a8045005e00ec01881e1001603cc3ab801c805f002c0828021002a07fc0a48035000600bc115806b001a000ca1d804f077e573201ac045004200540a4800b01e61d5c06280db2c760efc01f815f01b900be08281ff008a00540a4822b04a2202444e8043260500860138021002a00c40268115008a02c40cf802f050a00d40e1839108ca48c4a1b8e26809b008400a804d0eae003400ec71b0ed2208c42c8813003a01be0008118809b1d5c018800d0e362164415803501a6042c01bd4ef025900d63ab800d0067216441589c322d2030c0e180a28043002c07d80c1001603bc06f871b01e60a1400a818101da3b9c0718031008e) (q (ReplayFast.packedGroup 4 0x3bc07380c101c60364142804b188d00360088021001e007407e8015004e000c018800b00be1d5c00685710052017405680a900fe0efc01e835b02ae004c099813500e2065c34780251c4d004e00980110042007400780fd00be009c001803100160034014807f02ae02a41ad8015015a00f43ab8577027e02d405b80d9010e3042009c00d001e007407e8027000600c4011400d8016004c0088027000600c4005800f00be000403d90e511ea23cc419889b001a555c00d400d804e000c018800d001e017c19c8147119216fa008c027000600c4005800f0002017c07d8011003d0086005801300020cac0108fe3002a00ac142813a8057002c0078027003a03f400980010656398c0c080030062003402f807b0d1e02e498788e5004704740a34021801e009c000800b0656004c00a80030062017c918934f286e16b47ba9003004a022404e868f0021007601380030062003c000805f05f613f400e4015804e000c018800f00be260c29a8a6e8007002c00780270002052c14b800313060bec00980488007000c0158112800700bc0c882970296002c006800f0002017c00a813b027e050409b95852c0a0c5401682ed0ae215f40018e5d013e454c0364015804200ac00a4021805e064414b814b001a00040118059004200cc06282ed0165) (ReplayFast.packedGroup 3 0x300020014004400180060be402a801700ae02440b68093003201e402f924927064fe48d7914722960004005832b29b208d4003891f1d8e27fc53f8a8100ee026c7bf4007818e1ab45468a2d01d6001a004d14b0002002c1958009228e47b402a805727f2492400c80170126024410a816d1a12040a004c003001a0024386874e8013000c99489bb0002002c162808b224a421c37587550e9e025427f81210e6a0e9c032800100160cac164805100b61a94794800909723caa006c00302a201d2001c027001e017c005800300620054008800d01e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36253 : (runProg 6 (evenMask 217) (s36253,get4 s36253 0) p36253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h68 h84 h90 h94 h100
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7737 u28 28),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R (R Z4739 u78 78) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,Z5491,Z1954,Z1954⟩,⟨Z2596,Z5845,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3729,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R (R Z4927 u78 78) u86 86),Z1184,Z1184⟩,⟨(R u121 Z2121 121),(R (R Z5595 u96 96) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2780 62),(R Z6891 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z3996 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1461,(R Z5027 u78 78),Z1461,Z1461⟩,⟨Z2253,(R Z5672 u100 100),Z2253,Z2253⟩,⟨(R u57 Z2945 57),Z7098,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4419 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1759 u100 100),(R Z5273 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2425,Z5755,Z2425,Z2425⟩,⟨(R (R Z3260 u125 125) u128 128),Z7456,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7788,(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4817 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1995 7),(R (R Z5518 u93 93) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2657,Z5869,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z3775,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z4965 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R Z5615 u96 96),Z2177,Z2177⟩,⟨Z2836,Z6924,Z2836,Z2836⟩⟩,⟨⟨(R Z540 u67 67),(R Z4080 u78 78),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1578,(R Z5050 u78 78),Z1578,Z1578⟩,⟨Z2275,(R Z5689 u100 100),Z2275,Z2275⟩,⟨(R u57 Z3020 57),Z7218,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4456 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5304 u86 86),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2444,Z5773,Z2444,Z2444⟩,⟨Z3372,Z7517,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1080,(R Z4842 u100 100),Z1080,Z1080⟩,⟨Z2044,(R Z5544 u93 93),Z2044,Z2044⟩,⟨(R u52 Z2674 52),Z6273,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3835,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1328 90),(R (R Z4985 u78 78) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2216,(R Z5636 u96 96),Z2216,Z2216⟩,⟨Z2865,Z6962,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z577 68),(R Z4215 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2316,(R Z5705 u100 100),Z2316,Z2316⟩,⟨(R u121 Z3058 121),Z7302,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z773,(R Z4504 u100 100),Z773,Z773⟩,⟨Z1874,(R Z5438 u96 96),Z1874,Z1874⟩,⟨(R Z2478 u64 64),Z5800,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3417,(R Z7594 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3679,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z4882,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z5575 u93 93),Z2080,Z2080⟩,⟨Z2735,Z6517,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5005 u78 78),Z1384,Z1384⟩,⟨Z2237,(R Z5656 u100 100),Z2237,Z2237⟩,⟨Z2914,(R Z7058 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z615,Z4351,Z615,Z615⟩,⟨Z1726,(R (R Z5252 u86 86) u100 100),Z1726,Z1726⟩,⟨(R u62 Z2356 62),Z5731,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3182 62),Z7407,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z823 1),Z4644,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,Z5462,Z1921,Z1921⟩,⟨(R u121 Z2538 121),Z5823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3452,Z7656,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,(R Z7744 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R (R Z4772 u86 86) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1973 u118 118),Z5497,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5851,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3738,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1195 20),(R (R Z4934 u78 78) u86 86),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2128 121),(R Z5602 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2787 62),Z6895,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,⟨(R Z1471 u30 30),(R Z5034 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2257,(R Z5676 u100 100),Z2257,Z2257⟩,⟨(R u121 Z2955 121),Z7124,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4427 u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1763,(R Z5283 u86 86),Z1763,Z1763⟩,⟨Z2429,Z5759,Z2429,Z2429⟩,⟨Z3319,Z7483,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3614,Z7804,(R (R u65 Z34 65) u67 67)⟩,⟨Z1025,(R Z4823 u93 93),Z1025,Z1025⟩,⟨(R u71 Z2010 71),(R (R Z5523 u93 93) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2661 u116 116),Z6043,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3803,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4969 u78 78) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5619 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2852,Z6929,Z2852,Z2852⟩⟩,⟨⟨(R Z545 u67 67),(R Z4095 u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5208 u86 86) u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2284,(R Z5693 u100 100),Z2284,Z2284⟩,⟨(R u57 Z3030 57),Z7258,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4464 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u67 67),(R Z5308 u86 86),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2450,Z5778,Z2450,Z2450⟩,⟨Z3378,(R Z7524 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z4846 u100 100),Z1088,Z1088⟩,⟨Z2054,(R Z5557 u93 93),Z2054,Z2054⟩,⟨(R u52 Z2678 52),Z6313,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z4992 u78 78) u100 100),Z1358,Z1358⟩,⟨Z2221,(R Z5641 u96 96),Z2221,Z2221⟩,⟨Z2874,Z6976,Z2874,Z2874⟩⟩,⟨⟨(R u68 Z581 68),(R Z4235 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R (R Z5234 u86 86) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2321,Z5710,Z2321,Z2321⟩,⟨(R u52 Z3079 52),(R Z7333 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z780,Z4516,Z780,Z780⟩,⟨Z1894,(R Z5444 u100 100),Z1894,Z1894⟩,⟨Z2489,Z5808,Z2489,Z2489⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z4890,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5580 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2744,Z6633,Z2744,Z2744⟩⟩,⟨⟨Z441,Z3880,Z441,Z441⟩,⟨Z1389,(R Z5010 u78 78),Z1389,Z1389⟩,⟨Z2241,(R Z5660 u100 100),Z2241,Z2241⟩,⟨(R (R Z2928 u118 118) u128 128),Z7063,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z625,Z4367,Z625,Z625⟩,⟨Z1731,(R (R Z5256 u86 86) u100 100),Z1731,Z1731⟩,⟨(R u62 Z2364 62),Z5738,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7424 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4687,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨(R u121 Z2547 121),Z5831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,(R Z7693 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R Z7763 u28 28),(R u1 Z17 1)⟩,⟨Z958,(R Z4799 u93 93),Z958,Z958⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,⟨(R u52 Z2619 52),Z5857,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3754,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1200 20),(R (R Z4954 u78 78) u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2157,(R Z5606 u96 96),Z2157,Z2157⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,⟨Z1557,(R Z5039 u78 78),Z1557,Z1557⟩,⟨Z2261,(R Z5680 u100 100),Z2261,Z2261⟩,⟨(R u121 Z2962 121),Z7183,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4437 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z5290 u86 86),Z1779,Z1779⟩,⟨Z2433,Z5765,Z2433,Z2433⟩,⟨Z3323,(R Z7502 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7827,(R u1 Z44 1)⟩,⟨Z1046,(R Z4832 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R (R Z5527 u93 93) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2665,Z6089,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3822,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4976 u78 78) u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2194,(R Z5626 u96 96),Z2194,Z2194⟩,⟨Z2856,Z6939,Z2856,Z2856⟩⟩,⟨⟨Z553,(R Z4107 u78 78),Z553,Z553⟩,⟨(R Z1604 u96 96),(R Z5214 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2291,(R Z5697 u100 100),Z2291,Z2291⟩,⟨(R u57 Z3034 57),Z7273,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4473 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,(R Z5421 u93 93),Z1823,Z1823⟩,⟨Z2454,Z5786,Z2454,Z2454⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z3665,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R Z1101 u30 30),Z4859,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2064,(R Z5564 u93 93),Z2064,Z2064⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6335,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z410,Z3861,Z410,Z410⟩,⟨Z1369,(R (R Z4996 u78 78) u100 100),Z1369,Z1369⟩,⟨Z2225,(R Z5646 u96 96),Z2225,Z2225⟩,⟨Z2878,Z6988,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),(R Z4315 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R (R Z5244 u86 86) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2339,Z5715,Z2339,Z2339⟩,⟨(R (R Z3120 u122 122) u128 128),Z7373,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4564,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1900,(R Z5448 u100 100),Z1900,Z1900⟩,⟨(R (R Z2504 u110 110) u128 128),Z5814,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3434,Z7634,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z267,Z3712,Z267,Z267⟩,⟨(R u71 Z1167 71),Z4896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5587 u96 96) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2764,Z6705,Z2764,Z2764⟩⟩,⟨⟨(R Z464 u26 26),Z3884,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1393,(R Z5015 u78 78),Z1393,Z1393⟩,⟨Z2245,(R Z5664 u100 100),Z2245,Z2245⟩,⟨(R u57 Z2936 57),Z7074,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4376 u93 93) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1737,(R Z5263 u86 86),Z1737,Z1737⟩,⟨Z2401,Z5742,Z2401,Z2401⟩,⟨(R Z3233 u64 64),Z7435,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z5477,Z1937,Z1937⟩,⟨Z2556,Z5835,Z2556,Z2556⟩,⟨Z3472,Z7698,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7777,(R u65 Z22 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z4811,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z5508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2651,Z5862,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3760,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z4961 u78 78),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2162,(R Z5611 u96 96),Z2162,Z2162⟩,⟨Z2830,Z6919,Z2830,Z2830⟩⟩,⟨⟨Z529,(R (R Z4067 u78 78) u93 93),Z529,Z529⟩,⟨Z1564,(R Z5045 u78 78),Z1564,Z1564⟩,⟨Z2269,(R Z5685 u100 100),Z2269,Z2269⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7202,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4444 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5295 u86 86),Z1791,Z1791⟩,⟨Z2439,Z5769,Z2439,Z2439⟩,⟨Z3335,Z7508,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4838 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5531 u93 93) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6193 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4980 u78 78) u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2207,(R Z5630 u96 96),Z2207,Z2207⟩,⟨Z2860,Z6950,Z2860,Z2860⟩⟩,⟨⟨Z573,(R Z4119 u78 78),Z573,Z573⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5219 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2295,(R Z5701 u100 100),Z2295,Z2295⟩,⟨(R u121 Z3048 121),(R Z7297 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z762,(R Z4488 u100 100),Z762,Z762⟩,⟨(R u52 Z1830 52),(R Z5427 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2463,Z5794,Z2463,Z2463⟩,⟨Z3405,(R Z7590 u28 28),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z194,Z3672,Z194,Z194⟩,⟨(R u7 Z1137 7),Z4869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5569 u93 93),Z2076,Z2076⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6493 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R (R Z5000 u78 78) u100 100),Z1376,Z1376⟩,⟨Z2232,(R Z5652 u96 96),Z2232,Z2232⟩,⟨Z2888,Z7017,Z2888,Z2888⟩⟩,⟨⟨(R u68 Z592 68),Z4332,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1704 65),(R (R Z5248 u86 86) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5720,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7389,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z809 u96 96),Z4615,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1909,(R Z5452 u100 100),Z1909,Z1909⟩,⟨(R u57 Z2509 57),Z5818,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,(R Z7646 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z3718,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1174 71),Z4903,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R (R Z5591 u96 96) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6887,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u90 Z480 90),(R Z3973 u78 78),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u90 Z1436 90),(R Z5019 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2249,(R Z5668 u100 100),Z2249,Z2249⟩,⟨(R u57 Z2940 57),Z7083,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,(R Z4408 u93 93),Z654,Z654⟩,⟨Z1755,(R Z5268 u86 86),Z1755,Z1755⟩,⟨Z2409,Z5748,Z2409,Z2409⟩,⟨Z3256,(R Z7449 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u20 Z865 20),Z4723,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1948,Z5484,Z1948,Z1948⟩,⟨(R u52 Z2572 52),Z5840,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3505,Z7729,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R Z7738 u28 28),(R u1 Z6 1)⟩,⟨(R u90 Z910 90),(R Z4741 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1957,Z5492,Z1957,Z1957⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5846,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R (R Z4930 u78 78) u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2123 121),(R (R Z5596 u96 96) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2781 62),Z6892,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z493,(R Z3999 u96 96),Z493,Z493⟩,⟨Z1464,(R Z5029 u78 78),Z1464,Z1464⟩,⟨Z2254,(R Z5673 u100 100),Z2254,Z2254⟩,⟨(R u57 Z2946 57),Z7107,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z674,(R Z4420 u93 93),Z674,Z674⟩,⟨(R Z1760 u100 100),(R Z5275 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2426,Z5756,Z2426,Z2426⟩,⟨(R (R Z3261 u125 125) u128 128),Z7457,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7791,(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4820 u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1996 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2658,Z5871,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3776,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5616 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2848,Z6925,Z2848,Z2848⟩⟩,⟨⟨(R Z541 u67 67),(R Z4083 u78 78),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1579,(R Z5052 u78 78),Z1579,Z1579⟩,⟨Z2278,(R Z5690 u100 100),Z2278,Z2278⟩,⟨(R u57 Z3021 57),Z7239,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4459 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5305 u86 86),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2446,Z5774,Z2446,Z2446⟩,⟨Z3373,Z7518,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z4843 u100 100),Z1082,Z1082⟩,⟨Z2047,(R Z5545 u93 93),Z2047,Z2047⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6305,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3837,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4989 u78 78) u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2217,(R Z5638 u96 96),Z2217,Z2217⟩,⟨Z2866,Z6965,Z2866,Z2866⟩⟩,⟨⟨Z578,(R Z4219 u86 86),Z578,Z578⟩,⟨(R u1 Z1666 1),(R (R Z5231 u86 86) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2318,(R Z5706 u100 100),Z2318,Z2318⟩,⟨(R u121 Z3059 121),Z7303,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R Z4505 u100 100),Z774,Z774⟩,⟨Z1877,(R Z5439 u96 96),Z1877,Z1877⟩,⟨(R Z2480 u64 64),Z5802,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3420,(R Z7596 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3689,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z4883,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z5576 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2740,(R Z6533 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5006 u78 78),Z1385,Z1385⟩,⟨Z2238,(R Z5657 u100 100),Z2238,Z2238⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7059,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z618,Z4356,Z618,Z618⟩,⟨Z1727,(R (R Z5253 u86 86) u100 100),Z1727,Z1727⟩,⟨(R u62 Z2358 62),Z5732,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3188 62),Z7412,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,Z5466,Z1922,Z1922⟩,⟨(R u121 Z2541 121),Z5824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,(R Z7688 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R Z7749 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),(R Z4774 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5499,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5852,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3739,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R (R Z4935 u78 78) u86 86),Z1196,Z1196⟩,⟨Z2131,(R Z5603 u96 96),Z2131,Z2131⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z514,Z4031,Z514,Z514⟩,⟨(R Z1472 u30 30),(R Z5036 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2258,(R Z5677 u100 100),Z2258,Z2258⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4431 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1764 u100 100),(R Z5287 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2430,Z5761,Z2430,Z2430⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7808,(R u1 Z40 1)⟩,⟨Z1032,(R Z4824 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5524 u93 93) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2662 u116 116),Z6057,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3805,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4970 u78 78) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5620 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2853,(R Z6936 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z546,(R Z4096 u78 78),Z546,Z546⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5209 u86 86) u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2287,(R Z5694 u100 100),Z2287,Z2287⟩,⟨(R u57 Z3031 57),Z7260,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4467 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z5310 u86 86),Z1819,Z1819⟩,⟨Z2451,Z5780,Z2451,Z2451⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4847 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2055,(R Z5560 u93 93),Z2055,Z2055⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6325,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z4993 u78 78) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,(R Z5643 u96 96),Z2222,Z2222⟩,⟨Z2875,Z6978,Z2875,Z2875⟩⟩,⟨⟨Z582,(R Z4247 u86 86),Z582,Z582⟩,⟨(R u65 Z1692 65),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,Z5711,Z2332,Z2332⟩,⟨(R (R Z3094 u28 28) u64 64),Z7349,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z783,Z4535,Z783,Z783⟩,⟨Z1897,(R Z5445 u100 100),Z1897,Z1897⟩,⟨Z2498,Z5809,Z2498,Z2498⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R u71 Z1161 71),Z4891,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5582 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2757,Z6653,Z2757,Z2757⟩⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,⟨Z1390,(R Z5012 u78 78),Z1390,Z1390⟩,⟨Z2242,(R Z5661 u100 100),Z2242,Z2242⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7064,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z638,Z4368,Z638,Z638⟩,⟨Z1734,(R (R Z5257 u86 86) u100 100),Z1734,Z1734⟩,⟨(R u62 Z2365 62),Z5739,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3211,Z7425,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4691,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨(R u121 Z2548 121),Z5832,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,(R Z7694 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7769,(R u1 Z18 1)⟩,⟨Z961,(R Z4800 u96 96),Z961,Z961⟩,⟨(R u7 Z1981 7),Z5503,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2620 52),Z5858,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3756,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z4955 u78 78),Z1202,Z1202⟩,⟨Z2159,(R Z5608 u96 96),Z2159,Z2159⟩,⟨Z2826,Z6901,Z2826,Z2826⟩⟩,⟨⟨Z522,(R (R Z4055 u78 78) u86 86),Z522,Z522⟩,⟨Z1558,(R Z5040 u78 78),Z1558,Z1558⟩,⟨Z2262,(R Z5681 u100 100),Z2262,Z2262⟩,⟨(R u121 Z2963 121),Z7188,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4439 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z5291 u86 86),Z1787,Z1787⟩,⟨Z2434,Z5766,Z2434,Z2434⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7837,(R u1 Z45 1)⟩,⟨Z1049,(R Z4834 u96 96),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R (R Z5528 u93 93) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2667 52),Z6111,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3823,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u90 Z1316 90),(R (R Z4977 u78 78) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2196,(R Z5627 u96 96),Z2196,Z2196⟩,⟨Z2857,Z6941,Z2857,Z2857⟩⟩,⟨⟨Z559,(R Z4108 u78 78),Z559,Z559⟩,⟨(R Z1605 u93 93),(R Z5216 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2292 u100 100),(R Z5698 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u121 Z3045 121),Z7275,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4475 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1824 52),(R Z5423 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2458,Z5788,Z2458,Z2458⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z3666,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1102 u30 30),Z4861,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2070,(R Z5565 u93 93),Z2070,Z2070⟩,⟨(R u52 Z2683 52),(R Z6363 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z4997 u78 78) u100 100),Z1372,Z1372⟩,⟨Z2226,(R Z5647 u96 96),Z2226,Z2226⟩,⟨(R u52 Z2879 52),(R Z6992 u28 28),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4316 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R (R Z5245 u86 86) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5716,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7378,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z806 u78 78),Z4571,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1902,(R Z5449 u100 100),Z1902,Z1902⟩,⟨(R Z2505 u128 128),Z5815,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3437,Z7635,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z268,Z3713,Z268,Z268⟩,⟨(R u71 Z1169 71),Z4898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R (R Z5588 u96 96) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6884,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u90 Z469 90),Z3885,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1423 90),(R Z5016 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2246,(R Z5665 u100 100),Z2246,Z2246⟩,⟨(R u57 Z2937 57),Z7075,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4396 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,(R Z5264 u86 86),Z1743,Z1743⟩,⟨Z2402,Z5744,Z2402,Z2402⟩,⟨(R Z3234 u64 64),Z7440,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4704,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1943,Z5479,Z1943,Z1943⟩,⟨Z2560,Z5836,Z2560,Z2560⟩,⟨Z3500,Z7700,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7778,(R u65 Z23 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z4812,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2652,Z5864,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3762,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z4962 u78 78),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2164,(R Z5612 u96 96),Z2164,Z2164⟩,⟨Z2832,Z6920,Z2832,Z2832⟩⟩,⟨⟨Z531,(R (R Z4068 u78 78) u93 93),Z531,Z531⟩,⟨Z1566,(R Z5046 u78 78),Z1566,Z1566⟩,⟨Z2271,(R Z5686 u100 100),Z2271,Z2271⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7204,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4447 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1802,(R Z5296 u86 86),Z1802,Z1802⟩,⟨Z2440,Z5770,Z2440,Z2440⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4839 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2030,(R Z5535 u93 93),Z2030,Z2030⟩,⟨(R u52 Z2671 52),Z6213,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3829,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u90 Z1322 90),(R (R Z4981 u78 78) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2210,(R Z5631 u96 96),Z2210,Z2210⟩,⟨Z2862,Z6955,Z2862,Z2862⟩⟩,⟨⟨(R u68 Z574 68),(R Z4195 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5220 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2299,(R Z5702 u100 100),Z2299,Z2299⟩,⟨(R u121 Z3055 121),Z7298,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z770,(R Z4495 u100 100),Z770,Z770⟩,⟨(R u52 Z1832 52),(R Z5429 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2472,Z5796,Z2472,Z2472⟩,⟨Z3412,(R Z7591 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z4874,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z5570 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2719,(R Z6495 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5001 u78 78) u100 100),Z1378,Z1378⟩,⟨Z2233,(R Z5653 u100 100),Z2233,Z2233⟩,⟨(R u52 Z2890 52),Z7028,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z595,Z4340,Z595,Z595⟩,⟨Z1712,(R (R Z5249 u86 86) u100 100),Z1712,Z1712⟩,⟨(R Z2347 u125 125),Z5723,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7398,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4619,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1911,(R Z5453 u100 100),Z1911,Z1911⟩,⟨(R u57 Z2512 57),Z5820,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,(R Z7648 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z295 u78 78),Z3719,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z4922 u78 78) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R (R Z5592 u96 96) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2771 u125 125),Z6888,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z481,(R Z3975 u78 78),Z481,Z481⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5020 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2250,(R Z5669 u100 100),Z2250,Z2250⟩,⟨(R u57 Z2941 57),Z7084,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z656,(R Z4411 u93 93),Z656,Z656⟩,⟨Z1756,(R Z5269 u86 86),Z1756,Z1756⟩,⟨Z2411,Z5750,Z2411,Z2411⟩,⟨Z3257,(R Z7450 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u20 Z868 20),Z4731,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1949,Z5485,Z1949,Z1949⟩,⟨(R u52 Z2576 52),Z5841,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3519,(R Z7733 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R Z7741 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4745 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5848,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),(R (R Z4931 u78 78) u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2125 121),(R (R Z5597 u96 96) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2783 62),Z6893,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z496,(R Z4004 u100 100),Z496,Z496⟩,⟨(R Z1469 u30 30),(R Z5030 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2255,(R Z5674 u100 100),Z2255,Z2255⟩,⟨(R u57 Z2947 57),(R Z7118 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4423 u96 96) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1761 u100 100),(R Z5279 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2427,Z5757,Z2427,Z2427⟩,⟨(R Z3263 u125 125),Z7458,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7798,(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4821 u93 93),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1997 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2659,Z5872,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5617 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2850,Z6927,Z2850,Z2850⟩⟩,⟨⟨(R Z543 u67 67),(R Z4084 u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1597,(R Z5054 u78 78),Z1597,Z1597⟩,⟨Z2280,(R Z5691 u100 100),Z2280,Z2280⟩,⟨(R u57 Z3022 57),(R Z7248 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4461 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5306 u86 86),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2448,Z5775,Z2448,Z2448⟩,⟨Z3375,(R Z7522 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,(R Z4844 u100 100),Z1083,Z1083⟩,⟨Z2052,(R Z5549 u93 93),Z2052,Z2052⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6309 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4990 u78 78) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2219,(R Z5639 u96 96),Z2219,Z2219⟩,⟨Z2868,(R Z6972 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z579,(R Z4223 u86 86),Z579,Z579⟩,⟨(R u1 Z1672 1),(R (R Z5232 u86 86) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2319,(R Z5707 u100 100),Z2319,Z2319⟩,⟨(R u121 Z3060 121),(R Z7322 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z777,(R Z4507 u100 100),Z777,Z777⟩,⟨Z1879,(R Z5441 u96 96),Z1879,Z1879⟩,⟨Z2485,Z5805,Z2485,Z2485⟩,⟨Z3422,Z7598,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3690,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z4886,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),(R Z5578 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2741,(R Z6535 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z436,Z3878,Z436,Z436⟩,⟨Z1387,(R Z5007 u78 78),Z1387,Z1387⟩,⟨Z2239,(R Z5658 u100 100),Z2239,Z2239⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7060,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z620,Z4359,Z620,Z620⟩,⟨Z1729,(R (R Z5254 u86 86) u100 100),Z1729,Z1729⟩,⟨(R u62 Z2360 62),Z5735,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3189 62),(R Z7413 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3455,(R Z7691 u28 28),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,(R Z7750 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z4775 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5500,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2613,Z5854,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3741,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R Z4952 u78 78) u93 93),Z1197,Z1197⟩,⟨Z2136,(R Z5604 u96 96),Z2136,Z2136⟩,⟨(R u62 Z2790 62),Z6897,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,⟨Z1553,(R Z5037 u78 78),Z1553,Z1553⟩,⟨Z2259,(R Z5678 u100 100),Z2259,Z2259⟩,⟨(R u121 Z2957 121),(R Z7133 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4432 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R Z5288 u86 86),Z1767,Z1767⟩,⟨Z2431,Z5762,Z2431,Z2431⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7818,(R u1 Z42 1)⟩,⟨Z1041,(R Z4825 u93 93),Z1041,Z1041⟩,⟨(R u71 Z2013 71),(R (R Z5525 u93 93) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2663 u116 116),Z6059,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z4971 u78 78) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5622 u96 96),Z2189,Z2189⟩,⟨Z2854,Z6937,Z2854,Z2854⟩⟩,⟨⟨Z547,(R Z4099 u78 78),Z547,Z547⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5210 u86 86) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2289 u100 100),(R Z5695 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u57 Z3032 57),Z7261,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4468 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R Z5312 u86 86),Z1820,Z1820⟩,⟨Z2452,Z5781,Z2452,Z2452⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4848 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R Z5562 u93 93),Z2058,Z2058⟩,⟨(R u52 Z2680 52),Z6329,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z4994 u78 78) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,(R Z5644 u96 96),Z2223,Z2223⟩,⟨Z2876,(R Z6982 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u68 Z583 68),(R Z4248 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),(R (R Z5239 u86 86) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2334,Z5712,Z2334,Z2334⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7353 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z791,Z4548,Z791,Z791⟩,⟨Z1898,(R Z5446 u100 100),Z1898,Z1898⟩,⟨(R (R Z2501 u110 110) u128 128),Z5810,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3428,Z7623,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R u71 Z1163 71),Z4892,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R Z5584 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2758,Z6677,Z2758,Z2758⟩⟩,⟨⟨(R Z461 u26 26),Z3882,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1391,(R Z5013 u78 78),Z1391,Z1391⟩,⟨Z2243,(R Z5662 u100 100),Z2243,Z2243⟩,⟨(R u57 Z2933 57),(R Z7072 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4371 u93 93) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1735,(R Z5258 u86 86),Z1735,Z1735⟩,⟨(R u62 Z2367 62),Z5740,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3231,Z7430,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z851 65),Z4695,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,Z5472,Z1930,Z1930⟩,⟨(R u121 Z2550 121),Z5833,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3470,(R Z7696 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7771,(R u65 Z20 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4801 u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1984 7),Z5504,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2623 52),Z5859,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3758,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z4956 u78 78),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2160,(R Z5609 u96 96),Z2160,Z2160⟩,⟨Z2827,Z6902,Z2827,Z2827⟩⟩,⟨⟨Z523,(R Z4063 u78 78),Z523,Z523⟩,⟨Z1560,(R Z5041 u78 78),Z1560,Z1560⟩,⟨Z2264,(R Z5682 u100 100),Z2264,Z2264⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7192 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4440 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5292 u86 86),Z1788,Z1788⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,⟨Z3328,Z7504,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z7845,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4836 u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z5529 u93 93) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u52 Z2668 52),Z6149,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1317 90),(R (R Z4978 u78 78) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2198,(R Z5628 u96 96),Z2198,Z2198⟩,⟨Z2858,Z6942,Z2858,Z2858⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4115 u78 78),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1614,(R Z5217 u86 86),Z1614,Z1614⟩,⟨(R Z2293 u100 100),(R Z5699 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u121 Z3046 121),Z7278,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,(R Z4476 u100 100),Z758,Z758⟩,⟨(R u52 Z1826 52),(R Z5424 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2459,Z5791,Z2459,Z2459⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),Z3668,(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨Z1129,Z4862,Z1129,Z1129⟩,⟨Z2071,(R Z5566 u93 93),Z2071,Z2071⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6409 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R (R Z4998 u78 78) u100 100),Z1373,Z1373⟩,⟨Z2228,(R Z5648 u96 96),Z2228,Z2228⟩,⟨(R u52 Z2884 52),(R Z6997 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4319 u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1701 65),(R (R Z5246 u86 86) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5718,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7380,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4583,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1903,(R Z5450 u100 100),Z1903,Z1903⟩,⟨(R (R Z2506 u110 110) u128 128),Z5816,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3441,Z7638,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z269,Z3715,Z269,Z269⟩,⟨(R u71 Z1171 71),Z4899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R (R Z5589 u96 96) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6885,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z470,Z3886,Z470,Z470⟩,⟨(R u90 Z1424 90),(R Z5017 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2247,(R Z5666 u100 100),Z2247,Z2247⟩,⟨(R u57 Z2938 57),Z7077,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4399 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,(R Z5265 u86 86),Z1744,Z1744⟩,⟨Z2404,Z5745,Z2404,Z2404⟩,⟨Z3254,(R Z7444 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z859,Z4707,Z859,Z859⟩,⟨Z1945,Z5480,Z1945,Z1945⟩,⟨(R u52 Z2561 52),Z5837,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3501,Z7701,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z7779,(R u65 Z28 65)⟩,⟨(R Z969 u67 67),(R (R Z4813 u93 93) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R (R Z5511 u93 93) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2655,Z5866,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z3763,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z4963 u78 78),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2166,(R Z5613 u96 96),Z2166,Z2166⟩,⟨Z2833,(R Z6922 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z535,(R (R Z4071 u78 78) u96 96),Z535,Z535⟩,⟨Z1569,(R Z5048 u78 78),Z1569,Z1569⟩,⟨Z2272,(R Z5687 u100 100),Z2272,Z2272⟩,⟨Z3018,Z7206,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z723 7),(R Z4451 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,(R Z5299 u86 86),Z1805,Z1805⟩,⟨Z2441,Z5771,Z2441,Z2441⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z4840 u100 100),Z1077,Z1077⟩,⟨Z2041,(R Z5536 u93 93),Z2041,Z2041⟩,⟨(R u52 Z2672 52),Z6217,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3830,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4983 u78 78) u96 96),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2212,(R Z5632 u96 96),Z2212,Z2212⟩,⟨Z2863,Z6960,Z2863,Z2863⟩⟩,⟨⟨Z575,(R (R Z4199 u86 86) u93 93),Z575,Z575⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5221 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2308,(R Z5703 u100 100),Z2308,Z2308⟩,⟨(R u121 Z3056 121),Z7299,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z771,(R Z4501 u100 100),Z771,Z771⟩,⟨(R u52 Z1835 52),(R (R Z5431 u96 96) u100 100),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2475 u64 64),Z5797,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,(R Z7592 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z4877,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z5572 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2723,Z6497,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5002 u78 78),Z1379,Z1379⟩,⟨Z2235,(R Z5654 u100 100),Z2235,Z2235⟩,⟨(R u52 Z2897 52),Z7031,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z599,Z4343,Z599,Z599⟩,⟨Z1723,(R (R Z5250 u86 86) u100 100),Z1723,Z1723⟩,⟨(R u62 Z2351 62),Z5729,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7400,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4631,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z5459,Z1919,Z1919⟩,⟨(R u57 Z2518 57),Z5821,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3447,(R Z7649 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z3722,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1177,(R (R (R Z4925 u78 78) u86 86) u100 100),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R (R Z5593 u96 96) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2774 62),Z6889,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 Z482 90),(R Z3983 u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1458,(R Z5022 u78 78),Z1458,Z1458⟩,⟨Z2251,(R Z5670 u100 100),Z2251,Z2251⟩,⟨(R u57 Z2943 57),Z7086,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z657,(R Z4415 u93 93),Z657,Z657⟩,⟨Z1757,(R Z5270 u86 86),Z1757,Z1757⟩,⟨Z2413,Z5752,Z2413,Z2413⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7452 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u20 Z876 20),Z4732,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1950,Z5486,Z1950,Z1950⟩,⟨Z2579,Z5843,Z2579,Z2579⟩,⟨Z3521,(R Z7734 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R Z7743 u28 28),(R u1 Z12 1)⟩,⟨Z917,(R Z4749 u78 78),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z5496,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5850,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z312 7),Z3737,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u20 Z1194 20),(R (R Z4932 u78 78) u86 86),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2126 121),(R Z5600 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2786 62),Z6894,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z499,Z4024,Z499,Z499⟩,⟨(R Z1470 u30 30),(R Z5033 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2256,(R Z5675 u100 100),Z2256,Z2256⟩,⟨(R u57 Z2948 57),Z7119,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4424 u96 96) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1762 u100 100),(R Z5280 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2428,Z5758,Z2428,Z2428⟩,⟨Z3318,Z7470,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7799,(R u65 Z33 65)⟩,⟨Z1023,(R Z4822 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R Z5522 u93 93) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2660 u116 116),Z6041,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3801,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4968 u78 78) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2186 u122 122),(R Z5618 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2851,Z6928,Z2851,Z2851⟩⟩,⟨⟨(R Z544 u67 67),(R Z4092 u78 78),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1598,(R Z5056 u78 78),Z1598,Z1598⟩,⟨Z2281,(R Z5692 u100 100),Z2281,Z2281⟩,⟨(R u57 Z3029 57),(R Z7254 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4463 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5307 u86 86),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2449,Z5777,Z2449,Z2449⟩,⟨Z3376,(R Z7523 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,(R Z4845 u100 100),Z1086,Z1086⟩,⟨Z2053,(R Z5550 u93 93),Z2053,Z2053⟩,⟨(R u52 Z2677 52),(R Z6311 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨Z1341,(R (R Z4991 u78 78) u100 100),Z1341,Z1341⟩,⟨Z2220,(R Z5640 u96 96),Z2220,Z2220⟩,⟨Z2869,Z6973,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z580 68),(R Z4227 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1675 1),(R (R Z5233 u86 86) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2320,Z5708,Z2320,Z2320⟩,⟨Z3071,Z7332,Z3071,Z3071⟩⟩,⟨⟨Z779,(R Z4508 u100 100),Z779,Z779⟩,⟨Z1893,(R Z5443 u100 100),Z1893,Z1893⟩,⟨Z2487,Z5807,Z2487,Z2487⟩,⟨Z3424,Z7601,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3691,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z4887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5579 u93 93),Z2083,Z2083⟩,⟨Z2743,Z6581,Z2743,Z2743⟩⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,⟨Z1388,(R Z5009 u78 78),Z1388,Z1388⟩,⟨Z2240,(R Z5659 u100 100),Z2240,Z2240⟩,⟨(R (R Z2927 u116 116) u118 118),Z7061,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z621,Z4364,Z621,Z621⟩,⟨Z1730,(R (R Z5255 u86 86) u100 100),Z1730,Z1730⟩,⟨(R u62 Z2362 62),Z5736,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3191 62),Z7419,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u121 Z2544 121),Z5830,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3456,(R Z7692 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R Z7759 u28 28),(R u1 Z16 1)⟩,⟨Z943,(R Z4782 u86 86),Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),Z5501,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u52 Z2618 52),Z5855,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3752,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R (R Z4953 u78 78) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2151,(R Z5605 u96 96),Z2151,Z2151⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z517,Z4044,Z517,Z517⟩,⟨Z1554,(R Z5038 u78 78),Z1554,Z1554⟩,⟨Z2260,(R Z5679 u100 100),Z2260,Z2260⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4435 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z5289 u86 86),Z1773,Z1773⟩,⟨Z2432,Z5763,Z2432,Z2432⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7823,(R u1 Z43 1)⟩,⟨Z1044,(R (R Z4826 u96 96) u100 100),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5526 u93 93) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2664 u116 116),Z6081,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3809,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z4972 u78 78) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2191,(R Z5623 u96 96),Z2191,Z2191⟩,⟨Z2855,Z6938,Z2855,Z2855⟩⟩,⟨⟨Z550,(R Z4103 u78 78),Z550,Z550⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5211 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2290 u100 100),(R Z5696 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u57 Z3033 57),Z7262,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4472 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1821 52),(R (R Z5419 u93 93) u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2453,Z5784,Z2453,Z2453⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3663,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R Z1100 u30 30),Z4857,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2059,(R Z5563 u93 93),Z2059,Z2059⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6333,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u1 Z401 1),Z3860,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1365 u28 28),(R (R Z4995 u78 78) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,(R Z5645 u96 96),Z2224,Z2224⟩,⟨Z2877,Z6983,Z2877,Z2877⟩⟩,⟨⟨(R u68 Z586 68),(R Z4251 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1695 65),(R (R Z5241 u86 86) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2336,Z5713,Z2336,Z2336⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7358 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z802,Z4557,Z802,Z802⟩,⟨Z1899,(R Z5447 u100 100),Z1899,Z1899⟩,⟨(R (R Z2503 u110 110) u128 128),Z5812,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3430,(R Z7633 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u71 Z1165 71),Z4893,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z5586 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2761,Z6685,Z2761,Z2761⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨Z1392,(R Z5014 u78 78),Z1392,Z1392⟩,⟨Z2244,(R Z5663 u100 100),Z2244,Z2244⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4372 u93 93) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1736,(R Z5262 u86 86),Z1736,Z1736⟩,⟨(R u62 Z2368 62),Z5741,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3232 u64 64),(R Z7434 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z4699,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R u121 Z2551 121),Z5834,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3471,Z7697,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7772,(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z4809,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2632,Z5860,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z3759,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z4959 u78 78),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2161,(R Z5610 u96 96),Z2161,Z2161⟩,⟨Z2828,Z6912,Z2828,Z2828⟩⟩,⟨⟨Z525,(R Z4064 u78 78),Z525,Z525⟩,⟨Z1562,(R Z5044 u78 78),Z1562,Z1562⟩,⟨Z2267,(R Z5684 u100 100),Z2267,Z2267⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7198,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4443 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z5293 u86 86),Z1790,Z1790⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3333,Z7507,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1072 u86 86),(R Z4837 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2022 71),(R (R Z5530 u93 93) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u52 Z2669 52),Z6175,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3825,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2204,(R Z5629 u96 96),Z2204,Z2204⟩,⟨Z2859,(R Z6949 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4116 u78 78),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5218 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2294 u100 100),(R Z5700 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u121 Z3047 121),Z7284,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z761,(R Z4484 u100 100),Z761,Z761⟩,⟨Z1829,(R Z5426 u93 93),Z1829,Z1829⟩,⟨Z2461,Z5793,Z2461,Z2461⟩,⟨Z3390,(R Z7589 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),Z3670,(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z4866,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R Z5567 u93 93),Z2072,Z2072⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z6411 u28 28),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R (R Z4999 u78 78) u100 100),Z1375,Z1375⟩,⟨Z2230,(R Z5650 u96 96),Z2230,Z2230⟩,⟨(R u52 Z2885 52),(R Z7000 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z591,(R Z4320 u96 96),Z591,Z591⟩,⟨(R u65 Z1703 65),(R (R Z5247 u86 86) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5719,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7383,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4603,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1905,(R Z5451 u100 100),Z1905,Z1905⟩,⟨Z2507,Z5817,Z2507,Z2507⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z270,Z3716,Z270,Z270⟩,⟨(R u71 Z1172 71),Z4901,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R (R Z5590 u96 96) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6886,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),(R Z3898 u78 78),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1430,(R Z5018 u78 78),Z1430,Z1430⟩,⟨Z2248,(R Z5667 u100 100),Z2248,Z2248⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,(R Z4403 u93 93),Z653,Z653⟩,⟨Z1746,(R Z5266 u86 86),Z1746,Z1746⟩,⟨Z2407,Z5747,Z2407,Z2407⟩,⟨Z3255,(R Z7447 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z864,Z4716,Z864,Z864⟩,⟨Z1946,Z5482,Z1946,Z1946⟩,⟨(R u52 Z2563 52),Z5838,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3503,Z7723,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,Z7787,(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R (R Z4814 u93 93) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),(R (R Z5516 u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2656,Z5868,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3764,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z4964 u78 78),Z1235,Z1235⟩,⟨Z2171,(R Z5614 u96 96),Z2171,Z2171⟩,⟨Z2834,Z6923,Z2834,Z2834⟩⟩,⟨⟨Z538,(R (R Z4072 u78 78) u96 96),Z538,Z538⟩,⟨Z1574,(R Z5049 u78 78),Z1574,Z1574⟩,⟨Z2274,(R Z5688 u100 100),Z2274,Z2274⟩,⟨(R u57 Z3019 57),(R Z7217 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4455 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,(R Z5301 u86 86),Z1808,Z1808⟩,⟨Z2443,Z5772,Z2443,Z2443⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z4841 u100 100),Z1079,Z1079⟩,⟨Z2042,(R Z5540 u93 93),Z2042,Z2042⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6233,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3833,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4984 u78 78) u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2215,(R Z5635 u96 96),Z2215,Z2215⟩,⟨Z2864,(R Z6961 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z576,(R (R Z4203 u86 86) u96 96),Z576,Z576⟩,⟨Z1659,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1659,Z1659⟩,⟨Z2310,(R Z5704 u100 100),Z2310,Z2310⟩,⟨(R u121 Z3057 121),Z7300,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z772,(R Z4503 u100 100),Z772,Z772⟩,⟨Z1871,(R Z5433 u96 96),Z1871,Z1871⟩,⟨(R Z2477 u64 64),Z5799,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3677,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z4881,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R Z5574 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2726,Z6513,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5004 u78 78),Z1381,Z1381⟩,⟨Z2236,(R Z5655 u100 100),Z2236,Z2236⟩,⟨(R Z2902 u64 64),Z7048,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z609,Z4344,Z609,Z609⟩,⟨Z1724,(R (R Z5251 u86 86) u100 100),Z1724,Z1724⟩,⟨(R u62 Z2354 62),Z5730,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3181 62),Z7402,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,Z5460,Z1920,Z1920⟩,⟨(R u121 Z2535 121),Z5822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,(R Z7651 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z3725,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1182,(R (R Z4926 u78 78) u86 86),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z5594 u96 96) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2777 62),Z6890,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z486 90),Z3991,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1459,(R Z5024 u78 78),Z1459,Z1459⟩,⟨Z2252,(R Z5671 u100 100),Z2252,Z2252⟩,⟨(R u57 Z2944 57),(R Z7097 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z663,(R Z4416 u93 93),Z663,Z663⟩,⟨Z1758,(R Z5271 u86 86),Z1758,Z1758⟩,⟨Z2423,Z5754,Z2423,Z2423⟩,⟨(R (R Z3259 u125 125) u128 128),Z7453,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4734 u78 78) u86 86),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1951,Z5489,Z1951,Z1951⟩,⟨Z2585,Z5844,Z2585,Z2585⟩,⟨Z3522,(R Z7736 u28 28),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36253 ok36253)
