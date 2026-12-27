import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s35547 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 6272631660065350516762) (lf 90117)) (node (lf 15637717129) (lf 8265105209906579554348) (lf 15637717129) (lf 15637717129)) (node (lf 1646665) (lf 1008916275210747976) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1130525565817438282) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112160656171140) (lf 1026919677798285323) (lf 7305793449980110340134) (lf 112160656171140)) (node (lf 7449600047) (lf 8265123228703135580212) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1035945570495938646) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 3825377289) (lf 128650377510923) (lf 7674755370644922777670) (lf 3825377289)) (node (lf 1515577) (lf 8634058111277509328950) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1130511268005314572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 8412679153700431380508) (lf 6510092321) (lf 6510092321)) (node (lf 106115557105825) (lf 1053944574903140410) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 1130504672546062372) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 7231889370199221420052) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3441003) (lf 8191102054232423186464) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1035922480751755308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 981896877409255500) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355938164155175485482) (lf 6789032397843495747592) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731785) (lf 1053944574500093959) (lf 8560289142783976652842) (lf 2214731785)) (node (lf 12550840499) (lf 7527109351664846848054) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 119855224062042) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7674611221371986198536) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 7084360458003596869660) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1053942376819408950) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745097) (lf 1130517865612050452) (lf 1745097) (lf 1745097)) (node (lf 3227927) (lf 7231817308207136849932) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 1035913684658733084) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 954868682575216704) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130517866820010022) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 7674728328156437577760) (lf 11074084997)) (node (lf 1351106279510458404) (lf 837768494254080052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 8191020976244990836744) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 1053952271081603083) (lf 8191237175415384080440) (lf 14161207443)) (node (lf 103915996995749) (lf 8412580088802280210486) (lf 103915996995749) (lf 103915996995749)) (node (lf 123159329734856) (lf 125352782200932) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056427) (lf 7674701293364533772296) (lf 2056427) (lf 2056427))) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 900822187572265018) (lf 12953559221) (lf 12953559221)) (node (lf 15101305051) (lf 1130531059885998102) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 7010591487311040937996) (lf 3178785) (lf 3178785))) (node (node (lf 15369347237) (lf 8633895976193365557292) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 8486529200181396406336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 1130511270421233712) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 6789140491931134230550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899086345) (lf 864785690750451719) (lf 8781478931584518651940) (lf 4899086345)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491853515) (lf 8265123247394833252438) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040935654) (lf 6789095448238279049224) (lf 16040935654) (lf 16040935654))) (node (node (lf 954862087049461892) (lf 1008923970718318603) (lf 8781695115361749106744) (lf 954862087049461892)) (node (lf 65425170161687) (lf 7896161326730020814902) (lf 65425170161687) (lf 65425170161687)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 1040449) (lf 8560226073697495678984) (lf 1040449) (lf 1040449))) (node (node (lf 1319067) (lf 864776897878818844) (lf 1319067) (lf 1319067)) (node (lf 12953575611) (lf 8412679170193105797178) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451415) (lf 1130493677161185312) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 7674521155976508391444) (lf 3309867) (lf 3309867))) (node (node (lf 126456052375714) (lf 900814490990870572) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172895966150788) (lf 918844283602698312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288167) (lf 1130512370872401982) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539285) (lf 8781505945485701529622) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286727) (lf 3539301) (lf 7231952423892539605018) (lf 286727)) (node (lf 15637880969) (lf 8265123224305089069100) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 8634112164368642523208) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 1130531063778312272) (lf 15638257865) (lf 15638257865))) (node (node (lf 139275) (lf 900819985864507403) (lf 7453277332776530870314) (lf 139275)) (node (lf 11216124826914795126800) (lf 8634085131775761973300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 8412724223781565628506) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 7674584199774221926408) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 8781650087062056714310) (lf 1269787)) (node (lf 4362543157) (lf 8486511180285328752694) (lf 4362543157) (lf 4362543157)) (node (lf 14967038151) (lf 1130525561656688652) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 15101075617) (lf 8265123215508996046876) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305052832) (lf 7822320312737077985344) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206689) (lf 1130514568150859812) (lf 15101206689) (lf 15101206689)) (node (lf 3227961) (lf 7305739396888977145876) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3244399) (lf 8560081971703559094304) (lf 1089541)) (node (lf 129205167038635) (lf 7084369478396991160372) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512009) (lf 1026932872743518284) (lf 13490512009) (lf 13490512009)) (node (lf 130307900334251) (lf 7674476113383164837896) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 5436088337) (lf 981890277923356679) (lf 8191183127821809025072) (lf 5436088337)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 1026943868799320160) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 6789194527430081380360) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983818403986) (lf 8043591149838238384156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559979) (lf 7896071256936496496698) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909905947) (lf 1130491477466808342) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 6789122472035066576908) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 7527082324569524437036) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 963875880890449984) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1130500274902138922) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 6272613643467817746454) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 8560226086891635212320) (lf 13221601413)) (node (lf 103915728511147) (lf 8043645206227906461748) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979639883) (lf 981901275455766612) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 6272568599774962565128) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 981896874993221643) (lf 7674737348549831868472) (lf 3557007381)) (node (lf 846777897163571364) (lf 864791192469504054) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15034097864) (lf 128651317084266) (lf 15034097864) (lf 15034097864)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413))) (node (node (lf 103914654638229) (lf 819740902544556060) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1130494776270176282) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7674674273965792755724) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 7527109346167288709164) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 8634112159970596012096) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 1130525564072607792) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 6494019608349008805910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 963864884028997643) (lf 6789194543922755797030) (lf 106507)) (node (lf 8707709976289488486540) (lf 918833287546896436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 981902374027870294) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958118) (lf 8559982879317617229832) (lf 1958118) (lf 1958118))) (node (node (lf 5838921751) (lf 1008926169741606923) (lf 8560172060188781084734) (lf 5838921751)) (node (lf 105015777091751) (lf 8486457137089800208438) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531270608053633044) (lf 1130525561388253192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 8781695088973470040072) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 8486403079600620503068) (lf 1269911) (lf 1269911)) (node (lf 35738356228145) (lf 8634058113476532584506) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913288357382577635406) (lf 1130504672277626912) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3506477) (lf 7231817312605183361044) (lf 3506477) (lf 3506477))) (node (node (lf 15637733541) (lf 8043699245025388494892) (lf 15637733541) (lf 15637733541)) (node (lf 56629748359235) (lf 954873079682203720) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394278) (lf 1130531062570352702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473751) (lf 8560172038198548529174) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 7674728324857902694426) (lf 548875)) (node (lf 1044936279761125512) (lf 8634085127377715462188) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120437257) (lf 1053952272424058952) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1130534363923857512) (lf 15638241481) (lf 15638241481))) (node (node (lf 385035) (lf 1008906378532012043) (lf 7674674290458467172394) (lf 385035)) (node (lf 12886352044) (lf 1026919679543509044) (lf 12886352044) (lf 12886352044)) (node (lf 8117504253868195217548) (lf 1008926171754922074) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603))) (node (node (lf 10404224881745549475850) (lf 8043555121041219354652) (lf 8560289160376162697290) (lf 10404224881745549475850)) (node (lf 12953526455) (lf 8486529194683838267446) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1130491477332590612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 981870489130188828) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8633977051981774651456) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8560117993903508357140) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7305739403486046912544) (lf 1409392645)) (node (lf 128655344107691) (lf 8043600170231632674868) (lf 128655344107691) (lf 128655344107691)) (node (lf 15638012101) (lf 1053954470507790412) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234498250) (lf 6272559592575707807752) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 105560632983563) (lf 7231979461982978293816) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 837769593765707830) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 1053965465624068192) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023639) (lf 7305739390291907379208) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 810733703289798684) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 8633941019886220738618) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 1130500273559961622) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 6789140486433576091660) (lf 3244315) (lf 3244315))) (node (node (lf 10773348923200854310916) (lf 810742499382820908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 8486484164185122619456) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 1130512369530224682) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211591) (lf 7305631311597431685142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 918820090991050763) (lf 6789167521225479897124) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 8633941016587685855284) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 1026937270790029396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 7231799291609604079624) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626131) (lf 112158642372619) (lf 7674755362948341383224) (lf 99516339626131)) (node (lf 846777897163456660) (lf 900819988549009462) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107619411) (lf 1130488177992351752) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 7453376393276635529224) (lf 1810621) (lf 1810621))) (node (node (lf 103914386137229) (lf 8633913981795782049820) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956091) (lf 918836586081779770) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832738461) (lf 1130507970409906202) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8191264172823892541452) (lf 3211559) (lf 3211559))) (node (node (lf 10846928735012479320070) (lf 837764097147093036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 1053947874377547840) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1130511270958104632) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7231952421693516349462) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 94565516541963) (lf 7453313359374526644262) (lf 1155085)) (node (lf 3288719399) (lf 8486457135990288580660) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 8634085150467459645526) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913457) (lf 7231844327605877866504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214780949) (lf 1026943867054456843) (lf 8560226103384309628990) (lf 2214780949)) (node (lf 105015642841239) (lf 8043744286519220420662) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804037) (lf 1130488178260787212) (lf 14832804037) (lf 14832804037)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 1826967) (lf 7896161312436369653788) (lf 1826967) (lf 1826967)) (node (lf 4362592289) (lf 1008908578629353530) (lf 4362592289) (lf 4362592289)) (node (lf 123160269373654) (lf 1130514567882424352) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 12416508041) (lf 8633995055385167888428) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768226848774) (lf 8634040106774604464200) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1130525565414785092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 8191264178321450680342) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1026915280557473836) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532530700077006856) (lf 8043744298613848326220) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630363545429098570) (lf 5903588682303826657288) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 900822184887795723) (lf 7231979454286396899370) (lf 1140957193)) (node (lf 3557187619) (lf 1053941277307781172) (lf 3557187619) (lf 3557187619)) (node (lf 8707854109071898083468) (lf 1035947768579670106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 6789167505832317108232) (lf 1859795) (lf 1859795))) (node (node (lf 10537361555) (lf 774704905331245084) (lf 10537361555) (lf 10537361555)) (node (lf 12953526453) (lf 8634112154473037873206) (lf 12953526453) (lf 12953526453)) (node (lf 1843415) (lf 1130504671472320532) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 7674521151578461880332) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 1026906484464451612) (lf 11208532131) (lf 11208532131)) (node (lf 6644392003) (lf 8412634137495366893632) (lf 6644392003) (lf 6644392003)) (node (lf 15772459235) (lf 1130507971215212582) (lf 15772459235) (lf 15772459235)) (node (lf 3211583) (lf 7305793440084505690132) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 8781478929385495396384) (lf 4630683653)) (node (lf 26941055131685) (lf 8633895980591412068404) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 8412679184486756958292) (lf 14027399305) (lf 14027399305)) (node (lf 9224444022773874507946) (lf 7231790284410349322248) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013707411) (lf 954873077803057163) (lf 8781505964177399201848) (lf 12013707411)) (node (lf 1387139475112869908) (lf 7822284278442500816950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553310987325458780586000) (lf 1035953266137808996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279039888305635340) (lf 7822239228152575868956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 7822320309438543102010) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 1130512368188047382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925))) (node (node (lf 15369281699) (lf 7822239236948668891180) (lf 15369281699) (lf 15369281699)) (node (lf 55531042054213) (lf 8412724209487914467392) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 1130531061228175402) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 8560009908611962896406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 7010591500505180471332) (lf 581639)) (node (lf 130304007577765) (lf 8043681235024925491252) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314784459) (lf 1035944470984310868) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833871) (lf 8191029983444245594120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117110136283269) (lf 1053958868151468043) (lf 8560226100085774745656) (lf 117110136283269)) (node (lf 31339772698647) (lf 8265060179407863906358) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 1130496974085505032) (lf 14698602707) (lf 14698602707)) (node (lf 8523604031) (lf 8781541966586139164680) (lf 8523604031) (lf 8523604031))) (node (node (lf 8117414157133615939732) (lf 8043645193033766928412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732696719620923932718) (lf 8486457139288823463994) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 53332690034767) (lf 1130517866014703642) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 6789077440436839301140) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952352403462) (lf 8633941012189639344172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608643239) (lf 1130525564609478712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 8560117995003019984918) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000834017446539126980612) (lf 918833285130780683) (lf 8781478932684030279718) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8265105214304626065460) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 1026938370301657174) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 8191075019440519381000) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825475607) (lf 125351842578443) (lf 8560199085085080240196) (lf 3825475607)) (node (lf 9076653869361651925142) (lf 963870384271835190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 1130496974353940492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326211) (lf 6789068428839538032652) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 954848890426392604) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421873) (lf 1026922978078392378) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338081) (lf 1130534359092019232) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 6789140490831622602772) (lf 3391797) (lf 3391797))) (node (node (lf 11879620745) (lf 8265096202707324796972) (lf 11879620745) (lf 11879620745)) (node (lf 126457260597442) (lf 8634058121173113978952) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129454243913) (lf 1130525565549002822) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 7453223280784909303834) (lf 155653)) (node (lf 12416589961) (lf 8412679162496524402732) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1008916276150272072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551800392) (lf 1130531063375659082) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112161729912964) (lf 98963563118603) (lf 7674728331454972461094) (lf 112161729912964)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 1053959968065929302) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 6789140484234552836104) (lf 811091) (lf 811091))) (node (node (lf 3825475593) (lf 128651317035019) (lf 8191264204709729747014) (lf 3825475593)) (node (lf 35737953558581) (lf 981884781841825846) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 1130512367516958732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 7674512144379207122956) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516209168) (lf 8486466129995403804700) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115288670369) (lf 1053944575842664506) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305041) (lf 1130507971080994852) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 6789194534027151147028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8191120068630932701216) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1053936878321745964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 1008918474234003532) (lf 14027399367) (lf 14027399367)) (node (lf 131407546245323) (lf 7231754255613330292744) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 7010591507102250238000) (lf 3288473609)) (node (lf 12148170915) (lf 7822257256844736544822) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 8191120055436793167880) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073885339) (lf 7379508363183486566428) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 100064014762038) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843401) (lf 1130525562193559572) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 7305604284502109274124) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1053928082228723740) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 8043744292016778559552) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 8560226080294565445652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8560172043696106668064) (lf 13221568645)) (node (lf 1351106279510458380) (lf 7379562419573154644020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 8265123246295321624660) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 5682272789415183171592) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 109958679560203) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 99517816152213) (lf 8486367065097252634678) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 1053968764158951526) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056411) (lf 8191210127429340741640) (lf 2056411) (lf 2056411))) (node (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 900822188511789114) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 1130534358420930582) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 7231952416195958210572) (lf 3277089) (lf 3277089))) (node (node (lf 12148056197) (lf 819749697698054188) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 8634103152771341254720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070777794724) (lf 1130512369932877872) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244363) (lf 6789149499130388987926) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286603) (lf 7453340379872779288612) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 7896125296833490157620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173263995074) (lf 8412697199984778100822) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040935654) (lf 7231817306008113594376) (lf 16040935654) (lf 16040935654))) (node (node (lf 954862087519248516) (lf 1026938369496236043) (lf 7305793463174249873470) (lf 954862087519248516)) (node (lf 65424633159703) (lf 8043735279319965663286) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922681647172) (lf 1130512367248523272) (lf 186922681647172) (lf 186922681647172)) (node (lf 925793) (lf 8781587002582412951560) (lf 925793) (lf 925793))) (node (node (lf 1319063) (lf 864776898818342940) (lf 1319063) (lf 1319063)) (node (lf 12953575607) (lf 963872583295090746) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451407) (lf 1130494776672829472) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 8559964871516177481748) (lf 3375405) (lf 3375405))) (node (node (lf 11879637157) (lf 900814491930394668) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167501956) (lf 7896161336625625464904) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 1130514569895690302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7305793441184017317910) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3359079) (lf 7305739400187512029210) (lf 548871)) (node (lf 828759099600830600) (lf 8634058105779951190060) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 1035937872975020104) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 1130534362313244752) (lf 1908967) (lf 1908967))) (node (node (lf 139271) (lf 954863182198259723) (lf 7010591503803715354666) (lf 139271)) (node (lf 91882494649641645491191824) (lf 1008905280094470196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130306155323533) (lf 8486511200076538052698) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 6789149491433807593480) (lf 2056439) (lf 2056439))) (node (node (lf 32437539397651) (lf 7527046286976412385308) (lf 8191291228506517274698) (lf 32437539397651)) (node (lf 1405158271937331252) (lf 8634085132875273601078) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14967038103) (lf 1130534357749841932) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 5903633720499123699724) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 8412697168098940895260) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 7896107289032050409536) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714698912) (lf 1130517866685792292) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277113) (lf 7453313349478921994260) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3285391) (lf 8781442900588476366880) (lf 872488965)) (node (lf 129205167022243) (lf 7379517383576880857140) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595147913) (lf 1026932873683042380) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900137643) (lf 5534689829625983565832) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5436219409) (lf 1053947873035026439) (lf 8781478938181588418608) (lf 5436219409)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 8634112177562782056544) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 8191147077034557440008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 8412526031313100505116) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 7010483400919983849484) (lf 3522841) (lf 3522841))) (node (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 963875881829974080) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 1130504672948715562) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 6789122477532624715798) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 8781587015776552484896) (lf 11074183301)) (node (lf 97318390292621) (lf 8265006135112823734324) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 8412724220483030745172) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 6493929528659879837704) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5704491029) (lf 1008918473160097803) (lf 8191246182614638837816) (lf 5704491029)) (node (lf 846777897163571348) (lf 7527172402059630149686) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 8191237149027105013768) (lf 2056381) (lf 2056381))) (node (node (lf 121506840682645) (lf 7084387479601361141788) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 8412634134196832010298) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1130496975293464602) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 8191183108030599725068) (lf 3227941) (lf 3227941))) (node (node (lf 125906229436549) (lf 8043618180232095678508) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 1035933474928508992) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1130531061630828592) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 6789167513528898502678) (lf 3490125) (lf 3490125)))) (node (node (node (lf 221195) (lf 981879282806915079) (lf 7010591501604692099110) (lf 221195)) (node (lf 8707709974640019669132) (lf 918833288486420532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 981902374967394390) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040935654) (lf 6125039683181291503624) (lf 16040935654) (lf 16040935654))) (node (node (lf 10256777044238822162438) (lf 1026940568519524363) (lf 8781532989073698357310) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 8634031089679745056822) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681532436) (lf 1130534357481406472) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195139) (lf 5534689831825006821388) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 900805694897848348) (lf 1564827) (lf 1564827)) (node (lf 35738356228129) (lf 981886980865081402) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321435) (lf 1130507970812559392) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 7305604288900155785236) (lf 3522861) (lf 3522861))) (node (node (lf 12416589991) (lf 8265060173910305767468) (lf 12416589991) (lf 12416589991)) (node (lf 56630687899719) (lf 954873080621727816) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1130534361105285182) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490135) (lf 7674737329858134196246) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3178857) (lf 8560172040397571784730) (lf 286739)) (node (lf 1044936280432230536) (lf 1008900882047959084) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259970569) (lf 109959619412040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908937) (lf 5460866824533992112136) (lf 1908937) (lf 1908937))) (node (node (lf 647175) (lf 100063074762763) (lf 8191183124523274141738) (lf 647175)) (node (lf 1466419) (lf 1035926877858742324) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1026940569324912730) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 8191102041038283653128) (lf 2056419) (lf 2056419))) (node (node (lf 10404368996933625331722) (lf 8264916049926136627228) (lf 8560289163674697580624) (lf 10404368996933625331722)) (node (lf 12953526455) (lf 8634103147273783115830) (lf 12953526455) (lf 12953526455)) (node (lf 15101255893) (lf 1130493676355878932) (lf 15101255893) (lf 15101255893)) (node (lf 3326221) (lf 7010438364923710062604) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 1008892085954936860) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 900825486107148352) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1130496976098770982) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 8781478922788425629716) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 7674674284960909033504) (lf 2483134469)) (node (lf 1053944578930204834) (lf 8264961099116549947444) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490495625) (lf 1053954471447314508) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498218) (lf 6493920521460625080328) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 105561572507655) (lf 7305766438277950718008) (lf 1812127763)) (node (lf 1482805) (lf 837769594705231926) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 1053965466563592288) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023607) (lf 7453313342881852227592) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 864793390553235514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 1130504671606538262) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 7453223273088327909388) (lf 3277083) (lf 3277083))) (node (node (lf 10773348927598900822020) (lf 6863008545114027376684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734143692867) (lf 8634058116775067467840) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 1130514568553513002) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 7453205264187376533526) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 7453250307880231714852) (lf 73735)) (node (lf 130303739125925) (lf 864790092018352180) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291233317385788735498) (lf 1026937271729553492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 7305586267904576503816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 963886874261880843) (lf 8191264197013148352568) (lf 117110136283283)) (node (lf 1499191) (lf 900819989488533558) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1130491476527284232) (lf 14698586323) (lf 14698586323)) (node (lf 137454792966332) (lf 7674737322161552801800) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 121506572181645) (lf 837755300114546716) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956087) (lf 918836587021303866) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265136760400524181660) (lf 1130511268944838682) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227943) (lf 8560199054298754662412) (lf 3227943) (lf 3227943))) (node (node (lf 10847144907794593103878) (lf 7379562415175108132908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 105561572900928) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 1130512370469748792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 7305739397988488773654) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217805837) (lf 94566456066059) (lf 7674674288259443916838) (lf 42334217805837)) (node (lf 4228259887) (lf 954862084565925940) (lf 4228259887) (lf 4228259887)) (node (lf 12248998395249496195084) (lf 1008923971792142422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211025) (lf 7305631303900850290696) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675913) (lf 1053965465221333003) (lf 7674737355146901635140) (lf 1543675913)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803989) (lf 1130491476795719692) (lf 14832803989) (lf 14832803989)) (node (lf 3285391) (lf 6124985642184786214924) (lf 3285391) (lf 3285391))) (node (node (lf 1827007) (lf 8043735265026314502172) (lf 1827007) (lf 1827007)) (node (lf 35737953509409) (lf 1008908579568877626) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843297) (lf 1130517866417356832) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 15637880999) (lf 918828889500385324) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821735768159698950) (lf 963880278936961096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 8560226081394077073430) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 8781388857392947822624) (lf 1204357)) (node (lf 58827026571307) (lf 1026915281496997932) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455614661) (lf 8265105227498765598796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098538) (lf 6051162634893771505672) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 954865381221548043) (lf 7674728333653995716650) (lf 2214731789)) (node (lf 3959873587) (lf 98964503134260) (lf 3959873587) (lf 3959873587)) (node (lf 5436465227) (lf 1035947769519194202) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7231889363602151653384) (lf 1859763) (lf 1859763))) (node (node (lf 12550643867) (lf 774704906270769180) (lf 12550643867) (lf 12550643867)) (node (lf 1515701) (lf 1035927977370370102) (lf 1515701) (lf 1515701)) (node (lf 1761481) (lf 1130507970007253012) (lf 1761481) (lf 1761481)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 1026906485403975708) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 918839885556187200) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 8191237155624174780436) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 7305766425083811184672) (lf 4630814725)) (node (lf 26941055131661) (lf 819754095744565300) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 8486466160781729382484) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726117) (lf 7305577260705321746440) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 981894675969933323) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7896071254737473241142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 1035953267077333092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023657) (lf 8781478916191355863048) (lf 2023657) (lf 2023657))) (node (node (lf 1279038238836817932) (lf 7896026204447548293148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1130514567211335702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 8191120057635816423436) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436579) (lf 8043600165833586163756) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734143692805) (lf 8634085138372831739968) (lf 46734143692805) (lf 46734143692805)) (node (lf 1062977070778040516) (lf 1130534359763107882) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457353) (lf 8781370837496880168982) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 85769423388683) (lf 7231952429390097743908) (lf 1122313)) (node (lf 103915728511117) (lf 8412616116499787612212) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314768067) (lf 1053958868554301524) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 8559964864919107715080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810733704834072708) (lf 116555749425163) (lf 8781587028970692018232) (lf 810733704834072708)) (node (lf 34638307680279) (lf 8486421108292781178934) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569923) (lf 1130500272620437512) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 7674755336560062316552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414157133615939724) (lf 8265006121918684200988) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719620923899950) (lf 954865383100809274) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7010438369321756573716) (lf 3162411) (lf 3162411))) (node (node (lf 12282290339) (lf 864785693971841068) (lf 12282290339) (lf 12282290339)) (node (lf 7822338331541218279556) (lf 8412634141893413404744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 1130531062167699512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 8781478923887937257494) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293049477) (lf 954862082686615563) (lf 7231979452087373643814) (lf 95118293049477)) (node (lf 7449468971) (lf 8412679166894570913844) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 1026938371241181270) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454063665) (lf 8560009900915381501960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825393673) (lf 125352782102539) (lf 8191291225207982391364) (lf 3825393673)) (node (lf 9076626847213796245654) (lf 8265123229802647207990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 954848891365916700) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389105) (lf 8634112156672061128762) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510223393) (lf 1130494776941264932) (lf 6510223393) (lf 6510223393)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565))) (node (node (lf 15637815461) (lf 954857686519414828) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575462789314) (lf 981894677446475848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454227529) (lf 1130531063107223622) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342687) (lf 7231844337501482516506) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 6789149501329412243482) (lf 286725)) (node (lf 15637881009) (lf 963864885774172204) (lf 15637881009) (lf 15637881009)) (node (lf 57729259987013) (lf 1026930673720262728) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257893) (lf 1130534361910591562) (lf 15638257893) (lf 15638257893))) (node (node (lf 112161730035853) (lf 98964502642699) (lf 7674737338654227218470) (lf 112161730035853)) (node (lf 62126769446957) (lf 981883682330198068) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 1053959969005453398) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7231862342004387381256) (lf 811059) (lf 811059))) (node (node (lf 1261038684136980500) (lf 8456634379) (lf 8781560015069509140550) (lf 1261038684136980500)) (node (lf 3825655861) (lf 981884782781349942) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 1130514566540247052) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 12953329821) (lf 963856089681149980) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118384) (lf 102263038017594) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101304993) (lf 1130511269615927332) (lf 15101304993) (lf 15101304993)) (node (lf 3408183) (lf 7010591491709087449108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3506539) (lf 8781415878990712094752) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1053936879261270060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455614601) (lf 1008918475173527628) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407546245291) (lf 7305541231908302716936) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 102262098051083) (lf 7305739412282139934768) (lf 5435957257)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 6375989323) (lf 8634103170363527299168) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 8560054936911655288840) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 7527082315773431414812) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629402) (lf 7379562422871689527354) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159665344712) (lf 1130534358286712852) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293463) (lf 7453178237092054122508) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 1053928083168247836) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8265105220901695832128) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 1130531060959739942) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359043) (lf 8781343815899115896854) (lf 3359043) (lf 3359043)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7674737335355692335136) (lf 10000375941)) (node (lf 1351104630041640972) (lf 7822284277342989189172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50032947060803) (lf 8634058127770183745620) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 5903633718300100444168) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 954875276826345483) (lf 8781532985775163473976) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8633941017687197483062) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 1053968765098475622) (lf 14027423944) (lf 14027423944)) (node (lf 2056379) (lf 7305793433487435923464) (lf 2056379) (lf 2056379))) (node (node (lf 121506572230805) (lf 8633895967397272535068) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559197) (lf 7822338323837052616762) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 1130491477735243802) (lf 14832853197) (lf 14832853197)) (node (lf 3522851) (lf 7305739392490930634764) (lf 3522851) (lf 3522851))) (node (node (lf 15369412773) (lf 819749698637578284) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 1026926275673751616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 8191102048734865047574) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13490004101) (lf 918828887084204043) (lf 8781559996377811468324) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 8412634130898297126964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128657491845314) (lf 8486484176279750525014) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040935654) (lf 7674539163777948139528) (lf 16040935654) (lf 16040935654))) (node (node (lf 1237015) (lf 117655261069323) (lf 7453367415764194721854) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8265096208204882935862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681647124) (lf 1130514566271811592) (lf 186922681647124) (lf 186922681647124)) (node (lf 925761) (lf 8560289124092278980616) (lf 925761) (lf 925761))) (node (node (lf 1564833) (lf 7822320292945868685340) (lf 1564833) (lf 1564833)) (node (lf 105565935583414) (lf 8265123232001670463546) (lf 105565935583414) (lf 105565935583414)) (node (lf 69825364418639) (lf 1130496975696117792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440941) (lf 6789095454835348815892) (lf 3440941) (lf 3440941))) (node (node (lf 12416508069) (lf 7822338316140471222316) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8043735289215570313288) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1130517868430622782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 7453367393773962166294) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 7674674281662374150170) (lf 155659)) (node (lf 1044936280432230564) (lf 8412724198492798189612) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259986953) (lf 1035937873914544200) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1130531064717836382) (lf 15638241481) (lf 15638241481))) (node (node (lf 385041) (lf 963870381587218443) (lf 7231952432688632627242) (lf 385041)) (node (lf 11216124835161333678096) (lf 1008905281033994292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886822541) (lf 8634085152666482901082) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 50029725442067) (lf 7822194192156302082076) (lf 8560226109981379395658) (lf 50029725442067)) (node (lf 106115288719541) (lf 1008906379606097974) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430036119) (lf 1130485979774369812) (lf 14430036119) (lf 14430036119)) (node (lf 3244301) (lf 6051207673089068548108) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531868) (lf 8486484144393913319452) (lf 123158188531868) (lf 123158188531868)) (node (lf 869298094524989600) (lf 8043681241621995257920) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859683) (lf 1130525563267301412) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7674674278363839266836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 7010591498306157215776) (lf 2483101701)) (node (lf 102266125508770) (lf 7822239241346715402292) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027399365) (lf 1035940071998275660) (lf 14027399365) (lf 14027399365)) (node (lf 131407411765419) (lf 5682263782215928414216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 1053947873035026443) (lf 7231979457584931782704) (lf 1204243)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 1035951067114553440) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7010591485112017682440) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 8412580091001303466042) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1130494776001740822) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7231844329804901122060) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 1130507971483648042) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 7010483406417541988374) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 837755296490422283) (lf 8781695102167609573408) (lf 13221666949)) (node (lf 130304007577771) (lf 8412580087702768582708) (lf 130304007577771) (lf 130304007577771)) (node (lf 99739700883462732043010058) (lf 1008922872280514644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 6789077433839769534472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5704687637) (lf 1053954470104891403) (lf 8560181064089500958776) (lf 5704687637)) (node (lf 828761849185206420) (lf 8265042165009354391606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 8560172030501967134728) (lf 1941725) (lf 1941725))) (node (node (lf 103914654638221) (lf 7896044218846057807900) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 8486421110491804434490) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130500273828397082) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 8781478918390379118604) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 8633913990591875072044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 1035933475868033088) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 1130534360165761072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539277) (lf 8781415873493153955862) (lf 3539277) (lf 3539277)))) (node (node (node (lf 352267) (lf 1008900880973791243) (lf 7231952430489609371686) (lf 352267)) (node (lf 8707709976289488437388) (lf 7896161325630509187124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 8412724221582542372950) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 6789122469836043321352) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905047) (lf 1053962166686400523) (lf 7674737351848366751806) (lf 14429905047)) (node (lf 101717107859607) (lf 954863184077553718) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 1130484879725854732) (lf 14295916741) (lf 14295916741)) (node (lf 3219847) (lf 5682263784414951669772) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 900805695837372444) (lf 1826971) (lf 1826971)) (node (lf 35738356162593) (lf 981886981804605498) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321431) (lf 1130511269347491872) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 6789122476433113088020) (lf 3178801) (lf 3178801))) (node (node (lf 11879637129) (lf 8412634126500250615852) (lf 11879637129) (lf 11879637129)) (node (lf 98530627489893313900199942) (lf 8043744296414825070664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1130514570298343492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 8560181045397803286550) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3211625) (lf 8560226083593100328986) (lf 548883)) (node (lf 1044936280432214152) (lf 1008900882987483180) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874249) (lf 8412670172889455689804) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 5534653800828964536328) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 100064014286859) (lf 8560118005998136262698) (lf 647215)) (node (lf 3691421747) (lf 1035926878798266420) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1026940570264436826) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426366930954) (lf 8412490002516081475612) (lf 8781695136252470034526) (lf 10404369013426366930954)) (node (lf 1515703) (lf 1026920778115612726) (lf 1515703) (lf 1515703)) (node (lf 1761493) (lf 1130496974890811412) (lf 1761493) (lf 1761493)) (node (lf 3162383) (lf 7231799293808627335180) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 1008892086894460956) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 900825487046672448) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 7231979442191768993812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 8191183119025716002848) (lf 4630618117)) (node (lf 128655344099490) (lf 8412535051706494795828) (lf 128655344099490) (lf 128655344099490)) (node (lf 128106595131529) (lf 112158642667596) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 6789068426640514777096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 105561572507659) (lf 7674701319752812838968) (lf 10134659219)) (node (lf 31339638464533) (lf 7379562420672666271798) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 123153758945376) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 7674674271766769500168) (lf 16577781975) (lf 16577781975))) (node (node (lf 10477894764999764770828) (lf 7084369465202851627036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224218816401005428890) (lf 864793391492759610) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1130507970141470742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 6789149493632830849036) (lf 3293467) (lf 3293467))) (node (node (lf 11611185315) (lf 7084369473998944649260) (lf 11611185315) (lf 11611185315)) (node (lf 46734412161093) (lf 981890279399964736) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 1130517867088445482) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 7674566193072293806102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 963856087935844363) (lf 8191120070829955956772) (lf 188423)) (node (lf 130303739125901) (lf 864790092957876276) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410282221763) (lf 8634112170965712289876) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574799) (lf 7453160220494521352200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626117) (lf 981901273039798283) (lf 8560199078488010473528) (lf 99516339626117)) (node (lf 34638441930791) (lf 7822338321638029361206) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 8191246156226359771144) (lf 8523735135) (lf 8523735135))) (node (node (lf 6936696433977169445004) (lf 837755301054070812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216705591) (lf 7896161328929044070458) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1130512368456482842) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8781559983183671934988) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912192639614982) (lf 8043645201829859950636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 7896125307828606435400) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 1130514569493037112) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7674674279463350894614) (lf 3342673) (lf 3342673)))) (node (node (node (lf 80999653353768227677749252) (lf 819754091852234763) (lf 8191183122324250886182) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 954862085505450036) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104460) (lf 1008923972731666518) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584210993) (lf 7453205256490795139080) (lf 7584210993) (lf 7584210993))) (node (node (lf 3825393685) (lf 123152819290123) (lf 8560181070686570725444) (lf 3825393685)) (node (lf 7010591510958326464662) (lf 8486466144289054965814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1130493675819008012) (lf 14295802005) (lf 14295802005)) (node (lf 3293443) (lf 6272559594774731063308) (lf 3293443) (lf 3293443))) (node (node (lf 999903581619568790) (lf 8412670146501176623132) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4362477601) (lf 8634103149472806371386) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 1130525562998865952) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 8191075026037589147668) (lf 3326257) (lf 3326257))) (node (node (lf 15637733513) (lf 918828890439909420) (lf 15637733513) (lf 15637733513)) (node (lf 127008023060679) (lf 963880279876485192) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 1130514570432561222) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539291) (lf 8781650060673777647638) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 6272640670563140157472) (lf 1335429)) (node (lf 58827831877675) (lf 8634112148975479734316) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 8412679180088710447180) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545428901930) (lf 6272523563778688778248) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 963872580610506763) (lf 7674737340853250474026) (lf 3288473613)) (node (lf 3959840803) (lf 7084387493895012302902) (lf 3959840803) (lf 3959840803)) (node (lf 5436465223) (lf 1053962167089184858) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691))) (node (node (lf 14698127515) (lf 6715425576528734748700) (lf 14698127515) (lf 14698127515)) (node (lf 1581241) (lf 1035927978309894198) (lf 1581241) (lf 1581241)) (node (lf 15101239497) (lf 1130511268542185492) (lf 15101239497) (lf 15101239497)) (node (lf 3293455) (lf 6789095450437302304780) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 8634112140179386712092) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8634031095177303195712) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 8560172037099036901396) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8191210140623480274976) (lf 9463472261)) (node (lf 24741897609229) (lf 819754096684089396) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 8634040113371674230868) (lf 15638012041) (lf 15638012041)) (node (lf 15906726093) (lf 7453151213295266594824) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 1008916274136809483) (lf 7453367412465659838520) (lf 10403111059)) (node (lf 1387139475112755220) (lf 8043645207327418089526) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298487312) (lf 1053967664647323748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1908921) (lf 7231979435594699227144) (lf 1908921) (lf 1908921))) (node (node (lf 1279039888305586188) (lf 8043600157037493141532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 8265042167208377647162) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130517865746268182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 6789194529629104635916) (lf 3490077) (lf 3490077))) (node (node (lf 12148121765) (lf 8412535047308448284716) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 1008911877164236864) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040484) (lf 1130504673351368752) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490121) (lf 6272631657866327261206) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1140924421) (lf 85770362912779) (lf 7674674287159932289060) (lf 1140924421)) (node (lf 130304007577741) (lf 900818889037381684) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860459299010) (lf 1053958869493825620) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438324271) (lf 8781325793804024987656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954848892909928580) (lf 116556688949259) (lf 8560289150480558047288) (lf 954848892909928580)) (node (lf 30239992635415) (lf 918834387058524214) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1130504670667014152) (lf 14698569875) (lf 14698569875)) (node (lf 1040497) (lf 8560199052099731406856) (lf 1040497) (lf 1040497))) (node (node (lf 8117414155484147122316) (lf 8412580074508629049372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070832541742) (lf 954865384040333370) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701911) (lf 1130531060154433562) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7231799298206673846292) (lf 3195179) (lf 3195179))) (node (node (lf 15503515811) (lf 864785694911365164) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 8486421118188385828936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1130534360702631992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 7231979443291280621590) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112711552966797) (lf 963869282075574283) (lf 7305766428382346068006) (lf 112711552966797)) (node (lf 4228243495) (lf 963869283820683316) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 8634112172065223917654) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 8781370829800298774536) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214764553) (lf 126451354222603) (lf 8560226106682844512324) (lf 2214764553)) (node (lf 9076653869361651826838) (lf 8412697182392592056374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1130504670935449612) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 7231790286609372577804) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293661) (lf 8043744272225569259548) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 1035930176393625658) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321437) (lf 1130496975964553252) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 6789149498030877360148) (lf 3473717) (lf 3473717))) (node (node (lf 12416491657) (lf 954857687458938924) (lf 12416491657) (lf 12416491657)) (node (lf 126458200129735) (lf 981894678385999944) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551800420) (lf 1130534361642156102) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3514795) (lf 7305631313796454940698) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 7453250302382673575962) (lf 548869)) (node (lf 15637815433) (lf 963864886713696300) (lf 15637815433) (lf 15637815433)) (node (lf 40136939708425) (lf 1026930674659786824) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257893) (lf 1130525566220091472) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828892453707908) (lf 864791188308672523) (lf 6789194546121779052586) (lf 918828892453707908)) (node (lf 11215908654132681342992) (lf 981883683269722164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323589) (lf 117656200806486) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987))) (node (node (lf 1261038684136964104) (lf 6641602571436743295004) (lf 8560226107782356140102) (lf 1261038684136964104)) (node (lf 4362543159) (lf 8412724203990356328502) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 1130517865075179532) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 8559955859918876213260) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 963856090620674076) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305118368) (lf 7527172407557188288576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 1130512369127571492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106663500726404) (lf 3539307) (lf 7674638256163890004000) (lf 106663500726404)) (node (lf 90068884532267569981440010) (lf 94566456623148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012103) (lf 8486529206778466173004) (lf 15638012103) (lf 15638012103)) (node (lf 130307900334283) (lf 7453115184498247565320) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 7674674293757002055728) (lf 3288604689)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 1026943867859796064) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 8781415865796572561416) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 7896017197248293535772) (lf 14698373275) (lf 14698373275)) (node (lf 1414162721943142426) (lf 7822284280641524072506) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 1130488178931875862) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 6125039685380314759180) (lf 3408153) (lf 3408153))) (node (node (lf 12013887651) (lf 85770363600924) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8412679173491640680512) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 6125039690877872898070) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 8560181050895361425440) (lf 11074117765)) (node (lf 97318390292645) (lf 7896071253637961613364) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 981901274516242516) (lf 58829979623499) (lf 58829979623499)) (node (lf 1067481769849749676) (lf 6051207670890045292552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 963882476215304203) (lf 7453376419664914595896) (lf 1220629)) (node (lf 103915996881045) (lf 864791191529979958) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097868) (lf 126452293828710) (lf 15034097868) (lf 15034097868)) (node (lf 2056429) (lf 7453367386077380771848) (lf 2056429) (lf 2056429))) (node (node (lf 88521223348365) (lf 819740901605031964) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 7896125300132025040954) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1130493676758532122) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 7453313345080875483148) (lf 3178789) (lf 3178789))) (node (node (lf 15369281669) (lf 7084387488397454164012) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115943860034904068) (lf 1026926276613275712) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 1130517867491098672) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375437) (lf 8781397859094644441110) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13422895236) (lf 954857684640038923) (lf 6789167522324991524902) (lf 13422895236)) (node (lf 8707655931444491223180) (lf 8486421107193269551156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8634058128869695373398) (lf 1679437) (lf 1679437)) (node (lf 1958122) (lf 8191047997842755108872) (lf 1958122) (lf 1958122))) (node (node (lf 5838659603) (lf 117656200593419) (lf 7674728344649111994430) (lf 5838659603)) (node (lf 101717107957911) (lf 8412670160794827784246) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 1130517864806744072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 794689) (lf 8781650052977196253192) (lf 794689) (lf 794689))) (node (node (lf 1826977) (lf 8412616103305648078876) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 8486484160886587736122) (lf 1581121) (lf 1581121)) (node (lf 12913288357932669026382) (lf 1130500274231050272) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3457325) (lf 7010456383720266088468) (lf 3457325) (lf 3457325))) (node (node (lf 11208532105) (lf 7896125292435443646508) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 8634031099575349706824) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394310) (lf 1130525565012131902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 7674728322658879438870) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 8191183115727181119514) (lf 286731)) (node (lf 1044931881714614408) (lf 8486511174787770613804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874309) (lf 1053952271484534856) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908965) (lf 1130534363252768862) (lf 1908965) (lf 1908965))) (node (node (lf 647185) (lf 981884780365135883) (lf 7305739408983605051434) (lf 647185)) (node (lf 12953460909) (lf 1026919678603984948) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1008926170815397978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 7895981168451274506268) (lf 8781587038866296668234) (lf 50031738724379)) (node (lf 12416639157) (lf 1008906380545622070) (lf 12416639157) (lf 12416639157)) (node (lf 16577650839) (lf 1130488178797658132) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 6272568601973985820684) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 981870488190664732) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130531060825522212) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8191183112428646236180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 7231952427191074488352) (lf 4630585349)) (node (lf 128654404575394) (lf 7896026217641687826484) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455598217) (lf 1035940072937799756) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 5903624711100845686792) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 105560632983559) (lf 7305766433879904206896) (lf 1543675923)) (node (lf 12550824083) (lf 8633913996089433210934) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1035951068054077536) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 7231952413996934955016) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 810733702350274588) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029098) (lf 8486367067296275890234) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 1130496975025029142) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 7305631306099873546252) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 810742498443296812) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 1130511270018580522) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 7231844335302459260950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 900805692213133323) (lf 6789149506826970382372) (lf 13221798021)) (node (lf 103915460059301) (lf 8486367063997741006900) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291179273090748661770) (lf 1008922873220038740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 7010438362724686807048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801187861) (lf 112157702848523) (lf 8781541992974418231352) (lf 46732801187861)) (node (lf 846776247694688404) (lf 8633977046484216512566) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6107603027) (lf 1130485978969063432) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 8781532959386884407304) (lf 1941693) (lf 1941693))) (node (node (lf 121506840682637) (lf 8043618171436002656284) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 8633995063081749282874) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 1130504671874973722) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7453340366678639755276) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 837764096207568940) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1053947873438023744) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780423) (lf 1130507972423172152) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 7010591492808599076886) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 1053936877918584843) (lf 7305739406784581795878) (lf 614411)) (node (lf 3288719403) (lf 8412670159695316156468) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 8486511197877514797142) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7010483398720960593928) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117659959222418) (lf 119854284357643) (lf 8560181067388035842110) (lf 117659959222418)) (node (lf 135802102669463) (lf 954863185017077814) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916693) (lf 1130485979237498892) (lf 14295916693) (lf 14295916693)) (node (lf 3227907) (lf 5903624713299868942348) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 8412634117704157593628) (lf 1564823) (lf 1564823)) (node (lf 4362592305) (lf 8412724206189379584058) (lf 4362592305) (lf 4362592305)) (node (lf 14967070935) (lf 1130512368859136032) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 15637815463) (lf 8486421102795223040044) (lf 15637815463) (lf 15637815463)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1130517868833275972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7674755344256643710998) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3228009) (lf 6125057710773940551712) (lf 548899)) (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 954875278705459276) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61030076604459) (lf 5682227753418909384712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9961593105863934033926) (lf 864793387331960843) (lf 8781478934883053535274) (lf 9961593105863934033926)) (node (lf 3959857203) (lf 1053941276368257076) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 8634112174264247173210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426299748362) (lf 8486276978811053899804) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953526453) (lf 1026920779055136822) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 1130500273425743892) (lf 15101255881) (lf 15101255881)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 8486529180390187106332) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570650179) (lf 7822338327135587500096) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 1130504672680280102) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 8781505944386189901844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 8560118000500578123808) (lf 2483200005)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 8043744303011894837332) (lf 15638077641) (lf 15638077641)) (node (lf 9224435015574619766954) (lf 7010429355525432049672) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 918844280247222283) (lf 8191210153817619808312) (lf 10403094675)) (node (lf 1387139475112869924) (lf 7527136373262611120182) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192777) (lf 8634112179761805312100) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 8191183105831576469512) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635348) (lf 7379517370382741323804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227823600260169882) (lf 7527172404258653405242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1130511268676403222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 6789167508031340363788) (lf 3326235) (lf 3326235))) (node (node (lf 12148056227) (lf 7527091331768779194412) (lf 12148056227) (lf 12148056227)) (node (lf 55530505183301) (lf 981890280339488832) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 1130525563669954602) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293511) (lf 8191075027137100775446) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 6789194542823244169252) (lf 319495)) (node (lf 97318390243469) (lf 7527172400960118521908) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 1035944470044786772) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 7674521149379438624776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136348821) (lf 1008922871206674443) (lf 8191291218610912624696) (lf 117110136348821)) (node (lf 34638441930775) (lf 8043699250522946633782) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 8560181037701221892104) (lf 8523735103) (lf 8523735103))) (node (node (lf 8117288054694580748428) (lf 7822284264148849655836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732417495893935570990) (lf 8265096210403906191418) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690034775) (lf 1130514567479771162) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 5903633724897170210836) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912193109417990) (lf 8265006130714777223212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 8043699260418551283784) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643271) (lf 1130517868027969592) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 8191183113528157863958) (lf 3375445) (lf 3375445)))) (node (node (node (lf 81000833945388945089052676) (lf 900818886352863243) (lf 8560118003799113007142) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8043744285419708792884) (lf 3154468903) (lf 3154468903)) (node (lf 1495237412451287052) (lf 8486529212276024311894) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 7674566185375712411656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214780937) (lf 123153758814219) (lf 7674755369545411149892) (lf 2214780937)) (node (lf 9076653869361651925158) (lf 963870383332311094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 1026922977138868282) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332689952801) (lf 1130531060557086752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 8560009907512451268628) (lf 3375413) (lf 3375413))) (node (node (lf 12416589989) (lf 7896161321232462676012) (lf 12416589989) (lf 12416589989)) (node (lf 117661167575234) (lf 8265123239698251857992) (lf 117661167575234) (lf 117661167575234)) (node (lf 57731273498697) (lf 1130517868967493702) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 6789122479731647971354) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 6789149504627947126816) (lf 1597573)) (node (lf 58827831894059) (lf 1035922479812231212) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147973) (lf 8412697194487219961932) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630361895557480490) (lf 6493884492663606050824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 981886979388424203) (lf 8560199070791429079082) (lf 5435957261)) (node (lf 12282405043) (lf 7379535399074901999670) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 1053962168028708954) (lf 6376005711) (lf 6376005711)) (node (lf 1126035161941164210) (lf 7453250292487068925960) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 102814874558611) (lf 6862999529118679597084) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1053942375879884854) (lf 1531963) (lf 1531963)) (node (lf 1843413) (lf 1130512368053829652) (lf 1843413) (lf 1843413)) (node (lf 3326223) (lf 7010456379322219577356) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 1035913683719208988) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 954868681635692608) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1130514568285077542) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 7305793446681575456800) (lf 10000343173)) (node (lf 26941055082509) (lf 8633913994989921583156) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 963886876006727764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 7674512142180183867400) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 1026930672914726923) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 101716973740197) (lf 8265006136212335362102) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 1053967665586847844) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16510681272) (lf 7305766411889671651336) (lf 16510681272) (lf 16510681272))) (node (node (lf 88521223397525) (lf 8264961085922410414108) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107357) (lf 8633977048683239768122) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1130525562327777302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 7453277316283856453644) (lf 3522845) (lf 3522845))) (node (node (lf 11611185285) (lf 8486322023603420708908) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128261) (lf 1008911878103760960) (lf 46734412128261) (lf 46734412128261)) (node (lf 1044961022799544484) (lf 1130507971886301232) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162443) (lf 6493992586751244533782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899020805) (lf 837764092583575559) (lf 8191183121224739258404) (lf 4899020805)) (node (lf 103915460010125) (lf 900818889976905780) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656552321218) (lf 116556689178708) (lf 128656552321218) (lf 128656552321218)) (node (lf 110621361578709332299202606) (lf 5903651732698609958920) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519248530) (lf 981902372551442443) (lf 8781650079365475319864) (lf 954862087519248530)) (node (lf 34638307581975) (lf 918834387998048310) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1130507969201946632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040481) (lf 8191291192222633558024) (lf 1040481) (lf 1040481))) (node (node (lf 8117414157133615890572) (lf 8633941003393546321948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405495) (lf 8043744288718243676218) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 1130534358689366042) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 7305586274501646270484) (lf 3244331) (lf 3244331))) (node (node (lf 15503646887) (lf 7527172396562072010796) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 918844282663174216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288199) (lf 1130511271360757822) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 8191210135125922136086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 94568470126724) (lf 981883680853491723) (lf 8191210143922015158310) (lf 94568470126724)) (node (lf 7449468967) (lf 963869284760207412) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 1035945569556414550) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 3825475605) (lf 126452293746699) (lf 8560289157077627813956) (lf 3825475605)) (node (lf 9076653868811560468630) (lf 8486484158687564480566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1130507969470382092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7305577262904345001996) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 8265105201110486532124) (lf 4362346513) (lf 4362346513)) (node (lf 106115691323553) (lf 1035930177333149754) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321425) (lf 1130500274499485732) (lf 15101321425) (lf 15101321425)) (node (lf 3506485) (lf 6789167512429386874900) (lf 3506485) (lf 3506485))) (node (node (lf 15637880997) (lf 8043744281021662281772) (lf 15637880997) (lf 15637880997)) (node (lf 126458200121538) (lf 8412724213885960978504) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282160193960349040712) (lf 1130517869235929162) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375461) (lf 8191075029336124031002) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b436186c110c235146948d750166015425681dd012e35c438c915f0de235bc39084fd01d5218613d806d238e1db437487150eb6088c8ec837310c2277432d8096a3b334cc6ec8055095a025a8e3c27b0d861b04143828906e619dc6998dd700aa07748d68dd4941705940b5816f02e636a46a58d2f1b6e359413a806b00aa12b405380970e2a1ba43b68a0b01f236aa505c2750d8a0ba41b2836703e60a343388db88e6720ac39941dd84f601b436186c1094e185c50582230eba1bb438b8097014e35142958d74801705ac012801d0d961b1c8c98265043e1b1436186c103b607741b28367010601fc0b9816f02ca119c0958465071a07c40f9800b238e34c46958d271a7634fc11c86170a56282a8e3c6c100aa46e430b91c7144a288c3298a1ca38f185c36186c1238e08e46a38d8d1b1e14ac3388c9ca38f359c07b8cda8017002c6974d859b0a33542038d86a37309ec0368dc51b1235c47008239014e12b48d1400b9aca36a46a58db71b66029c13a806b016612b4295800aa3271b1436091d4843f1b2c36386c50d82087c8c991c7237209948eac1a1046946e610f86c523aa471c8e88ddd02ca35e417991b8a3af064c036848908fa37cc702803b072600628e9c5c507e54746362837b05d20d928acd159050d471e6d391d11b9a474c10f91c7049636ec13b806d00ae1b140b9816f1c1e350c8cb80970e321bc43a991a505a60b641b2837b1bb9474e10f91d11b9a05946bc86c5014233ac0b791d323ab0a3c1b251d38d2e1a2c10182faa3a3464c6c88da70322087c11b86cb0d8e1b14360828304ca08d400e816b1abe01ac8e891cf0156028c705914b19d547468cb81731c1d473e13880570d8a025c8d1871906ce1bc41b2875305a607428c9d1c7043e08dc362825104ae36ec6e6806d04de05cc0b781651c1e350c6bc919700aa029c04b87190de21d4c8c98da7234647368d2836705a60d928c9d1c7043e09446dd806d04ae373413781731c1e465c0b78d4300aa05946bc80a7012e1c54374876d046e0a1c0b28d79238e087c12b8dcd0d8a0d9c1b9919306c921ae435874ea34f468c8cb91a6a39720fc3a751c7843e47140b28d790d961b1c8e3826b02de350c07b81f919d54726420872ea38f342c10f91c502ca35e404d8069046e1b1436186c1048e08d46c88025006605ac6af812f00ea1c24374872d02e605bc2328e0f1a863814059852b0225471636591c38d8e1b143608269238309b48dfc19b0469087e0b2821ea37b20fc3d751bb893a016404b87150e321ba437887cf0f6612e42ab83ec8f8b1cbc379c8410e2d002e089872f0e661bb437987170f8a025c005844c843f087c6ee8d7902de46e607c8d42843f1b140b28d79043e37341bd836505d6350c10180f719d5087e8d78dbb043e08e46c88d7903fa33ac0b791b781ee350a8d8c723140320ac3aa486b907e1c0210fca010d8621ac8d78dbb0d821a54345817302de05ac0b28e0f1a86357c059821f1c0a457c8d851b5807a452a8d8cdfd0a2213f44ff4a01940246c28d9c845106546c636186c10d2a1a2c0b9816f02d6383c6a18d5f0a5638148af8dfd0a2213f450351af8d8a1b0411851ad88fa11828d5c6f70ead280636586c90d861b0434a868b02e605bc0b581651c1e357c6bc85610ab614ac8cd8e0522be1184288890f1402056c23e858a903f210c40f51a98eae025c37b871ca34f059c70751a5832a07428d1c2872343025c8cfc76d107e1c528cec6c30d8202ac143876d0dd21c5404b849b093a4652488c1fb0719087e6af8d792336465c03586cb0d921b1436186c10a56282c4e5821f1222044c0ad81590e5e1ccc02280830dda1bcc23387170f8a113404b8393015237cc2448e0aa33704ac096812f1a4a342c8ccc04500fd465e36186c1095212948cacdfd22be38128c9c2e91bb94626360866a834b46243c641a38346069434f5191821e04da3bcc8430ef1463e35483eb09fd463614f82caa317067c0134783908a1e0a8c4c8450eed461e26784e48fdf03a417247db8e721ca641e87da8dfb03a429787ef0dfa1f9428046ff8dfe1ca28c2c7d70fdb21143f65183863a0e1a8c0c4ff22ff1f5c3f1c8450fc50cce362833106660ab4117517d857245ee3bf86ff0fbe13928bcca1b0dba28628bbc2b922eb1ce43bdc83d0ef545ce01080230b4945c635680e90a0144b6349912ca2df0d14369516d899a138a8b5c01b00460f6a0cec19d033645528b4d15522cf066c11751658da215240c6916382ca0e128b0c3a508b9457e1d28464a2bb0c5c8adc341059145663a79157907e1db219ac6c5067a0cd28aac6c50669454e1a186d2a2a30fe435a83f68bbf20ac39145d787f2175c2ef869ea29f0cec15082c8833f06740cf869ea29b1ac42b8514b8872019a8a4c0bb09bd451e2a48494a28b10cc0335143816a03728a0c549093144fe36086c5170544f641f87ce8b0f161c369513b99ca14ac6745135873e44d220dc41b073a0fe289cc42507f144de2178066a26b11e422e5133884a0fda898c4250991072e0e581bb004d44be2a8834b0da544b61a2912b8aa21b4a894c1a1045920064218800a24f15243695125888e14ca891c5e52239448626a84d7004d447e3278651012d44760d081e0a237155c268852ca23312c488b4241850a090288bc3eb082d) (ReplayFast.packedGroup 6 0x87c90a9237094e01bc3788a0aa4971b045e491eb0ca62f428e6c19500ae1b14111875b0eba1ba4376876d0ea2473414352478d821a4c34585e9248635da378c05704ea1b1404b87150e321ba4378876d0ea64694169836506ce19d41465215a48e490491b8057043e129c0378a0b04ea48548d7924b02ca359404b87190de21d4c07b8cd9041207f46dc8d7d0b9206440e9524ba35e029c924c1651ac94856920923700ae087c253806f141609d436586c7046e485413281ff03fa36e466c86710146468290ad1c5046e490491b821f094e01bc505800b0d8a1b0c36086930d1608d40b2818f02d6473c05380a31a8a334c10485e91aee19c42e48c99242a330c223807d1859491e9209237043e129c037816f1416002c36286c1248e34bc118823502ca08dc0c78d29014e473a923c06f04ea1b2c36386c1042e185c0ca9245041207fc6678d2b04ca028c11c922d04462894329875d23ea0a22922c6c10d261a2c2f48d41248719c42e48cc2a48305bc00591eca47f08e467a523d807e019a91cc6c116422c7c3298b18a46f05bc005923723db05948f65237843e002c505816f246e364c30b86cb0d8e1b0491c8d6306fa48f40ff82651af608e451286e113b148f636086930d1617a46d2867119921b848f55239843e002c505816f246e364c6968055094e01bc13a80a72476369433891a1047235ec0fe9238a477082491cc0f719ad48de6968055094e01bc13a86c50d8208c411b816523da358c05380f719ae468410486711b4948d66cf85d11be91c2e420870aa34346841445233815602746d08dc119ed48c636186c11a92355c2e8915f1aa946ce34491b30ffd1b5636a8c9ea45f011c03f522d80da015c0ca91e504461d44420875ca457109403351dda3ba1d4a914c18b0719489e02b91e4a44b1b143608cfd1985488e3608a1d144219340495221825e025c03b921f8e2a20fc384521d813a08fc144521b807a01fa48bc917125a06bc4cb52198c9a268290bc6c50d822dfc3268b7aa42b1b143618c9916fa043c4cf521380ce484636586c9007a00fc0ae47af80561bdc03181d30e02005c37487af07dd483e25384ab1be91bee3dc80970df61c7a37bc74f0eae1ba437b87010f6e476a906c719012d482e04b87150e321ba437887010f66476e8ed8062a41320ec3d952078eae1fe43db52058d8a1b046618b7d043a0a22901c05700b23672900c1d323e7063c11a51e5832a074a505c16f141510ae2e485d11b9610ac6e14dc18d861b048d64cfd843a2df2505cd3119fa0224505821f05e6002c6ca827f0d261a2c0b9816b02ca37246a68d67016602a40508dc719b647b48f281fd0bd2372c2e48dc0a3db1b2c36286970d160bec1c683649b8300f402b86cb0d8e1b143608d7f0322074c3a887570dda1bdc37587b723da00941c782350032099401d8083091237028f6c6c30d82119489c8dc51b86478e1ca84fd07e533f610f82f30016365413f80570d8a1b040b7816b02ca34c46a6806b012e1c64378875323c60b646de91e51b9617240e9818f032a33f28f4c5d107dd47961049200a3c7015c36286c103a246940c78cfd846a36a2505c21f05e6002c6ca827f00ae471467d91af1b5233f450586c506ca0654034827f00ae1b2c36186c10e2e1c6437686f10eba1d4c0e985c90ba2372c6e1915f1b8a185c111823d1afe07fc8f0c165071933f60058d95238a46bc6d4819519f6087c179827f00ae0b4c0e887530de21c64505c06902ca025c04d8d6685e71b0c36084a7095637148af8dc285d3185c1ca852b08a5024e3608a1f05d2288a005c21f1416002c0b2809285d3195c5134093a38a46bc36586c501260e341b282f302e605ac8f986cb0d92056c13d806d19fa08ec04e91e323ca12b402a91b9012e1c54374876d051219c4174837323c207d48f642e9a3d207d46ed4093a38a46bc36281e505d207c41b2836702e605bc0499201237233cc67780f7199548066b38cdb23ff03dc69851b980da08ec04e800881271b0c3608093094e12b425591b923fb457c6fc4a0b801647148d78a0b043d478e6ba8d5b23c604bc48451fb9aaa457c6ab4cfd99fa33cc07c8cee85170a2c04b51f980ea0a1c8fbc70b23eb21043b751f39b7a1b2c362838d1ace0d9417980f91a6147c636286c11562270c10e8b1e8017002c0f2800b043e1b2c362816f02ca0e341b281e703d2077c8f88d291a6234cc6a083730ce247aa8f8d1e923df03e48f6c0fb19a51c8641d8720a3d71b045e98bcf0cae2f2a8f4cd6901ee33728f3c0a706e6468a8f2cd291a6634fc0538373095a00228f1cd7506e637628f0cd4101f235da8efc72123bb20ec38c428b8e3a0a2c3b9c6f70ee5476e00383ee801309d436186c1050e468c3b6800900aa01643748d2f1a721d6c8af822323b3185c69d51c780d601b46a548618156028c67341dd828e4662005c16f02ca002c6958d6101f203dc6c081f119a9022e095812d00fe0114689400b82ca05bc0058d671a6203dc66d80f903e236f2005c21f2326002c505819304f601b40b2816b02de05cc36586c704ca1b1436186c10d261a2c11c808b03ba0ba41b281e106ce07cc14385e70eda457c374875b0446185c69d80552371077604586cb0d8a0e341b282d310c1022e36186c10116029c05581dd1ae646b46b8486184f6)) (q (ReplayFast.packedGroup 6 0xc441878a51035e2f0a930c34d0d261b1c3608b2124c2351c11c8d4d24ca08141879262a4cb1b2c34b86930d161b1c36082f7059207bc931ca990b7a06bc65f5261869a1b2c34b868b0d82498417b8d4f03c635341c2836917a1498636081f7062235345e88285199149768f8834d0d961b041aa834f17a2497492f81e503ee35241c482df02c6349a92fc34d0d960e146a781e305aa352292ec6970d261b1c3608d4722ba2a640d78cbf0c1e16f28f8c34d0d8247c41aa834f17a20c7492dc6cb24b305841c352558d961a2c92a838524af07ec35f52558d9607dc927c161071147c60b4834d24860d440b49243046e1a5c345924905f21b748f852498d820c5418e8ac4a4871a5c34586c116420c5417c523b846e48ec921816b19a24924678823d0476351c0fc8d4ca49b080c0fe8d4d0472351a924d24902de349a924d21b2492343c0ee8d4501f2353c10191df0125492636586c9018e491e0b28158a48708dc6a88cdf02d234d49218cff243648fc0a08d1b01e235aa921c23d0476360c0fc8dbea47748ec6a89243248b05846b5524382d2490607b8d34a47f1b0c36280b7028604a291dc16b02de059469380f71a8948ce1888317147148b614d8355064948962448082a447352c30b8d56a27744ec668521582de0bea902c5c50cc54626362836503be4622378c4a9094a1bc28f6d1ed240a33b40968cf0a40b04cc0978d0ea3db34446a2813119e5344e68980f11a55473e8e791df8d82199a8e7c2830125473604b86f30eb9363e6c7923f19f1471636186c122be44d607b8d389c131b0c3608db322be36c26fdc6c30d8211846fb8467005601da6f6c83b0ea5363e11f823b1af91c0e41d870294171b0c3608ce522be338a430c6c30d82129c25586f19b3e457c6ce46ed80aa025c8ef80ea8127002c10f86c30d821a4c3458a0b02de48540498d9f1a5a48cc8af85f11b3a47b46c58d930dda05946b146ed80da12ac02a82752476369433885c7244a4682049c16f0016024c8f6420f963a193458d40938dda48540b7821f1416002c349868b012607fc0fe85e9226a07f40ff805704ea1b0c360915f10c21ba41079223238a37043788cc711fa196c8d0478d908a1e32378c6770ce23822107c6c10d86457c3748d8b041e19c490b821d1b711ba62e485d11bf5083e9128cd91a5e03dc92440938dda4854505800b043e1b2c36386930d161bc42f480931b12363c6c586710b9209946be92252445024e34986c70b7a083c3658ded0dd2362c13280930ce2192c6dc82392445024e0498239047e36c467c8db90ba200f465c80830b5212046d74d8b8d8a1b0c36092528dd3064402b8275246a380c6c581d30ce21d3c374876d02ca0a240538d709bdb1b0c360915f1c06362c33885c9012632e48e285a9007a37b421080668de348540b786c30d820824378915f226b473c69d4d8b846e08e43d7d1af1b651bc61049215043e282c13a800b0d261a2c2f886f11b12361c66a8861095617443d78d8b0cee102c3098c0a8f5f33546c380570d86370489a8cf51b0a1eba378c21f141605bc90a86f1239a473e67280f702ca35c28e6c21f141605bc90a86f1239a17448e751cd941621840c8800b0d161a4c2f88057043e09d40e991cd239f338c07b81651add2186051809d10c2370466551cd843e12ac3a786e90eda1c2450586c30d82473c9028dc1226a332c2308ce100d208fc01a91cca40b087c505827519ce19dc1449205046e46bc66c51cf8e9e1ba4384802d0dee102c20380f7239e05946b951cf8d861b046e091351a021184034823f239b119c03c46f180ae09d43618d3b1a56333c69c8191014612ac2e881d30dee102c2038d3d226a34da376d21502de087c505827500161b1436186c10d2e1a2c378836505f6473c3768d2d1a7649148af81ff1a7234ac2e8823924591bb60058a0b02de485437891cf0d161a5c362836505f60b4c10f86c30d821a4c02a924722be17c437691cd24811bb6005868b0d261b04361821f1416485436286f106ca0b4c34b816f05f6473c02a924722be17c40368275032a46943a886ed0eba088c92191cd82ca4732921c6c12496490c1428dfb0ba2330a923c06d04ea1b04349868b1b3e06548d287510dda1d7411182391b1207fc2f492431c05473e10f86c50d82491c8e7821f0d861b04349868b22be17c436086c322be1b1434a868b02e611942888025046a49346c952478d8a1b0c360924e8de348540b786c50d861b043789247249f34ec9298d2ea48f1bc490a816f1416002c10f86c50d861b04349868b248e457c2f8924f1b26494e11a802508c9494616c8b18a49f1b04361915f0d8a1a54345817308ca14440128235249b36c46db8c7d8ba213f463e52478d8a1b048e7cdb31b3e08c411a8165046e063c6b8816b014e355c0358173239e12b470046f1801605bc8f6806d242a282c005821f0d861b04349868b06fa47342f492412486491c70180a70de2457c2558dfa9bef1b0c360915f08c2340c23e8df6a4831b0c3608d9f1b4a457c3388d9d0b8e330a8e6c16f00164734696923b1ac547365058209246e07fc0369215043e09d436186c1239a08e46c4915f1b0e12ac3785237814e028c66952159416002c10f92372482485430b924d014e028c927837d248e0824669524fa4821b1418a8364a49b) (ReplayFast.packedGroup 6 0x12948f391a101ee373c66f8667041237ac3388de8a27f1b0489f91e18cce37aa89fc4ad227d455e2328de2a27f09bc03680a7012e479c8d087171b9e19c44208de90eba07cc11181951b31343e6e7867103e637a24ecc2351b5922860b486cb114227649278b1293b31b2c34b868b0d8e0bfc17c919303ca0c4413289d891431b2c34b868b0d8e0d9c4ec8b7505fe0be48c988a096eb0d9c36086c516ea343c89f475b8eb6455c1434b138d821b148f849d98d821b144e68a2506a2276251cca171aa208640ff86cb23c2352451c838507120c4458951e19aa21b2c36086c52326478492189cd144a0d444ec83110709490e365868b0d8e09940f29264a3c335346a886cb0d8e1b0436291e104ca07946a7838506d247c65ba8b30a3c31b0436291e113992c4e36186c102c6059c0c48d271ab60b7c5908b010ab62c2a528c0570d821b148d281d123e6352a51cca1714a228e40b18d4494a335246a886970d161b043628d2705fe0b7c5ba8aae9473352402b82191a9a285c6a8827303fe1b0c34b868b0d821b141b680a7166222b45d98bd116ea468c17f856302e2356a50bc21902d6473c6a649c18ea60742450c1e504c908660ff821902d607fc10c81650d8a3514450836506f605bc9358d4e914307fc10c81651a8a1a5c345816f1a4e228417d8203162522860b78d2702ca47c46a2421984321a5c349868b0d8e1b044508d5113820a3c5ba8a1706a2332418a82f703c607bc0ef8d5d0b7a33142fa8cbe942f08644508d5113820a3c5ba86970d16285c0ef82f7040a28e46ae4a178d82198c9258d5e938322846a882190d2e1a4c34586c70d8228941a8835513b227041888a2305ee078c0f781df1aba16f450e85f5142d228610c86970d161b040b488a103d60bfc5288b75051e4786512835513812dd63608b75069e0d545e84b758d822c841a88ac494a322841028de914721b0451fc6e10dca332251cc6c10d2607dc36382050b7a0c740f5868b17862f3c2fa88a3179122860b486cb24b21a5c34582f904321b0451c8ac517a20d5469a88a11b9d28e634b868b05f208643608a3906a20d3c5904a398d2e1a2c17c8d35147e495c3608dcf0d961a5c1648309147128fe6e7868b11430b649198d9884331b2c34b868b0d821b1489f89cd051e2cc410c88a102d2294417c8aaf06a634d46e782d90606366451f81e30591294636286c1170244fc34b86930d161b1c0f581f7040a0bfc2de8aaf16ea0d4c6f485f516f6228e33385e8914344fc36086c51aa20d4c55783151146354210cc6c50d822e0489f836502d605bc3338a51043e478432981df16f507fe450816b114207fc10c8a51248605bc8f0524590761d4c8d252438d961a5c34986c70d821b140f181ef1a8e0b242de924d147d47866938d4f0d2e1a2c36086c51a920bec16c8aae94a305946a2820302de4782450c1ff043244fc34b86930d8e1b0436288a11aa229440fb82051a8e16f45ba81af147e45741878b311a1f0d4c5574a519aa21b0436282370d961a5c6a788a3166208c46a58a5124be0b546a382c91a9208f49368a3f1a1e33c2528c6c1046e1b146a888a30462352c34b868b155e29448c4c1e305ed228e89f86970d161b04362835324c62aba450d13f0d961a5c34586c10d8a05a445082f9155e496c59883531a6a373c18182d9147e366493282c8914344fc36086c50dc2490a0ffc219227e1a5c349868b0d8e1b04362918903fe05a445088a31b7e49145988353155e0bfc18781e503e628fc6bf85bd249b06bc5ba52458d96493a451c8a10d821b144519243863a2cc2451c6c10d8a0a145c048a182d244fc36586970d161b04362838505f22cc455783531b7e373c1b9924483ff08648c486cb0d821b146a88d4d03fe353c1c28369166107fe6a691891aa209cc36286c10432228c45082370462352c11c8d4703ca07fc6a48d5d032a089c3af883b0ea647942e285c90cc6357a8c4c237235e05ac6a5918902ca05bc9268d4523c32c4c693518981261a5c34586c523c20d948c49214a3c31b2c8f04219843205ac921526d8d261b1c0d682390b7a07bc6a6526b81f2349a921c219248605bc6938d4f02ca03e46a25243843208dc8d7816502de05ac6a28d272486352a91dc297056d086610c8237235e48ec6d6526983ca07ac6c182391b7d499e0b0926181ee35aa92ecdf71bc549566f184a71bd549260cd8232a487493458951f183da2c4e07b8cd0843308dc36086c5043247c41aa834f17a22c4c360834d046e1a5c362816924aa457454c82310d261b1c3608d2f1afa0b7c16b81af1b2636ac65f81f30b7947c610c834d0d961a5c34586c124860d4492491f102d24972921c219069a490c0b491f0a4bb0be492c8ac4a3e308dc36086c5162708c46a54219869a08dc10c91f124ba49841a88a51162649340f281ff03ee33446a48d5d1a9a014c05191a504761d5c3a78cf10ff220fc02387050eda0a3433d8d59010612246a98413005e018a589ca510d961a5c34586c116260e1456282f724cb07a435f4b138d16495a528c2370d961a5c3458d47047208f46a68cf114a20b24589926385ee48ce0f786be9a1f353c11b86cb0d8206bc15a8bc31a1e07741c34b139a9e1b2c3608ac514720e1c15a81dd1a1d294634986c70d8208142de8a51158a2c4c0d7923294a3))) (q (q (ReplayFast.packedGroup 6 0x1b0c360915f0a1235c42b884490afe35cc0528895812e1c6441d8753256115666ad81671a890fd616f92a904fa0d3407288970d161b0436286950aaa05d42ac88950db60d442ad85611abe2aa4552866b0a22176c1fa85891aba2a7c20a8d58912b225c0298895138213f42af8d5525c2025c38c883b0ea629424e0c8950aaa039444b80530d861a2c360869515f214448af8d57094a4b8404b86ed0e32004c41d89c0a5c3225c0528d5925bf162496ec423099115661a680e5112e15540ba92a90d861a2c360869500d602cc295856306a2043c4a48187161e155c2ac8af90dda1444052806122be2b4c2118dfe8ac702cc03586c51566158c2ad85610dda2aa4552851700c22a7a378c0f701ca225c36186970d161b0436286951a92358c0b2816705fe36646d186f1250e14ac6cf915f08ca3674288802509fa08d46c98321154a0d4c5b152878d861b14954834f06a62db2378c6c10de24a1a96dc6c30d8a2af45db835516551bc607b8d6302ce368c07281651b321a5c34582ff112e352436186c10d8a1a5436d86f11b260c845598b6d0a56367c074915f0a222d8a378c0f71ac6059c6d180e502ca366436d82810de21a5c34582ff112e352403580530d861b0436282350462009411b84651b3e14ac5db8b0505ae365c1c18d950146468a96ac32106ad4b2e20e83f6a59300a4015802f19fe4b146ef49d98d821b140c7819513b14b162448080a58715fc6f252b9873a0fda937c02b025e01d28edc66b1b99225e0b0889723b64b2c8ed816102da05a4360919325aa4ae4964926ea5731b24361868b0d821a54036806900de359467c8db31c12457c6e084fd0a22162c6da857711c149be8c991db02c24ae48ed816102d605a402986c30d8a4b0c07d926f01ee35a46b592d71a2209e401580b7012e04a438a812b107e1c2403a823b25894b0e04c92c2a5b309e41378dbea5af33cc91f8d10a58704240ff81610d8202840528d7319e637049618d70a5ab476c0b0816d25654b4e36084a3094e37e470792d18bca19aa967ce0f259b185c70052cb81ee358a378c6c30d821bc2964c4ad0cce465a963c2811b754b160f58d66a587185c95552c19b5a0b5c6d552bf86da0a3295ecde305ae37526c2c05300b61b0c3608d8922be11946c3838f073e13f46c283eca3a71b0c3608de322be11946f08025071e13f48e981e0a57713f45b152b981ee359295bcdeb1b220b5c0f28ddca53f03dc6bc51db912e04240ff816102da05ac0b480531a5a34a469a8d3f2326028494d8d2f00da09e404b87150e3220fc41d87010f664a7c16992b71a76185c8ed8d42a56f014c36186c122be119469c8025071e0e7c0f08d370b8a4ad620383eea53f05a40b68d3f253605ac69a88971a5a464c697827902c234a4050805300da025c38d882b0f3a1c6441d87b30e2a20fc38091db1a861b6c1ad836b06da34cc0f58d30a3b7014c360866b0bca17742e28d391a8210348ed52678aee12fa2eec6c10bba19aa44bc16102da05ac0b48053112e499c6948d351a7e028413e929b256a4a7c04b871910761d4c8f9c6c10d8a46940e891f31a5d4ad60b4816b24ce34d413e81611a52028444b86970d16073c17f810903fe014c36583891a620db4443924ca5631b0436291a503a247cc6b2526782c205b49589267256703dc6ba52b182c2028404c8cf3247e4abe0798d10a55b12b48cb5267a4ce09f444b816902d61a5c34581cf05fe04240ff816100a61b0407b92ad112a199c5918d790c96447c8eed1dd03ad4ab60b086c10db64aae3338d78a4cf05ac93352a98d861b145828351154d4a9e6b8915f1add4a9604b835b25431c6c94cc82b0f39225e94c810903fe05840b5816900a61b2c3628d291a6a028413e92a107124a5c1b6924d112e0d5445a524d82d20584694816b1a6a0db40b68d3f25361b148d18237235e34bc10e924d16694a860b4816d1a7e4a6c0b58d3504fa058469480a1021207fc02986c30d821b1494f80970e2a20fc38492a119de00ac9378d0d016e04a4095807700ea119c11b8461235e34ec69786172547199c6a152a182d20584694923f01fa343294fc06d00d234bc94ed28919dd4a6e36186c1094a12a469d915f1a714a660b0816b05be498294bcdbf05be34c294acb7516611bce00c80970de61baa949c71d04421d863fc8760a52305bc17b528f8d821b146bf91bf1b510bae175913ea51b4a346af528383364a0a946c3211b754a2e2328dc48f5720ec3d547b98f3e1ee2944c6c10d8a092c11852878cce369a90fd21f012d1f1619080970f8a044289ec097097e44f438a52859b520c846df52838d821b141238232a4df03cc937528196360d5466348a38d261a2c36088a2a4ff0c84088527d814202646b38d6124b633ca93dc7030e1949e61908220a4ef13442ab852ea4eb155c654527380da0882938c6cb0d8e1b04362823504d51e3e421878ea4df03f4694526d8faa1e7c389526b8ec2498e3fc8710a4bf1b745e8525b84ae48ba92cc7610032493e3fc86f4a49b05a4360816d0cce490e69f86db1a8547c6415871aa27f1b141bd836494731c7404b4a179aa205a469a47d990861f62450c297057107fe36186c10d8a07fc10c8a17147205a44508dbf1a6a01540b08d6b014e05b46f3913f1b5a08d48c980251b3211941388de300de) (ReplayFast.packedGroup 6 0x8d401291df1a8609fc36a86590146026494e8d308dab17142e885c91a72350421383f88cb346a40e9439780ba1b04951805d1a5a09dc16e8d3f2536225c69386c30d820e5c69d85638a560fd630b86d4872f0e6402986c30d82457c2328d39071e0e7c2e88d37080e0fbc3db87f90eae074a16ec05d02e234b40b98d3502ce34a434b868b05fe1b0416e8b75250e4a8c1b58d3306da34c41cc88971a4e01ac13e80a100a60e5c3ab87f90e3a025c22484ab238a34ea1cbc27d03a617241028d4085bb01740b88d2d0732225c693806b02e634d413e81671a52028434b868b05fe014c36186c105ba074c2e283f50cd634c46a185d11a72457c69d84a7012e1c5438b883f10821c243ae83971a5e0c8430b822687eb0e6444b8d2700d634d4365828307122c4c8ef8d430cb21c8a1ccc6c10d8a063c0ca82351a5d0b76029805d02e205cc69a88971a4e34b40b38d2901420b74035827d0d2e1a2c17f86cb0d821d5c3a787f9107e1c743b68399252e0e241468b13223e4a8a1ccc17100ba059c69480a1112e349c0358d2d02e634d413e80530eae1fe438e80970ea620ec3cd875f0e221b041cb8d2f032a0c841ac82270cb64a8a1cbc89702e2349c03581671a52028436086c504624a2411b926f19dd0b76035827d0d861b0436291f30eae1d4c3fc883b0e3a1e6c04b8357064234bc11a802508ca34ec25392a280bb014c34b868b01ca03dc37882dd072e0d3413e82df05fe158c02e83f501320e640b38895256233cc3a99289107635943cd92d487330b7c1a680e5112e05d41cc80fb10690e6605982df04fa014c36086c507320c8455481d703a217140c781910cd608d49478d7d1b7633e436d925b030a2b22554c6c30eae1d4c3fc883b0e4a1e6c075835b0aba158496d818915f50fd616f8563016601ac13e834d01ca225c02980fb155205d441a83f5032207443ab87530ff220ec38e87250f36025c075856506b52aa616f827d0ac601ac02986c102ce4ac43ab87f90e3a025c9558a018d861b0425384ab254d20d61a688970d8a05d46ec8dc907064b6c5548a9c80bb03dc37882dd072e0b7c07286970d160d3417f856300a60a0c05191df00ba225441a8e0e912b0b7c2b1834d0d961b040b3838925b62254562483580d609f436086c5106a36dc1908ab324c62aba41ac6c30d821b1411a8231004a08dc23291a3094e380202ec05304fa0b7c05191df0ac601ac44b805d073220d436d84ad2549210e9508096906b1b0436291a7251a1e8611b82308ac709f444b86c10ab229443a9883b0f360d6c36d86671abd0fd61cc8321251e0fd41c192db1592043c2ad8935030e2afa1facdab250636021ccc6c30d8a158c5534397912e0e5c6a880f71ad61bc407286970d160bfc171870505ba49f416c8dcf07ea0e648ef8dea87330b646e788971aa201ac4ec80e500a61b0c360827f095a1c8c94b87a103a61d5c3fc871d0f6e025c1cc80991bc633fc29592891766185c6d647a18b9208146f4472384fe014c05180970e2a1c6441f883b0eda1d4c14681d30c96171492543f5912e354403580530d821b140c28383252e028c13891df1bd612b48d18237046236b48dc823919fe48bc6c1439781ee0b8c38286f1112e1b040b28d4514021c8c44b8d450d82017416c8d6906f60e5c95543f3846a35921cbc64901250b7607b889707ea0b8c16e8d5102ca3512171c16702e635aa16ec0e501ee0fd438283670de21a5c34586c114020bfc8f089d9016601ac02986c30d820b746f280a5093e025c38a87170e3220fc420883b0e021bac39787c10ea6074c2e2866b1bd617446f0915f1bc614ac089812b05c60e3c003837787f2100403142e380a6006422680290056119c0408cfe85bb35ac93e82d91b9e0b8c16e89d90166014c1cb81d30eae1fe43db83991bc61294295837687331b0c360915f08ca37841c784fd09520fca1cbc6c10b8a19ac6f585c90d7a37a21bbc06b00a61c7437a8735012e044c051812b25920ddc00c87a1072e0e6442188350d1149f64ec80b300d6014c36186c124fa07443ab87f90e3a1c9407584fd1bc2457c6f184a50a56025c58280a50aba37942c48afaa4fb1b048f0c27f23c1280637880f70d821b140b2836505a60174391c27f2555017602980b30e4635c429584a500d6016c95887570ff21c7437a87250e6a025c0758113246e029402e84fb09fa04ac6b98d6f24fa108c0c883f7071e0062391c6c30d821b148af84651ade009427e823501d63594391827714024692382cde702ca35d21fac3670de203dc072889700a61b2c34b868b0d8e1b04362834d04fa0b7c17f92a916ea0fd42ac806b112a05d43828dc9014603cc691926315660c840878db7129208d41188147033609b2931d26303ae1d5c3fc871d012e196c8ef8e0ea4c71b049314705869a039444b817505be09f402986c10d8a2aa455987050ff21d5c0eb92638b8a195c3358e0e8e0b02cc03580530e0a1cd408880fb025637640c681f7040a16246c68e0d1c0e00b420a80a500c52aa6035827d00a61b043628321021e36dc11a82312512063c11b8d0903a20264015807524c61d5a44ac2df04fa22524e0c237044122560b380b300d6014c36189c11ade22546b9857f0ae213ec075872310561d54958489582ce014c052849d112927060b3806b00a6)) (q (ReplayFast.packedGroup 6 0x1b0c3608a01095a12ac0b388949a1f457c7004b2ba326471c36186c105c635ac6a88deb1b5a379c0b18d350166195430b852b0e8f1b8464f465582fa025c38c883b0f661b0c3608de323a6457c1698de109fa1bb2327c05d232636b444b91c700a61b0c360802d03260064111838f0c2e455a0efc05d0d82199c0058d9b03be0db41b98d0f1bd5077e02e86c10cce002c36581770712366c0ef91930e46225c8e380530d861b1c36286550c9e357c6dd928d0e8e2cac5988269234646742248e0b1b823812327c89700ba464c8e380530c9d195644b805d2326471c0298deb0c9f468c360864f0caa2f420efc6c10cce01748c981df1bd636b433882391bd207a46c141df850a1b04333805d2326225c3628dfb16622c4c94681df249537ee14286c10cce01748c986c51bf62cd43268dbb047236440f281031bb937ee3608667112e01748c9928d043a19c46dc81f3020636aa6cdc6cb02ee0174360866700160e248c986c51b3637ec5e98b33179e08746dd8dad0db636dc8cfc171223f03dc6974dfba3260db41b98dad24d2373a6cdc05d23261b04333800b0e461b2c0bb8389112e014c36486c71bf60db46cd8d5100e204bc0ad8269123137ee8e386c10d8a0a2c5e98b33179e196c9468dea9b370db46f58d9b0942129c255925c9b37225c02e9193238e014c8d04d7da41e37f42518e049a83379c0b88d34958b1c5404b4aa99b82378a3a3c36d0642271a391d2d904e636b202ec6c10cce01721f9c6c30d82129425491fa87331b04362818f032a0fca1bbd19f051905f636186c1094a12a46f1915f1bc1017602e816f02fa0b7616e827f0502366216ecda704fa37aa0bec39900ba058c0b782dd112e014c36086c502fa369c6af8d791bd6383c8cb806b012e1c5441f87010e8e0ddc6dd82350462063c0cd82371b2200b432c80630362040c2fb8ddd0d7a38421bbc8971abe01ac0299197012e1c5c420875d0e5e1b0c3608321032a088411b919b0222045400a80030a5638148af846108ca37f4233839f244237cc68584071b8246ec705417d873201740b782dd112e1b0c360817d1b46379c6ad83771b6e0c8439184a7095622568fe8e008e470ddc6db8195112e356c03580530d861b0404b87170e32210441d875d0f66089c30b8e0122be11946fc838f073e1744378d2b51be10dde44b8d5b00d6014c36186c10d8a08d4012818f033611946c68e01005a129c32c80970b8a174438a8df9107e0dda0bec39900ba058c0b780530d961b0c2568895071205f4554806b012e1c6441d87b30de21c8c6b18d991b3e365436d8ac48e471c8c365816f02c60e2436186c10d8a063c0c889d9046a4a3c36d8d651b662b161b6852b176d1c8e256805300d6025c38d882b0fee1c6441d87530e2a20fc3b686cb02de058c1c4865903a217441698d410db62b143918d710a564a1a6a0c5c5095a1b043628de31bc236b46df852b046a08c4012823707fe0a2427d86530ad12b1636d872306da2b14943472380d612b43618bb70e462b162958dc495531b2c02e816f02c60e2425688970d821b146a48d511a8a35346a586db06da08d445a818f0e4505f6365805d02de058c44a8389095a225c036817d1a9235446a28d4d032a0db43914895895a0e6444b80530d861b0444a81ff1a922aa48e38d4b2446025c30b915f08ca1c649188d55071e0e7c41d8d530f664ad2554c89700a61b043628235251200940c78cf100d200ac04b86590e2a17142e8883f1aaa0dde3808376912b12b41cc805d02c605bc02986c10d8a01ac04b87190e3620ec41587b30ea61fdc0be86f1112a358c6b58d711aca1b6c29582350ad2008495884fb05a603ba44ac4ad0732014c03580970e3220ec3d9817d0de21c6c41587f70e2a20fc384805d02de1b043628895158a1b6c554852b1b6608c4944823724de3412562c06b0d821b146d68231251208dc9378cfe955301740b185670ae615dc5548db125ba36d2554c8970d961b24361928902b605ec4c84895895a0e64029806b012e1c6441d87b302fa1bc438d882b0fee01740b786930d160f942f888951b32367c2bcc6db0a5615e42b34895895a014c03580970e3220ec3a986c10d8a174490088358d8636b46d986db0a56326a378c0530d861b04362844108ca00941c7839f046a36bc6c988351c1105f6256839900a601ac04b871b10561e7438c883b0ea61ecc38a883f0e1201740b1816f0d861a4c34586c10de2457c23084650be2119c1c7817d073e12bc6e08895158a2aa4681812f1bf52b160358d9b19ee00bc09780769553014c2e891e4912b014c6b18d6f1ada20d62e892b482fb1b0c360805d02de058c256805300d6025c38d882b0f3a1bc4232838f22be1c6441d87b302fa358c6b98d6f081647a20bec2dd00ba058c364858b0d821b0c0b784ad00a601ac04b871b10561e74378846108ce457c38a883f0f9e1c2436288350db60c841ac8b7f16e605f42bb8dfb0ba2368241acde51bc215dc20584b88de31b0c36083970de2158c6f146f18db60c841b88358872f1b0c36086c5072e35aa36ac61716d10e6602e816302de0b7444b86c30d821b1405080a3013202946a28d6b1aea35e46b38cf31ae64a246e08d65072f35c419086170a562da202ec2dd00ba225c02986c10d8a349c6968d3f00d60e6494d83971a5e) (q (ReplayFast.packedGroup 6 0x4ac1a6817519ea04b409791570d8a34846928d230aee1b6c5b95157801201743658697016a37c406d81eb059137ce36186c108c20204682852b1a1137c602e919323be36bc5958897238e01340228dab1a0133d602e919323be36bc1a68b2b112e471c36186c11af235946ba8dab072e35b43d3c39f08c915e60f1805c815b225c02e9193238e2cac02991df1b5e025c38d882b0fee1e9c8d380ad0af236ea056d1df0f4e469c44b805d2326471c59580531b5e025c38b88410eba0c840568221046e37c2056c0ad23be225c02e9193238e2cac0298daf012e1c5441f87010012001467a840d00c537c605691df0f4e469c190805d0012376e045840d19eb07ac0f78ddb020635da045c89700ba464c8e38b2b00a6477c6d780970e2e21043978715107e1c0400481e300c6000c015802d022235840458cf49b57014c6d540ada3be1e9c8d38321112e01748c991c71656014c6d780970e3220ec3d9871710821f043ae872f02c6059c0568df31be234fc7078e01072602cc30b8111044a113c095823708ce01cc0428d089be7014c8d486db1be638146a18407072613f41f640ad82ce058c8ef87a7234e0c8444b805d2326471c59580531b5e025c38b88410e5e1bac0568029009a013c0248a0123521b6c7028d431b220e5405981930031280669f8d231a1202cc0988110815b059c0b191df0f4e469c190889700ba464c8e38b2b00a636bc04b871710821f043ae872f015a063c11392cf0642465c8d48395236d02b60b3816323be1e9c8d3832122ae225c02e9193238e2cac0298daf012e1c5c420872f004e02b408b8a01235214ac8dbc6db1c0928068ef87a7234e0c8444b805d2326471c59580531b5e025c38b88410e5e455c01380ad022204ac96287c10eba28047008d09072a46da8abd1df0f4e469c44b805d2326471c59580531b5e025c38b88410f821d7439783e50d261b043628695003e0e3c1d791570642465c50091b902ce46ea8dcc3210d821b148dc81712377225470051b986421b0436291b9112a34ea8dcc321112e01748c991c700a6025c38b88410f821d7439780b3022204ac96280f719e635c48dbc617044a01cc227519786420f94361868b0d8a1a542aa919702c614448d486db1a86381427e852b16bd46a634a85550d160f9428886c30d8a2db45b1852b09fa34ea8d3c05d2326225c8cfc1ff2446357a8cbc34d232e04ac962919f025e0e5c6bc519f9a0a342c295919d8c2e114a8cbc3210d961b243628115022214ac0098e0504421b6c11b8955244a056a8abc7a7112e01748c991c71656014c8ef8daf012e1c6c41587f71b76352c2bccdb31b8635946fd85791b6d37ee02e9193233d372e36186db0a5626426e1c16302ce34bc6db84fd0db614ac2b44daf84f24b1a3d3cb2b23be225c02e9193238e014c36186c108c2119423c8dc108ce1e9c6dd8daf050236ae6cd80968f4f0e3c00f80231656477c44b805d2326471c0298279012e1e9c6cd8df31aa6340436d8321005636ac91081631ad936ae2aa83e50d161b1434a8511257634da6cdc715107e1c040298d9a8f4f225c02e9193238e2cac0298279012e1c5441f87010f4e059c6f88d9b805e101c03147a7912e01748c991c71656014c13c80970e2a20fc3d387090d961b240ad8d9b1ada33cc0178407078201dc27080dd23d9366e13c8b2b112e01748c991c700a636ac0b88d5b1be2366c6844dab84f22cac44b805d2326471c02980f71a6e33bc6938d9b805e4882595d1df095612a4500ce0f02ce05c48db8d788ac70b8c38240098012158c6df816502de47fc6b3456380121b042b182f30cce37322b1c05d232600246d488971a9a0c8436186c10d8a158c6e1915f1b8a1bc46e688958c2e1b5c5c146f18d824b422eec2790642005400b81170896089a2b1c89700ba464c8e380091b5209e402980970e3220ec3d986c30d82158c6e5840d0bba0fbc1c783952515177636085c50b8e476a2b1c71b10561e7444b80091a9a01748c98da9064217746e685631ace1bc46e4817123fd1bc68c98da904f20c8436d835906d607cc6de456387ca1a2c362869502c6059c69885111b92077e27e86db16c5002636086670011002e029920a8013077c44b805d2326471c02986c30d82002c391800905c635ac6a88deb1b5a379c0b18d350166158c32a4009940201748c9800b0e46077c44b91c700a61b2c36086c51b36156404b80090e3235146b2838910760c8459a8b310f66185c3784559894e2252004c16702c6077c02e800b23261c8c5008d9b112e471c02980970e2a1c6c41f882b0eda1e7400486db0ab236dc69f832106ae0b5c6ec81e516563632004c89700ba464c8e3800b0e46014c04b871b10561e740b18a0106b2002469783211a4d002644b805d2326471c005872300a6025c38d882b0f3a28041ad83590e2a20fc3b6816303be366c36586c705ae00246d581e504ca0a1c6c780f303ba3452004c89700ba464c8e3832103fe08740044d9b912e01748c991c700a635e46dd928d02c6059c6a18e0f232e025c38a871b107e20ac3b6879d06ae4adc595c239050d2806029889700ba077c00591930e460dbc59546f1912a014c36186c10db6195c37881671ae2457c2328d6f071e0e7c1f784071ad91bc602986c30d8238048af84651bf20e3c1cf86f0912b) (ReplayFast.packedGroup 6 0x464c3d9456981160174378856886b30d6467a92b31a7d33d61ac86c30d8214ac327915f1ae22cae07b8d3a8c9f022c2b4d1351add0d6602e808b0af2464c0568897238e014c36186c102de042c1908279012e15a438b88410e5e1d748ef811100260884113823706b237e4707915f25990d6644b805d2326471c02980970e3620ac3ce808b001214ac17486db06b20d9c14845798d861b048ef92ad1bf24b4c6874569825601748c9808b015a05bc08582790642225c8e380530d861b0404b87170e362104415875d0f3a477c2b48df91c1e35d48af812d025e38046918d090c2e466411b82248ad3042c13c83210d861b0429582e90db60d640bc8d6f22be0e5a174c6c30d824652085c6c30d8237846f3915f0a56378a056ce090a5636da045c89700ba464c8e3805323be2cac0458d5f1a9615e413d80968117022c8ef805d23261b0c36086c50c9e02b42b48b6905d205cc6d68deb0216197630b8de285d31b0c32780ad0d821b142b48b6916da0ba48ef889702ea087c3268b6a8ad30ba4045856902e6490417145698c9e0ba459591df112e01748c991c700a615a467a80968ad315a4327c2e90116477c1f2805d23261b0c34586c10d2a05dc0b281670ac636b46f5810b1a6a144427e8de30c2e14ac63340ad815a0ba40458b2b23be225c02e9193238e014c692864f012e34841f286c30d161b0434a851102ea197410f464f85d2022c004889700ba464c8e3871710821cbc08980b31a6a34a48e8864e9a4b0ba40458b2b23be225c02e9193238e014c2b4809719ea34860b98d019b5a09ec6f54cf580ba464c44b81751403087c13d87b3a23e35922b4c08b0ad215540b982e30cab03dc6a0456985d2002402e889702ea47442b480f705d21b0c3608d3f0a5634ec2328d9b073e34da174c08b1656477c44b805d2326471c02980e502de35046d68deb04f6025c38b88410f82042c1748de28217225c02e9193238e2cac029808b23be37ac6d6827b012e1b0c36084651b360e7c6ef40ad8116477c1f2889700ba464c8e380530d861a2c3608695021e042c056817702c605940b385631a6a14446d68deb09fa09ec63386170ca9197613d8d2f1b6e13f4633865d18d502b6056816f001201748e887a78ad203dc327c1031a6515a66b480fb1a5102b6095808b1656477c004889700ba464c8e380531b5a37ac6b5827b025a04bc04b8d1b19fe1c5c92d91991082360c11b86eb0eba193a045cb2b23be002444b805d2326471c0298daf012e1c5c38c871b108220ec415872f0eba1ecc3fb80ad0af2022c0b181670ad21e9c500811119ea004c05880b30442343411b81e303ba34ac11e8cee9403059c0b1805d2326225c02986c30d824a341908dc31b6a34bc6db8db3081613f4232838f07d915a68e386c30d8a15a45b681170166490a2b4d28d064234bc6db86db09fa15a23d3c12b112e01748c991c71656014c8ef8daf012e15e4045816702c602b438c883b0f661c5c420875d0e5e00240878cf50f4e34040f18a011a4208dc1108d85032634aa690c6c90d861b1c360807f010a007c0248465091d280634a868b07ca14443628a011a16077c6774d018d2a1a2c1f285110d8a01c40988a011a4a077c68647a780ba225c8c991c700122cac8ef8daf00a6025c2bc808b02c6059c67a8dab015a1c6441d87b30e2e21043ae86c90d861b1c36081e31a4237c48cb8df31b0a08dc8cc8d010f4e12526c2c89700ba464c8e38221044a064c6c88d8d0c2e3612690c05d0012477c44b9193238e2cac0298daf012e15e404581e30d961b1c038826b1a4206241484d2180ba0f948ef88972326471c59580531b5e025c2bc808b02c600ac0b38dab0d2a1a2c28880ad1a4210042058def09ea1492690c89700ba464c8e38b2b00a6477c6d78d1d812e1c5441f870100c533d634a868b07ca14443628dbb1a5e077c6db4579a3be225c36186c1234e11946cd839f1aa5022e056889700ba464c8e38b2b00a6477c6d780970e3620ac3fb808b1b7636d46b285791bf636dc36d85770acd022e045889700ba464c8e38b2b00a6477c6d780970e2e21043ae872f00120c840888013044208dc6ed4579815a225c02e9193238e2cac02991df1b5e025c38a883f0f9e1b0c3608db51aca102c6fd8db70a5615dc6d984b908ce1182045c89700ba464c8e38b2b00a6477c6d780970e2e21043ae872f025633d404591ed0af20c846d58117002602c41108d1d046e341e024807e8af335940968d14811733d409580ad112e01748c991c71656014c8ef8daf012e1c5c420875d0e5e00248ab83210af2045c69080131be2088411b807f0116102c6835157825602b444b805d2326471c595805323be36bc04b8715107e1f3c6da8d65081604bc67c80450102119c0bd84b899eb02b43648cf50b1605c48db80ad0d9233d42c581710ae601748c98897238e477c6d78b2b00a6025c38b88410eba043c00485791a4204ac38a883f0f9e37c48cb80f71ae633cc205808108ce12e267ac05d2326225c8e391df1b5e2cac02980970e2e21043ae810f001215e4690812b19ea05c48ab91b7a36e4abc69451b7825a03dc6865157912e01748c991c7232e03dc6798d6522ae35828cbcd2f19de34ac8abd1991383064c4e04d21825e35946b08193047a088267ac00923be225c056810f0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0403180050cb128066c9928919ed270667f92891b59225e36186c108c9110e44a844317052256362921716f91e9e16f871f8c2e2aba32ecdbb2512342a32ac411097117761b68b3088a301ac2284579831e19622b4c4fb0dd91566139827d1b29114605982df0dd911162e38b7a8887194c5c043979b46383c349868b0d821b146fc85f106df17445bd405d8502025c38a883f00b90b8e10f8dea83bf3814349868b0d8a17c491a8b7e821b1b04030405d8eda0172045c7cf09750186902865880bb0dbc14640098d82225c0048099014a01746788d591b82199c8d3405d8012029404c86c30d821b14086816502ce022c6fb81df23be01740308de71c02383c19086d480c301740ef8009013202940458df7021a059436186c10d8a0b8c5b48b6d00c21b6c32e406185c6077c00480a50116477c7058dfd0d861b14211806116750b8e086816500120294045805d0642379496f8de080bb017400480a50116477c8c98dbb021a05946d681671b6e1b6c6da8db103be1b0c211806117f9077e045810d001202640528df703be37fc96f8df483bf022c08681670a5637e400480a502ce4b7c703408d8b121322045c10d02ce05940b18009014a026402e91930d861a2c36086c50d2a0f9428891df01160b8c1cb832116d22d7c5b683f50c2e1b6c04681df1a7d0fd670784fd1a850e5e34a868b07ca144436186c11bce34d46f58de519fe13f46e0865d18cd0b8e34a868b07ca14443618dad1a5e36dc6dd84fd0db631aa045d1df0d2a04340b3868b02c60f9428881650012029404c80a300ba464c171839707ea0c840ef808d0a56022c6e441df8886077c6848dc11c0d077e36281de8887342c6e08e0a811b381470086db2351022e02e919300120264052810d02ce0b8c0b283f50642058c1cb80b323be023444b91c7072a14ac70786170116078c6c643f59bce379467f852b15510e5e1ac8cef1b8234f2171cdb719f236d42958dc11b65043600480a3014201743458d67021a4744919410d8012028404c8cf3014a35cc6e08d7100ba464c6b291df1af2185c36186c10d8a35ac086832107262da46b6844509122d3a086c0090142026467980a51ae637046b8805d232635948ef8d790c2e028c6b3808d112e471c6b58397064235d40b88d290166022c0f18d608117014c016819324b2089a004c05d112e1b0c360808b001235548af86f1234d00260458009112e01748c991c700a60434221816302ca059c1718579012e1c5c38d884110561cbc3ae87c10f3a1fdc2ac86f10d821b0c2ac915f0ad211442ee80b3022e0c846f383f51bc511466a184511bd515a63618dad1a5e36dc6dd86db0ace1b9c1ad8bb707064b022accd391b623784228c0b30642045a221c10d0116225c02e9193238e014c36186c10d8a11440b9817105c6477c32a855922be110c38f872f10821c5c2b480968e3f044c08a80b3064234d232ad1df08a205c40b9810d01161b0c36086c50caa1c7c3d3915f0ad315a492a832116da2da432d929e8f4f37f46b78d7d094204bc6fb471f8caa477c02e808b08a205cc1718171021a002444b9193238e014c36186c1012e1c5c420872f0eba1f0438f87a722be17740598117064249822eecd351a7617748ce47a79bc20c844e0465588861146045805d2326477c22882e302de2802228d1df00ba00240458579021a225c8c991c700a6025c22891d102de1e9a228c71b10561fdc38b88410f821d7439791c70d861b0422881150226005432a83211bc237ac8af919d1bc5195638d882b0fee1c5c42087c11b5a36c47048d651b6e36ec22686db08ce159c2b985771b6a108c26144518d861b0409586550e3e22546f08d6b22be04b40978de31a3633fc30b804508a2119c04048958d861b04362832113822db45b4915f0db64b3238fcd791bd6466c1908237022e004c11046559b5a35946db8dbb0db605ec2b342258e3e025a086c08b0012225c02e9193238e014c36186c1021a058c0b2816702160b8c0568579012e1c6c415879d23be08948af82e906b20c843278e010db60d740f592bc8c9f0c8436086c511290d6669f852b1a750ba6707852b05d108968c980ad064237f46fc8d390db60d7416b81eb1ba50436045805d0d861b041ac817302e20b8c086855922be1bc42b480f7044915a66a184a71a7515660b8864e85c70b8c13c827b1bc21bc46f542e3a32636b46d886f11b5d0436086835902e205cc045889700ba464c8e380530d861b0404b871710821cbc3ae82e322be1bc422185590222004c059822723b2350a2acc359088605cc2aa83210caa35aa221c05d232637ec6b242e39a7236c46f080b324fd04361ac817105c6477c08682258ab235e2086c05d2326022c2b48009112e471c029812f021a12842538df7165504360978095021a043c36086c505d2466c685849b0892110c11b82571c162d3c1128d9123ae1d7c3d9c83b0ddd15a670484a71b750b8e1ac817102e601748c9856905c636bc68042e386b205c42b4810f0256022c004889700ba464c8e380530d861b0404b871710821cbc3ae87c10f6627048af8cf51af20b8c6b885dd0c2e113c112846700e608dc0428cf299eb043c09581710012225c02e9193238e04b409780f71a1a33bc92d9196938304ac6b7812d025e347c681925b233227046c347b380ba) (ReplayFast.packedGroup 6 0x1a2c36086c5015a0bfc0ba816705d24a0c944823502b6009421086d500d6002436186c119ae333c6758cd319aa332c02b82df094e00cc097809b128a4884223893c88431b1436082e9046a0094118823725124a0c34591df03be01ac3498df7040e17a421483f885d305d434b868b015a0bfc8ef82dd03be1a4c3d382e9084a081c2f483f58a120ff2174c7a70d261a2c36086c5040e17a4174832108861a4c34585e90d8e1b243628da71a86384416f8aad041e2ac424785f908422a7a174cdbb1b260fd42e48db882eb1a5c34580ad05fe477c0ef83e50d261b04362817505d2085c9419289046208d411b80250ac6197436ac2070bd244e232ec0090d86335c6678ceb227633a416f8db08ac70f9403586930d1637dc10385e90cb90ba617483211bb620d2174cdbb1b2634bc16f8df0815b477c0ef83e50d821b140b18171015a158c212921300ce007401e82350d861b143d9832105d21b5467a894f1b8635e2174c6c10d8a14ac1748d751a12185c0978950906b1b0c36086c5155e2a9c30b82e88f6736ec67c8d65167636da2b1c0090d961b24675913b19d2334c67a8cd92512056c222cb3b199502b60b8816323be077c1f286cb0d921b1c2b186e9015a4a2424a815b04060e1c6c38444815b02b46e9852b19ea2d9a374c6970d1636aa2b1c6c90b1600243618ceb227633a46738cd30db615dc64844459a42083c087893287eb059c0358db51aca364c697849b01520e5e02b82df16d10dbe8a2848e815b1b242c586c30d8a36d46b280ad1b6e15dc57d8c9106aa2d92107c6c30d821b145578aa7088e2a820efc06b2406477c6be82dd03be378c6cc82e31bc227641ca85d1041e34d4059836f0c2e36b44e092831b0600cc00c86eb10821c5c3d8809723c6026c2b1436f841e34d434b868b05fe36648ef82e31bc217440048cdf0d2617c43608dea841f36648ef82e31bc2174434586930be21b2c36486c301ca058c6a08d6b0a5634dc30b8dad13824a24097815b1319077e34591df0d2617c434b86c106de367c7029235041e477c70292350d161a4c2f886cb0d921b0c0b181711c021b6c0ef8c9b0642043c6d989a12512056a1b7d1df05ba1a2c34985f11afa480c03586cb0d921a5c36086c51a7a0bfc1cb816707ea0dbc10b9283251208c411a815b046e063c22286e91b3a34b46b18a011af60e54059812f0066026c00c87b300e91ba616f8d391a5233bc2e8809b0cb111160048835088a367466b85c7040e3692222c835088a081c37448358d861b145568aff021e250a222c00919c6332c66985d1025e250a1b7c68b0d2617c436086c50f4e2b6c103836f1b3a364c6d283210c2e11121fac68b0d2617c400486cb0d921b0c3628ceb1b4e350c6fe820705be38442e58aad15fe4a34087928902b6250a1cbc6970d1634f417f91df0d821b141cb8cff106a081c1fa82309a7b1a2c8ef86930be21b2c34b816302e233fc103820305ee0e1c690852b1b46376416a8dee841f0bfc69d82df041e2c621b7c2df06de0c846974adb8d821b146aa871f86421c7a3d3c00919b20c843d34835906a36da32ec6c70d92125469e865d15b637cc16f8cf71b4219bc6d24adb95b648e432b864b164519766d382df0d86382c32e82e908d62b5a6fbc00919d6129c66b80571bed2b6e36186c115fe2c642238ada87eb0fd46f98dfa87eb1a2c34985f10d860fd46d38d9d1b46369429585c715fd0fd634a868b0a221b0c6f78aff15e21ba41fa8dfc9bdf14ac70786e91bdd24ce362894912660d4449a4cff8d161a4c2f880090d86335c6758ce3227633fc6744c1989fa30626fdc28f1a411ece3d9870c9a7b1b1c36484950d861b141ac8d3d19de11ac5a48c2106aa2b5a6fbc00919ae339c66a8ccb04fa00cc235809f1beb487c03c4ddb9be61b546908cf50706376a6f9c52b06b20b7c6d14deb9bd62c624a5c93306a6252a1b7c6c10d8a0b7c69c8d431ada0dba3d3c0090d821b1466b8ccf0f4e33aa1cbc3971a0537c63618db7015a36c636d8b049aab36ec349868b1b6217c46aa8def8dae2c726f5c2d90406373a6efcd2d05aa34ca6cdc4951b36123a681c6970d160bfc00486c30d8a335c6678cdf2276340a6e1c12f1a152d9e70786c91b850e5e19086c10d8a2d9c30b8b830db60e5a5b3c68b0d2617c46fe8e0f0a56081c5b34dc38b16370c70544438c2e110a6edcda705aa37726e9c64f1c1d370e36186c5064233d45b285771af12d9e36186c5064233d45b38da70b9638426d7d2450f3536ae10182f69b3700f48a24d8d8cde2c6a41acdbb0d261a2c6d885f11aaa20d26c3c2d30012348489d8203114614ac6d182d51bb1228e6cf82d51ba9198e45186629b0b128c3788de09ae719dc25d4d6d9ada350a6b7cdc51b52185c6e64723a5b21c8c6d44d6d8c2e34ba6aacdbb0ba2364a69fd1bd0e0134de6cc82e30d861a4c34586c10be237842e88c969a4b08ec4e54d21a50e4b6a68fc36d25b50bce1798dcc9a1f19c46504d0d8bd2326a681c32105be2a9a680c6c30cee1b6c6504cff8db6174464d4cf78d861b046508c9d0cae326267ac6c30d8a0c8436d8b6c99e7025c3e0871696f71b8c65046d58d861b043628df91b6e383c8af83210daa38025b4d1dd012d2d3e13b91a4967704bc6e54b2b8f621f0642087c09553014c04b8715107e)) (q (ReplayFast.packedGroup 6 0x5d68ef80ad00121a5c345817502fe33946e28e051c021b6c174820905ee3754451836915910ba67028dc51b3e1a4c34582e882ff05d402e91df015a002434b868b085605fc1b88ce91b46158c10482f71bb20da416a84448ac7368c349868b0bd2383433885c923d622541a88cc686e31a5c345837083bf002466c913b19ea33a20bfcdc902fe14ac0ef83e488571a5c3458e0f06e314ac690816305fd05d68ef80ad00121b2c349868b070a05d46728d9f1b8a381470086db04120ba62f48e030ce217246634175815a1b2c1c2805d23be0024349868b02ea0ba42158cd71b4608242f4837088570ba40ef86930d1610ac10483110bd20dc470686710b924a0444a442b8622058c32e4425847e02748d143718d861b0429586db19ee327c179c64b19350ba600486c30d261a2c3638ceb1b4e383c0fe852b04120c442f485bd1c220a2c16f81631a850a2e57f8b030bea2bf20efc0090d821b1466d8dcd1b9207f429586db03be007401e92710465077e0048cdb1b9a365436186930d16019c104842b1a1905d605686cb070a01748ef86970d161b1c0b1818505fe05d432e81fd04ca486a0bfc00919b636546d4842503bd01768ef80ad0ab201ac36586970d161b04362838900ba367c6e28e051ae2015c1b680a70bda38040b882ff1a762c4c16f8a9d15920c8432d864d1b661e84145405d8d9602b41c491df0d2e1a2c36086c500ba05c417f8d2102fe08c422183711ac635e469482df088a2dd422382f305d22aca1b8c2370d2e1a2c17f8d210ab201ac1b8836d014e2c4c22486e90ac634b402a867505151ba66d3856380ae468a1b8c6970d160bfc6ca8dcd252e0dc422242f39a42043c1a8893300fa2b7a0bfc6970d160bfc36583890ab21b04362817f05e6358c6b28d791a520b7c38f42f39a4201ac1b680a7162611246b68055012e1c6c415879d05e6185c2b18d9285e7369c6dd82df25a905fe36086c51ade4a1494a405d8d9602b41c491df00ba36546b382f31b9a372402b817e8dab185c70745ed801233946b88e0500d61b0c36292ad0db6025c5db8b350e2a043c41f89630e8248440c18577229637fa2eec64d1665158e16f84458dae2b2202ec6cb015a0e248ef86c3088a158c2ee836d00ba369c4308da30a5622a40bf45dd8d8635e46ba852b0db60f941048d0f1aed017601e86cb071217740538057094e1b2c1c4817f06da17b491584a700ae01ac703867700b917b6349868b0be237e42e886d71799177605380570ab201ac70792ad0a56025c1f28d1f0e320b4c41d875303fa07440c88d908ac700243618ceb19a644ec674836d0db62eda222c6cb07121b240ad844506da17742b1805711661b6c6d144458d961b240ad844507121a5c3458d791aea14ac6e583e51a4247b417f803f016a0c3c06d45dd86da158c253817f1a1204bc36b89628ac71b0c7078d0b0a5604bc4ac4445801233ac669844519d1074e02b81d288871b2c36386c10d8a4704118417f8ab201ac361852b0db62edc0c0817f0ace025c8f887f68843002436086c519d633646698617064217720bac0ad08861084681842502e9110e36586c704d21a5c34582ff00121b0c66c8da91b2636dc697852b05be0f944dd81fd1b1d08861108066885f02ac24f809684431a4c34586c10441108619080ad0ab201ac36586c30d8e1b043628269085e108411d809d1396217c4e6852b0892368c04b8195252510be00486c30d8a44ec6928cca884b0c84361816700121b2c36386c519b6372429583e503fa09946bf89cb047a46d467d4221884a10ec110436f8e36025a110c5ed0cc1077e02b855902ea077c190819506de381c24d822086df05d401e86cb0d921b1c29583e503fa09941b78082844301ac6e480ab012e1c5c420872f0eba088411b921b03ba04ac69180b10221077e01e855900d61b2c3638da91b6e36d405584a50a56025c1f2871503fa20fc03382650f9e082420080831b72119c33d84ba82eb1b2c36486c30d8e1b14134849502ea0c8421081df1b8e381c11d852b1395108636586c704d21b0c3628cfb1a1214ac4e58d8f03fa0f9636586970d160bdc1c28d2083bf1b0c362846b13922d2411d852b1b9105d636586c704d21b0c34b868b0d8a36a467c8db71b6a14ac23589e9169230846c7835503fa0bdc56b410b8a2e019a056c0090d821b140568d511aae33446a4806f00ae09f48ef919f1abe4a0c9448231046a129c6a38cf1046e0074019810b1bea027c8a58d5882170024668846708da11ac6a98d59085e1312056c0090d261a2c36086c500d6077c0568cdf1b32015c4ec91df05ba0b8c92a810b1b5a270411a8025040e17a46f491390b9205d46f2410b815a477c1718d991bc6002466f81df0d2e1a4c34586c10c2e042c17f8d35040e17a46f482030b9249446e7410b85c636640048cdf07ca1b0c349868b0d8205c408582070bd237a42e48c9682eb027c32c40ad83be002434b86930d161b0436291df015a33946cf8e0502ea0bfc69d82df084236cc11a8025040e17a470191390b9236346ff44219c0a1b04362832115662abc174c64d156105d68ef80ad1c0a002467286cb0d92058c0b886e91ae2380436d8175064236cc9448d0502b6080c09788a3070e24ca0bac00919ca1b145598203114502b68ef82dd03be1b2c36486970d26) (q (ReplayFast.packedGroup 6 0x1b144da89b306a2271204bc06f00ba042434b868b02d205f417c81ff00c21b2c1c28219012e285c6b58dcf1b7e01540868d992326079c3918dad1b06185c11c82e31b0a479a086c3730212285c02a806f03fe1b0c36282d904e22af454e844923ce08dc10e91af1b59025e02e806102fa086403781090d2e1a2c0b482f903fe1b2c1c286c71a42112422380972326079c3918265021a077c0ba8d691ac235941b482d7047226d20bac0550e46042434b868b02d20be40ff86cb070a0ad491f817483bf1b146b38dbd1b520b5c1f9417580aa029c1b6842f23460b5c0ef92c0821b01bc0b48d291a6210841b683e4812f017408486970d1605a40be82f903fe018436583851a42112410c806f0d821b140ba810d0ab2083c04b816d05fe0e642158443237e10ba221cd6901ea3442217c6c5014e0db48d18a9d043a03c468a442b80ba1b24363923f092a0dd424b43999ace36f46e4836b0db22b2217fc1691a5234c4053924c82fb01740b0817c842f01a404e823f006601d20bec05d00c205f40048ce503e2367c0fe8d890322378c2ac81691a76015416f81d10e9e20fc3b686970d160bfc6e2810903fe1b2c36283891ae2029c1b68a9d050e087411b87ae82fb08640f8820903fa05840b4817500de1b0404b8d991ad636fc6f48d8304e2029c0c8816d1bce05f432c85c50b9219ac17140978d960e240b481750d2e1a2c17f806f021207fc2ac8d210892112c22384210856359c6b18d6105be0e6495887570ff21c7437a8097013a4b5c0578216885715640b48175056a48fc21580a706da468c11b91af085d0ad615a84430ac60db46c791a28ac733ec6bf8da9047a00cc6fa44458032493c3ab442f81e2344c11c8d14885703c468b442182d234a46988d2b014e0db48d18237047246bc697421980de04240ff816900121b2c34b868b19be336c667816104e601541c4923719a608641b691af232608dc17f91a30892347a1f2d1930d8201644558d390de235b210cc1690012336c6678cd306da08640788ccc8433002466c8cdb0d961b1c91f8ccb04d208ec0b689dd0db233a2030c05d0212018410c81ed00c2464c0048ce505d333648ef861719d50b7636a8db68443008c1f04217806e0062030c05d02c20182086c3e51bbd018602e816902ea04240ff8009021a337c6f18d991ad601bc0fc82071b0637a40c882e9042e270404d822105ba0b8c92a806085d336b430b91df05c5083e1078d20821b01740b486970d160bfc0868203040e0ba21f9c36b153a08744da42218d82198a107c4470442083c1f2c2d705be365a107c20f156d08866968d291a660dac16a8ab682eb015402b8d2c821b04240ff816900121b0c66b8ce519a6333c02b827d00de0b7c8ef8ceb094e185c66c91af25064a2411b8cd51996026c0198df5088e05b458286db19d1017602e9193021a477c8cf410d80ba464c0868de31b5a0f940048174821b0174345810d03ea07c435f41df84723602086c10d00ba464c8ef800919d6059c0ef410d80ba464c08682211bc636b41f2d1df05c6185c17191931b5a36fc0048cdf0d961b1c36081f503ce37a46c182650ce208e4511437799221b845d642218d9604341c4805d23261b0436282211b8a35c46d9836d06422cd459891df0bba38121b8c1e704c90886365805d021a0e2411081f10d1607d435f42e98d161afa15ac0a7013633ea110d1930012336c8ef8420821b0174004817500ba002408691df00ba07b48c9800919d6193c66c417583da337a086c1ed19c902b68e6822680bb0ad40b3805c80c3172432c405d856a01746a48d5700de02b46a88d4d0d2e1a2c6ad80611abe1b6c086817504420bdc6a7836905d108866af8d4d0012334434986c703fa0dc41ba8d471aba16f46a986710b523302086cd5f0db6355c6a6800919a207fc36486c71ab2340433b84471b3630d2030cd5b1a9a35246a886970d1601840ba810d05ee353c1f2836905aa2b242ad8589157d04366a48d4d1ab60fcc0048cd10ab207f46a3810d013a33c401e8220821b064408641759a9235346ad83f31aa2002466880570ab21b2c1b3838503fa351c21291b519e101866ad83f31aa2352402b85591a9a002466886c11ab202ac217871910761d4c0ba81fd1a8e064403041759a9205d46a843718012082466842b580ba352402b8d5700de02b46a885591a9a07fc36086c51a8a0db405391df233e357c25380970e2a20fc3b691a3257e08dc3258579046505d66a782d514a10176056805d1bc605d40b391df0012337c6df8d990d961b0c34b868b1bce14ac1b8842b05ee0e146e783770876080491e8d830592346c15a8a31060e2922086c05702190dde6f3827100ae01ac6f2842f0e3220ec3a981631a6a0b644ec81d086eb010c89b417580ba36640568dbf04e2015c0048cdf00d61b2c1c48d6b014e477c1719255012e1c5441f876d06ee0dd42158dcf06e60a3433b8de5087605d2215c0090412337a1bac2e31b7e1a4c34585e91bd219c41ba91ea86ef35ac0358dbf014e366402b827124aa025c38a883f0eda0b8c36583891bc6002466f86c30d82379c2958371040208246c18dcf03220dcc32c828d0c962eca1b8c2e31b7e1a4c34585e91bd219c467b4175a586132202ec05d02ce05d2174c2d51591083e107835115bd05fe04b867706ed) (ReplayFast.packedGroup 6 0x9a4e0c4d30a6d26ee19e86d292b3033c09d49518e9a09124a7c5990b790c9e14b8326926701bc0348932916701bc03688b2928b0a3c1c24933896a11d2459c5910c3d22ae18e86be9153133c29948a380ae1edc90491ab241a003c0e9489580de129c3ad48878d9e1b44247486b8a8a14f2430c39d2595217e024808086bb0c841ae4845872a1034421c3ef1a7e018a420c02f0146104c031475f8a96057a111c277032a088a2c3c38303ba051c12e825b0b0e0632173c50d084603bc17383f685e7168c17946378c6e127c25491008c6f442c24e9102844f065413b8321044e1d7c6f68636907b169434f438387020e0c0ee8147008a097412b80811022153441e42ef8a9e1b4a173c2e705de0e9e1d483a70d3d02b60368279015a089400b87b907d91f1603682790f891bae1a482c8815b01b413c83210159196e375865a907f21ac0e9483d87021b4a41dc42307f9099e12e82669073143407748039006075241bc29f059120d621480669067107c1fc4831873a14341fb482fa4f601da416c63d0c6920ae2cc85ba8c6f0b7c31b4823851e486a40ec2d502e9206e2c785ae9033149c08b481786420442408c0dd01c602e4164480f8cd2199c2cf863490170e441f6480587460f7a401d20707e11ba637487548ffb11bc03b47fb8a120fda3fcc4fd01d5022e3ad808a8fef00840e647eb873a0ffa3f3c31f02211f7e2a686d28fab067c0e647cb8e06018a3e4c65d0eed1efe2e5839107dd099e245808284c7099c36782628f7b008405f82cb03991eee1e78641225a16ea3a4c7490cc5088e03a926b04451ece095921a85ff01b411c819305fd1ebe14486e5050d1eb60a6814f0da50e8e1d183a10d3d09860238261091a020a12fc26104bd1ea613887a3813a00cc11f87a28f4f109c1fe42fd8a1a0ff217ac2f50d220bf23d2c1d7240e0fba17fc26f05fd1e8e03491f8884b01a421247a180d237d232cc0570cb11e7e02b8b688def016437b409780ae025a3cec06d24f1195605286548f2f127c933445184fa11423c5c55122c9018e0298062822301ac08841d180ae074203cc06900f1088e0368222822701ac089411780d6045a1f7c05907dd01d60348074889f01bc22743ed80b20fb21f8c05907e10456035811483ab015c0ea41d980ae07620ebc05703ad03ae02a80ea889b01bc226407780d201da113c06d044d114e03784528f1320f44074787907a1f9a3c0c83d0f0d1dae41e88028c9f20ec32747679076205a3aec83b0f111d2e41d874a8eb720fc5624757907e1efa0cbc7a3032d1d4e3d187968e9f1e8c3c0474d8f461daa39fc7a30e7d1cae3d1872a8e931ff43f547478ffa1f7a3a2c7fd0f951d0e3fe87bc8e7b1ff439e472f9062208a396c83110211c8e41887c88e3f20c43dd471d9062201232ec8450cb90e6e422839a8e37211440e4719908a202a38bc79f105d1c563cf881a8e0b1e7c3fd46f98f3e1f5237ac79f0f591bc63fc882c8ddf1fe440c46eb8ff21d32374c82b0f151b5641587428c73210431c469390821ea2344c8410e9119ae41c86888cc720dc344465d90661a221cdc7a50735065e3a2819680331be400c465b8dea0062327c6ef003118e637580188c6f015c5a746338d8218ca198c6c5066114e636185388c6b1b0431b453b8d8614ea29ec6c30a7914de36185368c631b0431a45ed8d8218e22eec6c10c610cde3628336865f1b14197453f8d8614fa030c44100c115e60048a0a8ac70e941fb455f808645122acc00919cd112e0048ce488930024671444380123382217c00919b910ae0048cda8843002466c43f38012334a1f2c009199d0e660048cca86e3002466843598012337a12fc25f0da50bfe3ad822285e7168401342eb8c7a1b4a174c77d05c720c43b341578c821b4a0aac1570da2055216ec3470c8a099215ac273014e0db4143421fa3ea1d7210cc645091d07fe2b0855f10860d720efc589031905d613e80571b5e4b52086c6d10709025e13e8321234a0d743a9883b0f35018602e816b00ba1b140308365021a0174030816f227e1b0c349868b0d82025c0ba8b01193e07fc1038667193a17a40ef821e83ff00246678cdd05b2335a0bac09703fe0174030816f02e644fc1a683590a561c1407c8dd8812f01740b986c1012e0864333919e812f017404b86c30d261a2c3608174843314ac8ef82dc82eb081c3338174841f15744ff406180ba1a5c34580612429077e3298c9682eb17a410f8cf70c9a0bca086c28f235d0186101806100ba0dec0b980090d861b0489d810c80c3018402e817302ca01bc0ba9283251246bc11b820300123344669913b19aa332c0598033025e026c03a81130e1205f641f872c82eb080c04bc00905d1018602e837b02e60bac36186c11a4e0d6404b8061021b1d1c5d9409780ba0bac1bd81731a4e0d640b28d290d961b24361928902b633bc09789590dc22642030d1df1ad9017600486cb0d2e1a2c36386c500ba04240b4806102fa0e1417c81ff012e33946f18dc51baa34ec95e8369153a05d48c98db3043a0dc4086417580ba025c0ba81611ae105d604b80611b8a05f46cf86cb070a1a5c345805d02d20be469d92bd1bc637541b48ac90d8a2a74443805504e604240ff80a702ea36cc8d7823723ce196c8ef8e0482eb469410e9158812f01740b08096821b)))) (q (q (ReplayFast.packedGroup 6 0x1b7446846098c1223e436e88fa8c1301a403686090eca233c31e890110e222cc0d78951104d1d9632288ce8c1322b430488650c7e191446688b711662084394851b118e14846ad88c48c1322b4034806d035e09143b287630ef61c6c45988670d0a163c15b88fd06021abc35f8609116e18f4460486780da01a40d782450ec61c6c45987650ed616b42f985f511fa1abc35f86e5063a229a432c8ad10c6219431e886f11662084394852110ce146c6ad8868915b22b4465863f0c7a2192465c8ad0bf61b8c7008645119a232c45988210ed634f428f88c49c0321bc43688b310421dac69e851f10cd22b62fd806900da06bc12287650ec61dac38d85b111660ee437188ad0c7a236428f88f2915b231428f88ca914f22b431e88a691073804441467d8cfa11d2701c6e31105380636e88849bff0cec1974dfd8b3218ec2de4ccd999a18ca6fdc69d05f537e6150833b06610ad611c82b48def18b43324005800a1bda6fbd0d521c2185c84a4df58816370a6f9cdf1181a192c6084df18ca619346044def981a0edc6174deb832209f40e84de989a614e2226c39308d211326f3c5db07f137963168ce29bc710ec0334de1834208ba6efc03b081e16a41e148ff868e23fa6edc63d0b42115c2ee4199833207826eacf831c6a07e47bc4dd384e602ac33d913c886b010c21a80669b9f007c1fb4dcd8a9a13e26e5c4031dbd372626784e29b8f160c3694dc5a1be434c30b90929b87370c2088413220d370e879841521e936fe34c84f89b7b39c473b84031ce536ee24584c49b73100c72b45ef881217ba6dbc23f00f136d62cb85ba9b671f642734db1832207426d7c6530ba536b63f0874f057936ae71a8f8908163e320cac1950cb136a60d782bd1b4f34342d84da584ee489a030c0610895368e76d846d1c51368681f840b208117be2028ec88bd717bc34685ea9b3f3f4407b902e9b3b101c85f4d9ba11e08ec852489584fe22526cccd991ffa04c47974d99826604b47914d958c8a01f424c4d93832235526c8c3950899363e6c78e2f1c2604bc7164d8f9b1e38640988e5e9b1f04cc0968e169b1b06bc2d84d899b063ac2421c3151ad1001600b80051085361e2c785aa9b0b13348c74d838816104485d4d819c76100c71c4d7f8dc612ea6bec6b306261afa6bdc6430da535e606684ea9aef1f2415b4ac5958a2c026bac0f91c5535c60788e4c9adf35bc08180f701fa3d626b7cd6f1eda03ec7ab4d6f81e604047d54d6d83b246c40754d6b81ee40d26b4c6b30d7d359e3bc82b89acb151c3694d63819a356c67accf5114135867e98eb101ee40c247fc643039223fc1644d5f9faa3ad407b90329abb13346ad917f22e1356e0668afe9ab31edc37786009aab09c432c46f78dee074a6a9c6990d3a06aa6a8c33d06612eb60c8827f03a51f2e25c87cb0fa51cd601e80668e1f0e7c22e4111864208ec38781110006004c5d6470f8e6a1ccc3b0870f0f3a001403a4d4f86d20a326a6c33f22552eb61378bac9a9302cc0754d4780aa28e26a2c3ad0d3d0f8602684f507c1350e1d6845e9a83061c69d4d318e5e1fca589c339162524ae49580c9019a25d2495c92b019629ba039c0731a6134fe36283390da534f61dc86818b2216aa33fc67f0d0245f269dc54b0b1534e626c853715b6144269bc6cf0d9a34d60ad8159008a020a1f1c459092d0f462c883e30c3109a61a5864500fa09a21e4c3c907a2009a698c13d0fb613a2110c01b044134be8628ebb080e433a696ce8b20da101c8374d2b8b2216b4562cac5101134a635786090d7d349e0de8262907f20fc0314d2581962bfa691cd231e3211a478a4d2388d611b47f34d218d5e1afa68fd0b71fbe0b6483f4d1b81d23f5c7db81031cb1345e30986be9a2b198c689c74709c534463a386629a1f3db47b2812f1df1343638e877c9a170a5406482b89a130a5415c4d058cbe1bc451c4d038b2216b2680c6ad0fdd33fe3bf874715fd140635680e9019614048bf84e499f7133c67cc0cd22f933de15c8cf58e9e1f82678c72f0f2533ae38e85aa908b00ac251884499d333ac6748f6f02623caa675cceb1ff133be368838c99d73d9c0998f1e99d304b40978efa8df71bec1f64ce78092020a672c1a703521a7a419c39d1065338e22f846519c315140714cdf80de12943ad4cdd84fa483266dc04519b3092c0414cd79f1a10447c34cd5848e066c1164cd38082019a668c4d913b1333e2c885ae999b17b431e845c9997182c1fc4c218a5611325d6c23b17592ece02580e0975b01d4935927296eb1ccc387807696d302cc0884b67a2be45845b2c63d0c652d3e05780b31dd92d2672e86171ca92cee0278026843f09bc143821f24e52cd625585c707dd2cce8fb82888a2f144c28b83da966309740414b1386be0a9c1974b018b1e16b257fc4cd09c92bf638c87fe81c7136429c40df81c6006c06f4adb874a0fe21f1c5ab0ed620821ecc3d9003e0f8a56bc68d0b792b163a782b691ff1a6c2e048fd91fe1b7447e4abf8fb220042d5868309c52ace26984f8955f1ae42884aa78d720be2550c3410da52a7614f82cc94a30d041654a1787a6170219ac1a5114108a611483349417193430e4a018e521e424ffc18b070d27a62a389d9824614e24e6c55b0a61272e035806f1152133c4e4c7f10e5213922cdc59d0b36) (ReplayFast.packedGroup 6 0x19f62ca86570c3104e66c5867d02720cfc09180e102b9362e010822e9aaf343415d4265838209926a7c74709d50eb61d685a49a970ef48b649bb8d8a26ea66ec6b50be12e7e1a18b9e8f9b009c06d87cc98c71574631476b90421dac3404cd199a21b7436f8c4c99a3317c3718c4e8f2f2f4c3cb4c6f8dba32ca5e9c6df0dc633225e8cbbf15161b745464bbf8dbe1b8c54d4bbb804208d25d2c023003e03825cfc28f04d92c062748ac58e8e201a525c7790fb20ae434384e4947f446c8c28afe93b318146da49518d7a39b247cc56111f1240e2ab8d5c91df23bc62d49018426091c10848f987d6442247acf930cee3e32477c65318a9239632686571815236e32686571959235e326865718ad233e32686571525233626788a91197461427148c38ac231ba460c0ab01150c9e2b08d1a834b0c9c0d2923a917f22fc5d086dd173d22fe37086e518bd22f63258c58916f1b7462e48b594ea1b7453948ad87d6174a453c5950d52229614b8d108c43165432b86208f3b229437286e70f39229645286df0dba2ef2452cbd30dc62efa449cbab0dbe2e923a2c745151a1b845254873877245b2437ca3f10dd21c66f88c0e90df497c5e74825904a1b9c3728cb0904b20945dd485b86063422412c6df17a11ff67c28f930db63e3a3e5c7cb0dba1b9452a47cb95361b8452947bd99521b74653479d996a1b845de479799661b7465847698772333a3b2cdad09d51d8e2fd8d3c8e8b1b9c39dc6df14a91b662fa8ac48daf02943e5411184e6044233ac0b50f7919263518dae8c4b09cc6a7461d80ae33721aec27906b918262578df48bdf00cc6db45e7881a17ba1f1c54507c515d604f87fc8a031334280453184f21e7223bc0a90f2d11362a18674865b126c22642e38aa2365212ac5f51601094e2a38cd0849b01ac0378d5700da362c6a542438d861b1409480230d8211940b5805c84570a846ff419da13a426c2038ea0827319f40414089910601ac037806900da090c044863f0c7621c447c81af048a1d8c3c68607114a067409c8f391e4a18941968f5504a63d3a09cc19d0112090c31d88f911061824034806f00da18fc43881af048a1da43a28477076e230c1de88db0ec61e3430388a50fda1854233806b0456401c8298139008e15540438531024623ba115c19d0112090c31d88f9110601a4037806d0c7e21c40d782450ec61e3430388a500d61894115824d20ca400c196906304a71b5c482419d8112090c31d88f911061824034806f00da18fc43881af048a1da43a28477076e230c1de88db08ea1d8c3f6861500d618ac0ce8f1b04a6155429a853111dd094e034806d0a3a3cec2ba8764833b022431582430c7623e4441860900d201bc036863f10e206bc12287690e8a11dc1db88c3077a236c3b1878d0c0e22943f686150d9e01ac09c85550a6223bc29a9001033a093602381cc827301bc034860900da21c412287690e8a11d43b1878d0c0e229439e87ed08ce01ac28e87650272192447785750a6104e6035806900da216c0438139008e15dc82a40898486220c304846700d601bc034806d0bce240412a861d1ea23ce4792808910e2191c17187930c0e22941968f4f0db22412044c06900da01bc79c86090112000404882370c86094c12688f91e663cfc4598289104a1dc43a2870308ee16a41db8f531186018c21e8e268c3b220c12185e71202182423386cd0c3a21c432382e30e761e4c30388a510de216c3e3864908c121be03580690276033c06388db10cb118422f84d30f9b0e7c27c47c788c2117c01283ab13b208ca33ec01d045d132e2e8800484ab220c12185e70cfa095212ec8f50dbe241212ac90104aa182423386cd00d601bc673808501060114438864705c61e4c3f98607114a097447785331152132c27c88da84bb048c29d42558c121b34363808900020244037806900da08dc321825f04ba095447c9053211222cc41282890e8a1dc423b8703076e16a403188c3213e10f474f467d9106090c30484670c3a020c00f845e8c931b3c366861f824614e434e91548c3b240433e86088c0f01ac03683268bcf090c48088830486182433e846710e2179c32342e380de01a403682e30e461cbc12284770c3e06b41d8858d0b2a16fc30388fc8bcf01bc034806d10ca1f1c3e6871b0e9a187430f82450c9216342ca81ad11fa1abc30285bf0bce142443048658aaa01bc034847708ea219446d83b51186148c306851b11ea23943738d5d116235f444948658a42147c46184b111e919f603780690c8623e445988250e8a11dc1de83b711b614844614243910619f412186dd120519f631d863f110619f43e6874d0dba219233ec8830c1218ec034806f08ee090c499876508ea12cc33e48678dba1b9445a486580d201b443988fb035e09123b2c60900de01a403688f30c7e18ec43688f1035e09143b4874508ee0edc3b248638c2622aa413c18b1a7519d60918de884871824121806f00da19d44598a0b10e6190c47d46758c1201bc03488250e8a11d42598933048619d40378069104a1d1423a84b308ee24cc3b2c67d11e222f41de852111ad19f6291851f117e0ef445c46758c86218c291886c848701bc034806d0cea187441388250e9a1d1433e82428ceb01a403687650cea090a3b2c06f00d21da43a2867308e918263048641119e)) (q (ReplayFast.packedGroup 6 0x2c340d786a7052a1f2415d4471996a414c28d8c02866711c450443278e921e74702879719a216441998a3f099e0c9c5e88bd30fc21d1c3a786630dba284c3b28b0c8cc731d458786ad052a198a193c749067e0ccc51f85710f2e1e7470282a1063216dc78c82c9059604fc0d680c7071a340c0fc86dd18e60c9c5864333867e1e7409183330d3a401e1b0833097a72f4466890071ab62b9e36e8c728e932b9c28a879d15ce34447028d1b0dc61b7c5e88bd3190e2c8c65085910d5a155c26882950e91346e269833295cf1e747028d1b1222094c37186df17a2317c5918ae71941427e1de83b917bd094e2b782529a371e747028d1b213d435662490d3852a0c1467b509f8dc61b7c5e88bd3190e317c59182950b221ab4266865d0fae356a68dc79d1c0a0cfc15083190b6e3c6416482cb0212048c0d680c7027e0e342b881f90dc61b7c5e98d1b19412f661de83b917b142765628cce9a230cfc15080d706320b2a621cd1109d111c628d8a8115f62fdc2388c42a137133c829c5fb1c2d340e63a8cb5189e2bfc3ee871d1a0609542f98d21195d3d4e19f80211ea5401e6278c751ab62a32801c65d0ffe340a800c3b91a29236e46d900319693d5614a8305019a0ae27a7c743100d2446358833f05420c642db82c905961afc09f89109e3305a40778021055e3c623a4c74922e137c618e861e9a3737c42ab92770fe21ca457f8d1b15dd37c66208c87230e1f7438e82551a0632042f98d209a57156c2ae8c6899f7328493b8c86841f156c10742e98b22186a122c1af048a0ba415e433382460cfc19989e899f3151c091833f1bf20ccc0b2853b090a056a61cc1af1a55308e3bc87269837007401080e0977f13a4562868095cf0a541828cfa85cb1e0c1724765860a137e0d78df088e30ee4066830508e110664038743083111c60d7876483772b9c0748c3883431b1478c91550042009426f8ce4828b2b142d84139837633440a28139024604242388f4f03412e6e60d80e915b106865e88797147e308c26780cd1391051609c879d08e206ec0a28b9a827306843ce84711e9e06ec19f85b70272334451f84cf0c1e16dc6688bd120a60a4c34886bf060233e20d0c79d1c0a11c47a781bb0a3618340d0810902462e6c5e8879719a2308c3f88729177e356c1828af2984728fc8008f550dba308a5dfc0cd0ef61ca415c8d5b052a2bca5cdc12302123d3c19f82a106320b2c35f80c70d5e1e5c6688a3f099e13943ee87d70e5e1fb480086dd200d0686306833f034128fe64889038dba323a2dbc2a1063216da449c295099e45f23e3c15902b61d1602280e088e306ec66887c71e9e04e43a288930dc61b7c61a8ca117a611c460948939c0a146c37186df177e321c650890316451d1637386df0e8a20947058b9b088e11c45ca851b1126033451f5089899a34523e3c1bb19a21f1c15086e30dbe3d3c0dd833f0f3a051418c90890596146c0638c35190e32845e98447147d1f1e7a7833f0542048c8aa83330a8e1f1c29d4139867e048c0dd83330271425606080ee9e4b3c9488d45b7a2d20b220a2c33f0d8a0a8418c82c9059645a42db81451541422618c844d8d7e1ac429241a1889a22ac18e869122d23c648aa85bf034210cc108507f8dba27f2832c64d1179418e62f855b188d4156268855722e1414e2268f1922d2007401283db0b7d410634886be99ef033467b5007991e308c65684470cf9400e3258caea00330947aa8c909ffb0ed48b641398246151c09c853a9ff30a541724471899e0ed4258844709c611c47f8c7230fb93d5626791249abb071c2e145eb879e167630885ba889b1a6c2ce8f1887af15746ae41cb87ee17aa0ddc33f03960f341eb844d0542035c16781bb1ea93eae2ca864b0c35072e2a7833f089a0a8406b84f9059e135426b81ca889b11345e84f679ece2a1c2ab8a7e9ecf15742ad8a7683ef0e1c0fb83889eaf0ab41984f55867e0ab40138f53823e3c62156c2ad055e009a7a8c465092d38ee1828b0a889b0cfc71d844d02460cca71dce3b0a2a15c271dcf511e9e1e5c3ce8e3b1c0a1e7428a852109823d543718ca1186a321c60984470aae3d4a7aacc2519222c3c2238305196a309460184c109660c748684e3b9e9e1b7436f8c8f1846111c7028b0d0a2a31cc2b080e91fe203bc01082af1c7518163028d209ea712c4885433382e60cca7a8c4611e9f19046a64f3f886e132279dc33f1e67046c1984db58c161afa30fc60b1a4104e62a3861f027219046da4f2f87d61922795c31d1fad3c963c387f09e4705ec09b4c638ab6318a78fc68505753c6611791549e2b15846364821852a0324182917702751e262ce81b90b79175641087890ba93a7e027804b09f139de36282a71cab1acc34f4e3b867208bc1b0832e9a27344c3404e39899a385e1dc8d3d1a27344c4034e118da21262707c3bd119938360f0820a9c1732443738bb69a9b1b146a64e0989fa3c12703c6ef0f6d38161538b1306be1acc1898de105ed38062d58d4f9a9e201a6ffc6b306260bda6fac5950cae22b26f8c295056d36de68682bc9b6b0cfc2a281230a721a6434e916906621704240816502b536be362833f0da535161dc84ea99ef33dc6ad4087808e021a30fc547067e187a1d5c3ab1a8936b62f988aa9b17362c15c4d95821214e26c5cd4f0efd) (q (ReplayFast.packedGroup 6 0x34728abc4691bbd4516251839507d906a6118822d0352177289fc62d0ccd253e31d8611129d37a62a18de899ff33fc684513d8c26210a6b5cfd71ad63ada89dcd95026d44de26684fea1fb101c87e51358a9e45ba7e2c2d705aa3f12803c69b0d1a0bea32ec2970cb911160c884451bd540062aa9000942f190450b45ef813a17ba1f1c63d07c504862a3812089270cec803449189261b34248512d85aa37aa312c27314721dcc312512b809a45ac06e512582f2428a88fc347037a0b22885c5bb0f120f22880c3470da50f6e02683daa1eb47245b450f3a32245d445050a3899e032c27287db2321044604e81109933151c64c48458132211284ec69b0d1a0be284dc34503161d7a64ccc9902da14f2843c15f02b602dc5d9507f809a0382828c16502a9047e013811f1ead35c66b78e6d1ae238d2215d1cf08553cde362833f17e131168439051047e3cda4d9c17306611ad61a98351136504860908c4483971ad40e55059a1463d0411f90588aeb00d42ba500785420b2a801c39f004d400625286369ff3225c02e46a7a5220bea08cc11902b2058c06243038d4e0c0a08ec11d0a712a7e1a88a9e9ea70e7471d4f2b8b7a1a6c1644f1981a2009a71dc2a3054a009a155c2a9055536b6024922485570aac0134da7984a111c6484d7781ae0b426abc4d10ac2463a698c69d05ed2a961a8835315490c0e1a983031ff1346e25991169a2303f48164b27964e0d5455c4ccf8d66333a681c0b901761a7a67cc63f0d821b4a667c2ab05ed32ce0b381589933151c29b4c8d86aa347a633c6bd217d311626e853897f318fc1a586c117e3152c3694bbf808e020a5c6c6dd18212e2e36e89e093b72e2c37086dd13b52e2e51386e513b91ad635a85e8957f2fcc544c6dd17e929de8b3822a856f369c15b4a599fce39442058fe29493062c19f8361070d28265c580e91569046e08d851f027127f61ce83fa9197084c669820c8b6f133c2668c6882471d5c164411b8236282409c851902450abe36e8a84824704e419f82af0b6e21bc09c833f055e048c2dbc18b0b6e0cac8c147bd8dba278a3a4c6dd14bd048e09c82a705420a4c45f81230f7a133c29189fd11961d2454486e1144d232e26781af11960ee454489e9982627563708b928f7b275429187bd18e21d223dec9e9077203343de49e997fa1b845c649d58a462752091c33f0a961b14369869d024627a429e84850b02056a4fec4cf0b2227f453e8a5d14761ab480049fd8dca414c52149d58b2229dc5428a3114b2133435691b30ec522b652486e515091fa632588ac82371fa408d49d38c8e2a82465d09d1b911fa628c81388e9327544ed909b13a514be83f89fa8237046c50444e383d20bea193c319070d06863e087d082371b1419f81390a961b4c7a987491196381429185b7021205a408d81a1064e133c3f483b909c61f5c3f6852f0ac21b7464147e997e231145674327987a244457541a18a4631746428cc91642304426786ad077217ec19380e9157e15543f288270a06121c1f58fe90c16331208dc1390e92232c7a985b70212148c702811b0dba1fa426781a10d5e319c1dc8d130bee31fc6228b1a8b6f04e40c5833f0a9616dc3e341a18fd2133c7028527067e06840848c67077236b468947e98b2230fc5f486a50ac213444fe86af11ae315c2fb83eb231e174c39687e893fb30fc2688e0515da149c19f81a102120c9a08dc1390a46381419f89fd099e2efc35086af17f2414c56989e3181a17d4646811b14bd2efe7028139177e414c6598ad317ea325e8698a5e93fb04e42918e05067e2fac4fe8c4118be2bbc2fd84d10d5a323453a811b823616da646c591035e0a548014c6797e62b44622c561064d24462b084d1064d232e4378749027222fc26788cb0d5e148c5448bf90dc22e4c4888bca97f3304c4888cc6919722fc267852702720cfc0d081090a462a245df86e117522e4c2b083b9119614ba5dfc591144e304c1dc8d1309c617cc3ee86bf0e3a0c6c2d781af15352a2637286dd20a62e523a4c13915121d245df86a10d5e148c6468bf918ce327c6228c9d192e0ee42fd83eb0b1e194c55f880d0ba532366468c990dba31ac64d8ccf17f932666348c9917f613344884ccf899a17d470b4bbf9c0a04e45df8c9f0dba3272659c18b067e0c64164925707192efe19f8c8d19662c0c63484cd177e434c5424cb38dba31ac26690530a462ff2646cc470dba31225dfc31905961afc06385230be62efc1dc8bfa951304e419f854b0d8a1b4c5448ae795ce31c63708bd38dca3282573cbb70dba2ed2544cf530272152c19f812319f2061c3e34a0982720cfc2a586c50c8e1b4a488c3b90bee344a3e4cd3122491ef60d78d57199d1dae33d91a08ecb0f2c27c4757836e070c0134749867e048c80346fda4da12e2238c7570e110cce0e182ce85d31dac17443278d5a1bf2129c3270f7904e612981390f7a094c09c83278dbe1b8c660425384a614543ce82531a221d24702833f1a363c642b8832718e22a245858e3b191a32cc07485611e550c9e1298d1b0f3a381468887490b222f4451f8333035e11c426883270cc72c3c36e8b0c864f0a5418283271aed11c65738c748667285436e8a12864f1a9c3568c7484a71e5c3ce832712221d24702859104a60ccc6688bd1099e033423886dd1426) (ReplayFast.packedGroup 6 0x3e2af88a306d2079c7788efd00760d6c77f8391001e3c1c20291ff0bfe3c0c0b38f05095213f41f6858908721ec434983c308ce130a1adc1631dd60da40b28efb03e207b477c8ef705ae0d6a1b4cef3097e0da43778efe86d30da445145fd8cf639121b4cef3001e3c1c2e5855f1dfa10141c881671e0a12a41f787b723561ed42ef85fd05be0da22fec1d500261fe225fc55f1e121c840078f071de6172425f8ef123fe2eb43ac87150bf912fe0078f070082334c8a584291e0612fc77f47219dfa003c7838ef30b9219bc3388f031dee07e47788bad0eb21ee40b385891e0a44c42568eff080a0e44597400f8e423bfc0b2800f1df51c86390883e8e4b007c033472182ca3bec1048ef9040e3bdc16a816306b63baa007c1f5001e3bca2ffc5ff15590da60b28efa86b70d6c07d8e1286b70da41398283060210a40b3855f19a6019c7828efd1de2007c390879b06b61b6c1fc8f090bb61794106472188521c846f687ab0e4a37ac27d8ef30ac644cc0fa8f011e063c1c1c991568e4b352477680f90ecd1bbe0b28efb02c609f40b08eeb1dda0b7c377872523562cb40eb46ef9a9213ec21481d99b9e019a007c2011de2082477c912d0eaa177c16a816102c61bbc60a8eec801b015416f800d241a1bb46f6801303b10036006800f1ad9230633b88c0982b352477542898cee0a225a5c06d04f2483259dc3a316752cbe1f785cb165d2cb62e286689147058c775483f83ea3bca2ffc391165a12742ff83ed0ddf058c77581671c1117fe2d4803b0f721c1c3db86ef165a2cd470988a31dee19ec41f85fe966b0294031483fa412127402c80ab107e059490682731df5228e2af8efd07222cb424e81f923fe228c597c1ed1de512fe2af8efd07223c2425f866f1dee07e44144b2d8816100c5568e12907f17140378f0100da3bd425f86f71e1120a62e38efd23fe101459a8e070bfd1d9e0b08eee832b01b40ca40018b9238bc000800f107d12fe33b82750156171c204849d0ece1f4c41484bf0dbe197a3b3c6770b8e10243b38602955b157c77e4aab8a1a44ca194c329069608b24eec2c9231a012c06e49d192de307c60a8b99224a2d2a099c1331a1d271e5978b7f069e2c724e2cb17178e0d3c5bc49b5936a2b041aa8b2c936b0d4c1a88aaa93572cbc1a9835115591ad635a89b5138e0d544ee46b58d6a27141a789d08333066410a490d921a08f411c8f10921b3c3411d8fbe920f26ac48680cd120d26ae06480cb135504762a3811c9f5f15442474d9f9b3e040c07d8fae9f433f147d0846d1e053f1623784691e01391623491969c5f09fc5544d7586023f1468f49c992ee0334496452d819a032c49844cf899e27242964a9f86a62a7a6b8caef16ba0d3c5d04b6396c62be41a78baa9adf35bc6b88d751c5e03d47224ecd8816100c7665203803a00941ef517ba2f60aea897c4cf0196139210fcf8d1ef23e0c7bf80ab043d3c76322912e9d0340b407b8fce85cb1ab407482e49b8717cc2068dc29c3f172c76c4d9b9b363d126cccd991e39387670e8e1b9d02386c11c8e1e9d0308ec11e8e80a4031c543ac51ff9de216a477e4e978a8214f25a4cb491c9139fe27a83de9c3b387473f823f1d2d47f626c853e9b7f19042dd4a178a9a0f4c6df8a16a3f7136c43551f992c21b744b151f58496486a626c6dd189947ce23e84c4a36746cc2d5517da2fa265242fc48910bd47c64cc86e512b947b6098807682ff02ac0bf51eb8a9a0baa4a2c31d128947a6284856290d721ac8f3c16d0a6d16f60e086430b7926ce0b689b28fd317e43f451e58f5a12343218ce6a3c7014c02a80591ca5060e2bb81828f470db413987a2a3c31b34367815aa3bf1b0c2a186d2a3bb00f404151819ff20e7c02e4ff7a2da13348c0489586aa0a6c1914133826622540988ff68f5f08fc04e8ded0ee21eba8edc6410b85476605b80bb0a71475e2a784f8a3a70c3c41b4133826622528e8c2cb0d961a7a2cec63b0b3934c63478d309ff708dc18f822c8f4b172c13e87a4965f2f3459783551585132e25584ca9ed702640314f2d876e16aa790cf21026204b47964f219e4204cc7fd4f1d9e3a3bfa794cf69025e3dc278ecf73025e3daa44acf29025a3c723a0c8950e81473e01080daa39b0d140ad45358a6a1c3a8e3c4c50b150a1e11d826f050d4716672822ca38311e4262437184860dc28dfc27d0eb546ee2058f5ea363006c8d851b98046006c31e863b07b90c9614d8324a36f26bc45089ce9aeb03fc0bb8d6f1aea35c278dc06d00d63c6a0bfc27502fd087e0c98239043d46c601183dca35303c407c8ef8a0fb41f483782df216541f616c82d720f9469e37a871292d325a42fd899ea34b00fc07051a381de006c0334d59874a0ffa451c5cb1ab20fba008c8a307de004400b8658a33f0d0c4a2519d816a03ba6b3c0cd1acd466e0678d08a32f126c25d5041809e07326d9c7e5076236ca56bc31b038a410416486cf15ad465606584eaa32705a42884d438d32350c29e42eb8d820baa374c2d5225a1596374830a86df15941b7518586c60e2a56bcad70d7d45ae1a0916aa2fb1b744c951779be20c743078d7d223a08328b8c30d231945ae1868836a2cb02ac24f91a2a2c3013c80140bd9eae02f4013510f894a127c256910ea2b317442e490cc9ae702ac6b94d1d80a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4824016809500ce0b4c02191a31dfa13ec085c403101500b60078f03093a004477581691dda01ac0058ef300ae058c77780a902de3bec13e920d2412042a008c00f1e0612740058ef300ae004477780a9005a13f4782817302da3bec776827d05be01ac90692091bda03dc70980950217100421e84331e0e1efc77e409580163bcc66981ea805b003c78180111dde02a424e800b1de6015c07b8e13005a3bec0b58eed00d6042c0e5920d24120fc420480948397002c77982711dee004477780f71c26080c25f8ef88217004477780f71c26002c77985cb012b3c1c10491a8805b003c78180111dde127405480f71c26002c779827d001a172c78384bf012900460078f03093a002c779836902c2059c0b28e131dda3c1477d80a509fa1142007c00f03963bdc0168f070022384c0058ef30872080c0fc8ef91de244b40c88efb02de3bac16c81d50dde17140eb8eff003e0ff408584c8801f072c77b80111c26003c77781f11dd6080c8d441f180163bcc0b78efb04fa05a477680111c26072c77b81f103f23bc40c8875525321d44344802d1e0e003c77782031df20dd403382d506d620748ff801d00520d5c77a8ffb036107c600884391c25072e0088e130872072a0e9c2df1bd5072e26484c50a92002c7798271005a3c1c0088e1306ea019c66991ff23b6007400f80291de206440eb81d30ea21a240d8823704723bd4117863d092e18b43178f09039619c465c41d78b8a172c89c8efe805b0044709800f1dde002c77982071dee09c405380111c260804778843b001e3bbc0058ef3041246a4775816f02d205c40eb8efb1dda3c146f6806b0c3a12a40168efe83d737ac77841d780163bcc0b78efb04123be416a8db0812b082477c402d895a12947848f01074a379a008c02d1dd6058c77780110cbd00b60088f0701ee10dc0468eee8023002c779802d0022028477781631dd6059c78281651df620fc16f85cb081a13f43d2801710050046016800b1de6025477f85cb081a00440c7c27d0f6d02560058ef3005a33b404a8f0100de108c3cd8efb0c3a37b40c78eeb02c6143477783f70206008c1738ef8831f09f416f879f03a21714009856907f9049e3708566812b108c04a400184fe000204ac3a500163bcc0f285f319da2b6c2b191510b8a470477e802f0826018c38091cb1b4a3bd404a915f19c61364093817d99ca08d204ac59f0c5a17a2016c1e51e0a1294780802d0802104c8e08efc805b2cbc784808f03ca3c142548eff005a1c042528f01074a018c014802f08463bf42b184790a2e130a016d1cb02fa02540058ef3005a17146d281d303ae3bd40c7801303d63bac16f8efb02ca2ab20f5c16902e23bb478284a51e020e94316823508ca0c7c40c402d805a3c140f2c17102ce1d9a016c4a5056a3c02005c00b1dde003c0b1816102ce05947098eeb1dda3c1477d820501f601ac7848ef903e607ac0f28f071dee3bc40518273005a07c478182251a3a12a42528eff1e02179415ac42315b50896209840d1dfa3bfc2f2841a83e31054112400b82ee002c70981f103ea07b477c91a91e0e3bdc7758373014e05bc0b481711df60e2c7768f0500d60ad4781849f0cf622bc31242b58016384c0f891a91dd607b477b81f51e0e079c1ba843900ce007c15a8f090ce21c845558efe856b002c70981e703ea3c1c1ba91ff1dfa07c477c843923523bac0f6817702de0e2c77d8ef706e63bc41768eff06b610142f18b8f1bfa1992005c0f7040a040c0508eeb1e123be40b7816902e207cc0f281eb1df63bb47828f071de23bdc139806b005a002c15a8f0305da3bfc20684a91a390bb62f2842305f90ad60298415093e374a005c0f71dd6040c77c82ed03ca3bc401681691dda01ac0f58ef702de3bec13981f31e0e05c478282051e1202842b985771e061c0c15a8ef5223a448c26485c51dfe1004254800a8e07014c3b8876d0e06337c42080631e023bf4200847909851bc6777800f1c250a3620a80a5044b127c68e4205965e20a478380530e2e3bbc0b1816102ce05947758eed1e0a3bec07d828d1df23bcc37882051146089238bcb2f1052197e78381030d7a3be2112c2810db601ac11284510e2e13ec27e865f1dfe17143d3482990523bcc13f85c910623bac07b8eef02c2059c0b28eed169e3c1477d806b05be075c3cf8755014a177c78187f9107f162496e8efe906309fc0b18eef014220c4000482980a6016c14688290f363bac77d816902c63bb4777806b0142040c3ad8ef90eda20fa597c4ab095a12842538eff1e0a3c0c780842323d120c6200840d08263bfc4188efc8de3081477b86771e0610dc046428d8de205940b581731dde3bb4782806b01ee0a3470946f18de2003c0f891a91ddd1bc670986f100d63bb40b08aad81ee3bba378ce131df60a0407d80f71df23bbc0f581f303ca059c77b8f071de23c140518671005a12b436d8d471a3a1bc42068413082a197c77f8efd1e06171420d48a381463bda146c4ad03ea07b40f88f071dee3be413a8671014e0dcc6a38773051920fe0f58ef706da19c414648299c260a043dbcefb0f3705940b787679dde1d6607b8eea8e433bf41c888288ddf06446d881d504e2172c2ffcef7040e3c1a25fc00f01f23bba1adc3b1001e3bbc1b5834d035a0c0478385bf080a16a45c781ed0715) (ReplayFast.packedGroup 6 0x111a648c5f70b1e3cb20d5c5a3035513a640c84e8991f0ee47004c238bde47dc90e497b953e2d0a296c52d12f6032453a494b92c6252a0dfc1b5037e009a4b1cc2312c60d5449a40638802018a632c09b0f41309604d807898470d441a78948983f14641a1879c9833306481386712095306633d866f2055305e28c879c982b0ee41014bf79f0a40b40788fce97db07bc8ea8262938b46c45ba427984fa09e4833400d84e206443d7800c81c7142c0b480e2936b26d44e24b7b8d221a5c34e817c96eb1d6429e4b4f818604a227fc4d10ac213fa457c79b115d003613e800c966b1024766445588aa47ea143c09d050d25161a18944966712846b9411b8b4e046a597c4a31b21189636086248217127408547658a9a1d922cec5990b392b5e0158f6a9383150c4e0461d828e1872556c439247920ae31d882a955701a478d4aa98c1e2b5a056c0590159047e19f811e9533136464c4675803619d254bc5471b5d19565f68bfd0aba2fda196c04b2315068625284690aee0cb40d08654890301241cf848107b929c61bc86d293ff0274599807493931a3c6fd49bb8db634124abcd89219124367a79118915f04e43228d4c9147109c6f348958962106679683b7083121ae82486bd206521061f58ff6907f206443943c98c220f2241aca970dba2a62419c64513751c7e7fe83b50fba1c7c88b4831a2fe140a414c3bd1a96206667587dc9007163c2fb85d284cb190c1a1828f04c916b60678136857716b468682ba9003328408789a68ff7425c7a6823b21551f3e7408eac8f9340e47ed80f71d750f8e22c886b09ba0374026804507c51efe33485dc8e2f13d438b47b7809a39fa038c071121a3c3a3d3c17b01d217fa15dc29705751e966db82548f3f183c6be4619a03e3f0c07b8e8a888f111c3e486188f3718f46a640118c7600423c4c0350782469c03b4771835e20043bc8f1f0b591db684f8be9076e305a21bc43709811d9e06480cd12ad0ade14b82b6864f0d041934759a3ce04a23a8cec908d63b1a392cd231fc91c861a48bf08e2f01345d283de80e301c44868fbd047e3f22381c07104763112380c01d0042037237bc04d10090b161628bb28de3182c42146ef9392032c0648a708d13405c793823d203919f61a783551729197e2528c208cb3056c02281588c3708747d543238c3633c419146258c7e454a30ec045010117fe0648305020a308c68445e396f632421d3c3a707f50afe35f82bf0d3d175671d8ff90d3d17165528aba8b3718fc14845698dba30922b3c56b0239145e012822c898700d404d812f16ea044a25fc59b0b7d0f2688587890b360f246ae4477877a16aa1eac3d51b9911461a0916b009645c2227c347037a474a186c341053e45ac1869189070910ee011801f01b5106e20d80cb019a24ba20dc979019229ca1f8c0cb019a24a21cbc6cf07090dae1b58f611faa040472b436b86d638fc07d8f8c86d703d40798eb486d3155c643435b98ca15746454357991e34ac65042fd86720e1a177c6d1070d0bb60f7838a85cf35ac1738fb701f639e2173c10301f2396216ac68f0d3a0be215ac67d0b2a1752123c34513fd08966be8dff03de0e12104cb8b13c5081632284c4832b09dc0ca4203819e33d427541f3843a22520f8c459105907ae19f86c505dd079634d868d05ed02e6368915b05a202e402281530102153406e41d9815e0b7c22241d7868a0e220e8c03f1069063e2958c1882db05ac8284095868245c2048c5c507e100b60178411166900462cc85c0801f18b411a400d85be0742005c46508be151429c4005846a3544117400180163c140168e13000210040028eff00ce007c3fd400b805a384c0008401001e3c0c00880051dfe002c779849f19a6019c778801f00860fe477e85c5081e00346c985fe805b00040078f03000a3bfc20884151dfa3c1c41985db040a3c22000c00f1e06000424f8f05005a0794709402d801e3c0c000849b1e02127c78280051dfe10a48f44001831e384c0028eff0852003c781816d1dde024477d81731e0a15dc0088001001a002c7798cd300ce3bc400f80430322364c1fb8efd0cb23bdc13f82071e123c1c04a802c8123003c78180110002063c70980051dfe024477584290a1a0762048c00b1de6003c7818011001a09f41cb400d801e3c0c00880051dfe002c779806f00d602447808eed074a05a40b58eeb1df6003427d842907ed063e0b68eef031e01ac77681690eb1063e0078f03002200040058ef3031e2aa20eac6e508ed072e37c84b882db003c78180110002002c779836902c205947098eed1df601ac13e8aa88023029405486f0800317140028eff0002384c2148010812b001477f83a500163bcc13e82771df63bd40b581731bc900b60078f0300163bcc02b8f011f420e4c25c87d30fa21f3c3d587c10eb6455c227827704e23bc430a8ef51dee066c123822e8023001477f872507f100062e280051dfe00b400083f915b60e747808efd00de0042016c00b031e3bca000c5c5000a3bfc0058ef3084e10747838efd000200bc7848d1d00da01bc77a86f71e0100460178d1c800b002c77980111dd605bc77d827d001e3c0c0b18eef015200b4709840b093a00142e88b2d1e1100b60058ef300ae003c78180111dd6058c77780a9093a05a4776806b02de3bec13e920d1bda)) (q (ReplayFast.packedGroup 6 0xd0417288ab0d22457416581ad018e09542668b90973b1b744d2425589ca1f7436e871d197e095466242e58312147c04a83190a320d041c6838703f60d348ae82d10526031c5c884cd09ca1b743eb82e516411c7e259871e97231b746424b898dba257e4d28b832146327a04ac319068245ac04a829f0d6627746be80b509c52096412852312bd25de2fa8d6c92bf257c4128aa917222f3c5e185fb0a3e2e741dc80cb09d61f7438e8d87179225c6357831b1b6925464a88e7a8c870edc5c443c98c860f224b2c6c31ac9196e4b8897707d625920d8c65b03613efe7df82caa02f307c36949d782f6275a809c17912c13fee0778d6e9fef09cc8b24fef8196268a7f2cf1701b9248e06580cd124537960b4919d02c6379208cc0ef017e046250eccc3050a28724b0c9610302264a7dfc69d1f7d15ae2a0856a8237154408d44ff8d4a13fa0c1c0a90305384e3608e129a170c1468544558a8a11523b2c4d50ec9052e0a584f301bd3f2636586c9007a00fc74047af84e21eba112c3130449076602b81d8888b015c22243e38a8a0f8a15ac6570569277614f89dc918309d4460470385061c0a7e2d1af23891fa635487e894a3013440842dda33a03bc1528a50842b0c5c59780d91df60a3c16e8fc51f92475410a4bed808a00fc5f6820a9f930a3c54f8317037a35dc06c8fc501022fb2135c23504d50b760de82dd23aa3f160de80670415349e22f8f0c968b061c0ac4215837a085469344d78d3a135c26a875705991bde1dc83b716890cce37b8333100929de53b914e9aef0d246bb4fbf85463c0c1ea8e3a9f7b03a461e4fb7852206627d5c16b02b53cae795825784ae020a37ac16f078b058c1c3401980321bd41e24fa1a32647f27abc64d197538be14a8ab0938f466c58649ab98c632a219ec3471c5d049619e8023003604947ab48c39356271a0ccc19904250d6e1ad855b1185396676281c3036e3962762c3490dd60b4406a8e3a9cb30d2472c8e3b059515ae0c4856a937712b44dd42cf85460b3a115c3610455370e0678d8a900320045c243cd879a0a8c78145e79b86179c762840f1da5085639a82149f3732542ab8c7a9f332cc40b591e09ed7106c6c54a7786c229da780c2971e013d9e2a08b749e8f0ed46144f438dc22f1279cc3b5185535ee1a58d7a9e5b340c06e4f2b808e012c0af4f278a9645ba78fc1c523a53c6e1478e08838f1b7460641b9838e06e40134bb3976641fc2df456b8ad6162a78cc557195d3c5e8b98d029aa7354c68e45af958a16ba78ac5410da532a66548c888cb3196404191cc9e23118402e4f0f830a0e1a0d4c1a90c613c36269854316ea02dc29e4f09807e13e2783c3e1087d3c0e06c8f029e0b3f5407b8eb49e07034c0134f01899a033c8bd4eff81c6144277ec2a10672457418b81c322d2124c05b80dc9df70a8418b911e97df19542ad856117dd2c9636f8c00953f0c5c597497b8a9220ca33ec97b156a25ec33e8b2492f725ec1a78a9f15a5389e67282329b4705e42ff4b2b86120c1c51547518a562caa392c7250ea203ec234cefb1b4611ac2348f429b4742f42378f468ea31d446d1846908de389a77dcf4921a211b485f4ef984de419a740ce8102b90ade0d782b684d70d2c1354ef780ce084277ac04300cd3bbe0b581651dde350424591e09de705ac92342cf8e020b3a778cf991f3613f47ae481f903e2032419c6452201046e419879b02350c8e10e83229ddf13146a04eed8dc62fba500c64522a50c961a2855105d5043e087912f14020c92566c6e315993bae149915a967b1b8c59e4ed7862e0a3c0de8ed684d7191403e826a848308741204ed7965e48f410a459fa1fe43e4295901283e318f422c81f10c62167c33446d9835e1b62766c2f30d3d2e261de8b889d0305840af4e7f806608f40c9807524d614c272cc0d51e311d463a88e229ca3101c84147e98b2a1fa2722ce5b02063ee271bc0fb01f239ea265c27f09950f061c883c09c5f07243218f2a9c2718f42a48aa09c130d149144e07a032417c2bb905c9c0339b475b85771d6937f6203904485d308741744dfb899a414a41fc3b90b1e20fa559c543156537b6293845c9bd71a7427c4de5810605526e6c34b00fa19141364ceb8bea163c6754db781ae0d248eb8daf8d3a0b2a6d2cd9f1d5d19262c783eb0b562bf43244d93880e3ec26c8cd9f1ca2362607c8e709ae7353c2d84d6d8b1e11da6b5c3b921112dbe2c785f50b5518263048ee121fa441a59ad1c50c6918263048b351dad28ce14d829714652a0634685be932b329410e8b6e92ff26244bf8561132929e61da8a6489433d9c53c8a8082ff12840bf4d5d9aba3d240558f3c9abb027404f90a69a9308e47984d47983e09b2691c06d00d201bc79c4d1da24213e23ccc7b10d260f121aec35d06421e648e4811489bb137426d80268e4b348c3928f1708de3fba687c49d0942126c8824d078dc2321a682c60f108533d61f58d98951b2a3475680f51c6d2a3607980fb1f09258e7ad8fcf0202393a4aac8db196117f6055840f0bf9132e04c84ca9297252c4b1895494f32a342b08a7899533c546544ced8ab6155c5fa4cdfa1c2456483b48c18942230264ccb4f0a8a115471d4b2f868e06f41684b2b965e2cac8a24477877a353c23b48978046225a247c4951a0e123a223c4d1021e) (q (ReplayFast.packedGroup 6 0x48c6be86bf1dae198416e868b0d223bf416482cb0386334c92480dd00460f7c1fd830b0b12371c323847b0742040c07d8d9f08263ee21d0c9b9031e1014610430b8bce1822091c52506ce02541808a9f1dfa37c41a082b30742048c2c183fd0b1215fc193838d046205ac0fd820703de19948ad82d110221a740b7801f00520114262853908ca119c0ce810301f6364c6cf419d831e06743ae830b04372d2407c82d91cd50676180870d0f860b9c5fd819d01f23094723823d1c9106767398e5f1cea0e4432f418f9d363b3c30b8ec682472b8491e852506ce02541808a9f1dfa2b84380823307421aec1a08aa91be20acc5f9801b003e1144022804b02460fec16e86971c1a07bc10d875d0616063c1938161033a0b5e07d84bd14b10676180819d05ae100c83e8e5285af296416b8ebc831f0c0416e8df107f62a7c554816b06fe2aac3238aa10a8215f4231818f020603ec6cf84111f69063e180872505ce063c4078c0f080630867688ed90c2e3a72607cd8914b1063e7698edb1cca063c72b4aab8a9205cc2c5421b8a4a086c0c48326833b06747328e910ca32074760421b868202541808df10a4a2b843808aa90d762fcc228804b1c1a006c00f81230d3a0b741fd804500522a7c77e8233074205ac1bf821b1b3e03ec25ec411080e3faa10dcaab0fa61c341fd91e30ae60c04330817300160b9c39289f7093e2fec04f8079241a12f410d86511d4d2fee70a80f91c312fce1a080dd10220a9405d917303f61a7c584c42b07092b86292809506020d04168876f83f6126e0c4838c87431494554809506020d0402783df0046037416881fb071a1624292834106ce0254180804f15520f7c01180dd05a207ec1c6858113ba0b741ec8549153e3bf41d0839f0eb2145c1c7807f08ce10d46f889fd09350a1e1438a8889370c045848a8906d6027c143876f0f821c2c5f98e3d09362b825f9c0f5006247b47214ae19c7a39046108e2c850f2b8407a8e49050e392a5abc10101f646ea027c04d009e0b42584c301020203ec8dd836a95c338c41438e329513385407a800094ef458c1c649f79dc63b6c30b8ea093733b7475286171dd11566323807f0921112688a90a10c2e4442221c5590886100c224498399a6019c06c82d092d748f4168495792ae303c6ce8eb4929b13d41e58fbe903f19043ef41bb8a3e06ec28f8df10cc22f3c1998df31dda0c6416e8fdb129a0c9c0b3881e929b05cc40fd0df07fa1ede27e90ce86672d5c60041bb866606ea3b1c6e318e90cce6f8866106650da6326864b19010cce18c8bcf05ba37c41a08763070a0ff41998df106320d041b447639be20c641a082dd07fa1d8c199c6bf0d220b2416581c309ea019c199476386820c646f88165071a0da60fd820705a213d469786e311b50d5e1b48356837706ec395cc730dbe321a0ddc2151be20c645e78a7704620b741fe81ba8e371b8c584421d8d360eba0f9cf03059506ee0f980e91f963f4c1f581ba83e72ac458d89c307d6087484741bb99fa287a04ac5251be206ec0f98319012a0b743308df31fb6186c0748a888c371b7456941bb837607ca199cd2f0666192c3268c8101d22c72191c6dd15dd06ee18c809505ba0d046f88aa90cc20c8c35f8ed70d223bf416482cb0386037401187b707f606ec199871b0c3617ec2fc8c768c37438430d864b18ed1c6e26680e90e550cce7ec8fd1080a3f4a0ddc6610e3606ec2fd906521c10c8e6f8866115520c6404a82dd068217cc54f8efd06460ccc30d86dd18f50cce55484cd06661cae82986ad8dba2c5a199c4cd0be62aa407486ad1a663f6c35d864b0c9a0ccc65d432386322a7c77e8df1012a0b7438d872b15c231045aa835505360c8a395c0e90e551c6e3308c4b117a3f6a20cc4b30831186e3b187ff0e361e344c1890f0c3625323c6c0cb0ed10cce2c883b91fa246cc149833286470c646f88a9f18760c8c4fb472b95d22a8c4dc87e9103e186a191c5950c960c8a0f9c319012a0b740f98c1312d62b445f98be91a4a032c07485010fae1f847ac85550ac21e0c3958bfb020a15040bb91d9064e03741a6804b1dd634020f9c09518de07cc4c280cb1be22aa463f8c790bee1da61dc8d4f1a7907ce04a831905ba07cc4a380e91be2269c330899f0cae3f6a0f9c09518de34943eb878d0fba1cb438e8319068237c45548cb10be61afc76b86911dfa0b240d6876919822c5450c81f316ed32c62668e17198232e43528df498df30fc62f831905ba2bb40748df11897198446b8fda91cb23946094c3d8c9648621abcc73196a15841ab43699a560da41ab4c0f9b06100c7574b578dbe304a4fcc6df19810ba64fc8c4b05d22d5a412c825187a303a62ac2c90596012c8a14c3d8a3614842918095187a32c44d18b1f1906316c664855d0a0130f62918870828b0ee40a28872981f095441248ff809a1edc01180dc84ab23fc12a8bed99621b7c6644be781d23f6a5e7c6b3061b0d8c1864b9187ea0eba47fc25510e1072647f81c914a329441684aeb9a9e2dba54fc341051e2a7c77d81bd17da2042438c6e318dd0b964388c1084ab146428f809504aa2c7c62d8c83181e3fbc26686ad01d213943eb87e30a060fac6f88cc284ab37c418c85190a3e025416e825515d62f9c61e8fbd18aa0fac1fe8fd284ab2aa46f883190a32) (ReplayFast.packedGroup 6 0x3cac84d4261801203541158319048e38242a5818b0682098412b8faa84c30c641238e0903161bac34b8f990e4108ae0048319068214942a780d71b6e35dc165869715420984740422782d60562004c317001106ee7f984111fd104a675f84031d8100260048341130604a20cec16905e904a60ce81bb0d82185400483410d12147c35f8d211afa47ac23d84bd0da6070c0db84c10d1e1a3416e8acb099607cc06981e30566158c315845b06164534328865504560b9c094837f1aea347c7eb9093201e089c83a42b387fa0eba0cec009033a0d0427a83a105a106760dd86c100120d041b382b31be247ac228916b22b6453c16882dd0d3a1a6c15180d909e6147c21b81f3116e189436981ef166208b41fe83af033a116c1048651066615c4173816505b220dc7a542d98ae219446ba8acc833b0ebc4ab82550246188c16b82d90cca06742b28db089ef07ec31a44bd86822b8435f447b86821afc34884f50595086e10d80fb02063ecc7d486171f75115640e8e8a879b03cc7e9425594b212f42ac41bb8376147c00442158396095483b41bb8682002423d915b05460b4406c821503e61a5c0dd83cd09ee0f2c4e941bb8682002423d915b05460b4406c821522d6453c0f982330d2e0b741b382b309e61a240dd86d3099237c4554807f116e07bc3238491193211542b18571167e048c16b86650dd2160c1bf857d1d7e100c75e45839b7a303c07c85599b72394a23dcdf1042a00241a081bb038a070c0db882503f61afc6be868f0d161a4434682dd059607cc27986d30c8e11548a68b3f09ea11ec2c18558967f1984172865116433b9c07d8ff488f70ff423d83ae904b0d0431a46558caa2b4a10ac215001106ee0048367037620922c1c56306150b962c182e495c31a4427982ca83e738ec0f94acb9b5e13e2555c54d092d2a7e147838c8c6b458c3ba456b87b20f7c1cf863d004616842b5863480130024544c77506820c5c8b149b98c7e2e7a2b5c22d01ba124a004c31700120d0414789b9059e456c8a782d10d36204400f8df10a4a384c2b549b983f60c5c2268189137127de5658be1166e239464649dd93ba17242e590ce93bb41bc2e39078937337c40e18341062e07ec35f8691059603740118009089a384c34681b7051e0c9c1b0856a84ef09dc74785c71d29257e0e5810301f63ec42e58fa691cb2f845eb856117a915ae11684c50cd215ac66648b79be2383241bd05f047a424a265cd7d1be2132a40ed06f081641ca407c6690c651f0e7658dcb1da91dd61a0831907191a2618c86bf0d22456a24dc04d1e5909fe02683de84ef172470f42559bee43347ec90e118fa43720cec27704fe3a9a004c009033a0c5c1a086bf0d22334c164419d80120d0418b819c8013126c2928ed700123bf418b86890682095435f8d211afa2aa4347869105920b2c0e1807f01ba008c05b83df07f6203c193834d02e6002c74b87750f86040c07c8b9d17f604bc721480f82ee16142c085890a720c2c3ba881d159e0d5459f41cb9c6e3912091c1230395126e24d916b0a4a457415183171be238340f7800904aa453c344869d101e05dc1bf81610b0a160429c881d0dba2c7c6418c9d0ac235d240ec95f18b9203e18b849b229e0d048b5852522ba0b44408801f00120a9434e8327069a05ac0b9800b1ece203c36e87c2901f327c5c18c5d1642043c4d247758eea1f0e4d18b1f18b62e040878c9c8eeb2e2445b449b868207ec18b849b0a491dbe24c84608ebb008c00f80dc8d130d0416e829f18a919967438e8908063a1232ac6dd15a1072e0e58e908ca32fbc32a8ced1805182619985e78dba1b8c60141cb9d1a100c74741238246104420590808247394484240959c4638a42018e2480130254180834100121afc34882cb247a37c40918aa90b060d041b380950602002476b86bf0d220b240e182cb00fe06dc6be8661089a3bf416e80dd2492008c05b83df0996078c0e5810301f63eec7d28fcd1f8e0dfc40e8fe08397160c33081cb1cba162407c8e7c8b0737cc47241cb86820c0435f869105924924347866103120c9c555817300161c940e589b88afb3a4473286511d41132e0f0821283972f7c5ee85f517b5002604a8301068200240cec20105a200fc40840099be22aa40918661012a0c041a081cb07fa2a7c77e819d020603ec0048bcf05ba114416785251b8e082470682330b12191c24581ef099506761b380950602072c54f8efd1be20ff4554866106820acc2be915b106e0b44167869d0d2e0a9429285830afe371c16e88111c1a08cc2c48647090e11ec245802903de119c3ac819c8afb0c0422841cb9be2048c330809506020d040e58a9f1dfa2f3c08180fb05ba114416882cf0a4a08244088e0d0466007c02281ef07f60624265c6891f623eec2658f0a88a30d041d0c1fb14ed0a1e36e8be0839737c455481230cc20d9c04a830106820acc35d81cb0a4a2a7c77e8287106e0b4416782dd04122fcc7068233003e00a402281ef07f606241938bfb155605ac1d0845102e6117c237819c88a33a2411e8ea087433a6c11e8e84850f0c041a0876e839737c455481230cc20d9c04a830106820f644fe804f07be119c011839f0a4a2a7c4ee80dd0ae63bf403f82dd05a2145c0fd89f71a1e2a24143809f03961dd2091caa91be2025418083410a4a)))) (q (q (ReplayFast.packedGroup 6 0x14e403f81630a3225c415f83fd03c219a42f9822b0ad609541b283f3129626d42b288be845725c4193851905a207140878365075a0bac11582558cfa0b945468fe0845709544ab80fb01ea08aa1d6c365075a19f44fb8a8d06d63c4c2378fdc875b09544ab80f5069d0e160388399155223fc380810f064e25c40f08aa90b120d940ee83850b0a138c175849105220eb4105819903861aec79644e3821e0c9c4b885190b0a16241b281dd070a1b4c2c0810f018e058c55483fd069e1c040f0836503ba0e141488647041606640e186bb01ba3cb48ec862706e31c944fb434f86ca0d3c0944071864e01c416582a50a323fea038c399155223fc1938519233a043c1b284e3064e14442a482eb12e214648ce8399021e0d941fe84c715521c04119919d021e13dc35d8371008a070c14880708acb1e3443743719022037403f82c3017645cc1b8869e8a230c9c4b88519233a2aa4063810f07320d94284c5090a2115663618f148a230d942714509898e0d3e4da88c308ae14242c785ab19220ee437b8ad5069e2e5a284c8070e8e351445f43f3951a0dac7e78b571c9d0c661fe83188733147c193407186ca131c35a8e1d00e203dc6cf80fb080e40c21b8c36506b20dc41f98399025e252a27bc4570395138e33e84c78f9e131c08180f91c9d131e7d680fb1cdd0c5e1508e3b0a2e0c5a22bc8c30bee26d2224c0230a860f8622d8b7486b705a40b7833086830a447064327821e1e7218cc461075d0c5e34d828b1c750c3693a8c94859308b4407410f821e148c004410f862e00241a0810f05920b2a087c009021e0b763098d7c8517115c41641f78c963d5a0f1c4330862084a087ca89061a043c0fd83170d7e1a3c0f18185023a05cc19341e3862e043c26582dd03c607da10acb230dbe2c320f1c317061a07ec00486bf229a071469481f9030a078c10a82e683ef0c5c18681fb021e132c16e81f9062e06140e5c1cb1d7240dc07b8fd8821f132c0878319062e002469483fe821f0c341a0810f02ce05cc0fb410f861a0c643ab80b7021e0d846fc4215842a09dc2fa8c631f3509de1ad8c9b0aae320210ac1f30bea32a20f9c35b195d078e1ab82e6821f0c5c18681fb068206dc0e1831903e6132c35f868d001234a43ab80b7017606f40e2867503c607e40638cd50cd2085421f810f07c108563348cd503c607ec0fc84c7021f2d94005853f042a043c0bb837f0f2e334427183570b6e37142728d750fc2251c1458ab10e7e4642087c1e303f607e40fb834d05ce043c13b895f13b9043e1ad8b7f18b22c7464d810f1341085610a81770892138e66886e3147e1b748be90a316e511261ab844917d9132e28d800886330c340e1802301ba1484004430d862e456c00482c98d22345a0beccd312d5002618b8008809f098c136863f02f900260048cd3009d02e67f484031fd9013e004834112d5002602780090d720c32027c0b9062e00241a0804f031638242658697059215b40f1882706320182265c0b9009e0c5c12382e985663c9a027c04f01720c5c72c81bd051e009445b404f9552013c05c81850ee9013e0278317001207ec10dc6b10d7d063e7a38c50809f0c5c05c86eb0d220d040048d77229e3b1416886bf054608b434d8df103de132c264804f074a14242868669153217b40c286090be6031c10d82e9031e12dc7f38c6701f63b220c7c4e31b3e063a271ccc9193a156c17342e98dc60b9c4fc83b920c5086e27b84e305d228344ca8ca50436423227bc4e309ee28344ca8ca511b6086c84b44f787723342174c2e90f2d132e18b80b90dd61a44004869d030a132a174c8db0ed20ba2271cae5160e1da458544cb864e05bc0b98510897b255c16b8582817302e428c800888a306241c3443788a21afa1c2c6c90d861b1c360805d23021dba05cc341062e02e434b82cb0592012c0048a7703c6018428a889701b902e600486b1086e37c405c854501c615bc69c42cf967a2d0205cc3170012145435886bf086e0d0405c82cf09ee294205cca01037a191405c8b9e859f0c5c6f8843700121ac435f8341059e453c0fd836107090b3e00486b10d7e14541a084c909960594334838503f6059c0b182d122b60b3c8cc84bc89971ac435f851506821dd419381fb0cd205bc168915b059e46640b984bd8d3a1a6c116849116ce144223dc6e316e510de18b8009068210dc8b5829f0d7214546be845198aa138a21bc43708a2002418b851506820b44408801f1be20fe221bc43708a30c5c00486b108a21afa21bc317001214541a082d11022007c8ad869b0d3a0b3c8a78aa91be222dc147822d0d620d0433484370c8e117c36985530ade3e8221bc80f199a1b342b78efe87430b94870404f809e3d4a18cc6c10d86457c364868b0d2a15fc6e0851102d2056a16cc4f52255099e2958edc8253099c0948407082243b2133d0e71d7a102c87141bb8376396a113cd991b1e101c7908001044e04bc7b442618e1e1efa115cd811c7d089e7b884071ee5035601183de801300241a083190456154413085250316091c113800904560d0418c82610a4a035413382471c1207ec35f868b0e420ace0b98eee84cf0c641238e090316154476286eb0d3a1a5c34d872102d64734133848d090a37c45c8858a84c325346db422b80120c6411582611c12152c0c5834105a2) (ReplayFast.packedGroup 6 0xafc06c4319a27a013a06cc0fb01b20c6c02780d305e61b0414f8319036e448472a4319809e0a7c22791d30d9e0c3c35986a6861f076c16440fb8636013c187918d153a1b3c36881b703860c6407d43ab87561b943738ca687572ee43718bc48683349c1d58f0c8443070c1108340879726645bb8c51224a324a1d7cf211e520002187c29f038a0c3c54e8f1f08b6253c2cc86cf0dd644ac1ad8260859b036406982cc833b067419843a9853e1a9a1adca9d23a61b4414f86eb229e134c2248f0303b60d1c26d82f4869f1a641a3909d02d205c429c434782d605cc29c4341836e13741f08756859b1b2c166802685a306041a0426b89ae34748e8917304d50b3636783cb075601fc55541f1853e0f8c22c82cd036e0b4434c868d1f8a07c209bc179026d0d060bc8912865f3ce460342c19b7a36842088dfc854708bc15142a58636013a151c32f02d64552145c865138909ae59d82cc8457007410841bda47a0842027c2bf009d05f65fb817d01fe03e47ad417d9ede03d47d640fb87e613e40db81c32241013e087804f018327a436e86e51729013e4b88327021e013c19d834706921b44367817d058e07140e1839901820f641ef8023073e146422b836501de03ec90d8375092903064b8817d064e14641fe8cd3021e013c19d897102fa07140de832706920d1c1cc851908ae070c1b2834f00fe15fc1d786d10d9e05a407780c10a72008c7a884c4837b05f4669810f009e0cec1b2817d0d9e0d1c4b881bd0d9607140e182c1073208ac1a48327058e146422b834f0b1201fc1d78457037a0d940b483a9052247c48fc835b0cb60ee475e90b102023e52115c80505160f620bec327009e0d1c1a486cf155205f411582cd0d220a8c152851f0d7e0f64135921b0086378c801914684d7013c19d810f12e22aa4193851904560b3428f845706ca0a9407780fa84570c9c0be8aa9009e0d2410ec51f11fd05f61938519155225c4087804f06760d941a383490da21b2c36783410cc208ac16683f30d3a1a4415284570d7e389c07784e7243607d4103817d00ce16240b38161003e126429c83fd001609ac10e89d1076a13da10ec3b9117d05f616682a501de0fcc22b836502fa087427b8bf701963d6c07c8f6e82fb0b3415280ef07e6115c1b284f7077205f47ca44f78cc209dc85c8fe101ea3e5a273c22b059a0a941938519009e03bc19d810f12e22aa436883f308ae0d9407d422ba47a043c027833b12e22aa419385190a3e115c1b2822b0b12043c027833b06ca25c419385191552147c22b919d098d0d064b8804f06760d1c3678341059a1a6c15182c8843b257410e8940868325c4087804f06760d1c367923d0cd2139c2d1834089cf18cc89482910415115e4da88c308ae0dc441f83ac89b705a40b88de887e737ac16643af8b12131a1d4c589044d0dce4da83b906e10d6e81d90af06e642ca145c3df0d1a0a2a1a7c3af03910c661ee91b1200616843df43178da21b3c26484988597252c33e83ad19ea230a115c3fd025108761838bf6837b2b6c1fc83a90f7d05f685880f51fb9034626e8538809f0c9c29180d10542013c1ad8327030e1b140de8bf102fa0acc26341bd809e0344150834d1e65035e5d58bc7174220fc5e640d1809e39641938523009e0c9c06884db0acd03461938519155203444b8804f0a96035c59782cb1d021a5c5f88647090a12341fe821c81f72a344b140d7809e0c9c07d810f06ca14640be89711552031c06b86eb035a0c5c01180ef030e131a07dc04f02fa00944b880d1021e0b0c07d822b068103ee193804f0d361a7428c80d7155203444b883d9063103460278e59009e06f416580d7064e148c37581c50d822fc431e83d90a3225c42d083fd069e0c9c28c852312e2013c0de86eb223e0ff408781ad038a0b2c06380d70d822fc418b80d101de0d9407d817d1f6d03ee291863d07b2146410083f3098e051c2c0858901f604a439288e487e71b0435d83aa862f0dc44da867d07720fca0dec04f1cb2007c193854b037a013c4b882a3064e043c291817d17f20d020dec2c3037a3a0418b808289c7146419344bd99f632d213bc27711ae23ba135d0eb21c6426487290ad20f6185c2e88a1d179108ae0de826a843b1a7410e41c984560724871840f21d908ae877822b21e1116e0e280108517145c14543f3936a0dc446183ad099a163c2d784e681f73f7c76180fb216d0ebe1008128875b2d8c2e28355154a2ca21b4cc8706d2321213bcc5f117a31720f9c27703e50e1636e8f42850f1db41dc83bd050d0dc66b88b2706a20d4c551421183c208421a7c45b09b60eba168c22d1059013e02782bf8a460c9a12ac5411b29013e0be804e8457100c87441c98812101487340718dca1b84609404f809e0a840878493229e070c193851f01ba02dc1988165223e46644d9915522d225c428c875d07f6071413f835b0d8a0a440cc86bb1a0618a43178dc70ab245041738725097a2392027c399021e0d941938071223e06f459781c90d3a1a5c34882a310222944063801f008a08ac2c485810b0a058c0b0804f0da620cc29c859b08ca14644b883fb03c20d3c1b8422b965e031c88f86970392043c1b283270a3225c48ce897b0a1101c61cc810f06ca0c9c03885890b0216141c282d1059606dc0e281c30d3a1a5c348869b02c2)) (q (ReplayFast.packedGroup 6 0x11841fe805105b2036c01481750ca212840f9910f0582048c09483b70206015c13e8665012a06bc6324175841e040c7618e931d4605d4733420fa07a40847ff8175204501462b88051076207cc2b3830e82ff15c416e84c11be21984180819d0d660f2c4a28233035635f41b3808508c20ff4691816305ea07a40fa81ef02fe0b641078b2108f60b920bfd1e30ae2130433083010a122c84172836b16ae05fc75542618a2a06ac6be804f0a9a098424784db05ea0ad4176448f835625140ce8d7d05ba15c42b2838b070e07bc3678dff09ba2d3c264800b091d1596264846502c6123c17a81ef072d076e24b81db044b0a9c1af83390449076e36083010d66125c1e58d7d1be2076c2a682eb0c7a280427b83630c7a0c041e5838b0592135e0b1909c83e719440f9835709ae1b743b141db8aca0c0424b836303b50b5e5b886dd16e5083e180865105ae1c9470e89f5041e27aa284c4c10ca214241ab4567820603fc720430f9eea040473c41db9afa37c44a281db03de0e5c187851683b737c417a84db03b5159618081ab092d11ee16b87c285f71b7423d426188761d920edc363009e19a40ed863f051e04348c2816305aa42742ee826108ba10ec27c41db8cd20d8c02785170d9a1b3c1c3816305aa0bd484e81db2252333417d85ec8a2f19a40d4845d004a168416445118d9e0e3215ac16705690c3e26d82f5213a0c3a0cec35f233e0672284c30106d612dc5ab84b31c3a27aa27bc33906f207bc0f282c889d31a6418784dc83570d141b18f0e833f1b0415481db033e33940d544e79a7a2bf43f444dd8d661a7435344d79b0e201c3a187ff0e321aa41f591170ce6200a24bcc170d66013c18084d70f3a148c35f86f10be6125c26e86dd09ce297c1638a7e89cf0c240668b9517560ee4271c4cd16022dba26ec58f0f960c240668b9317520ee426684e8892f125c36e8bcb06122a4a26bc79d0a3e22fa25eca5706122e1a24bca9506122f32249c6a90bee34f457e8df481f734c417a816902e203ea22dc3b7121a3242227ca1f18fe302c2278a9288af1db43718bd888a3278c0d78a5e889f06bc0a24449828a2d0c780896c886f012c0e643f3919e20d21f8c52d07c71b7420d43e1831246121efc207040237321e5c2a903b61a9a1d4c33f136635021d1c04307bd0e667d7856312ad0d862f884270bd10d6e34586d2869f0ce41b08450868f15744be434180961fdc06d433b852e38ba193c04f15350c6e2c78f2e863329e452d42fb8046007c3e640d18a8e034217cc6c116690bce2a58b44859b013c3ea41d9850226ea01bc03703b10b1e2fd883e857f1a046c38cc480a313e40288d52856b05846f442a59a1a3632151c4cd0cb90a1e2758dc907e109b640084bc84d7194c4d242578316152c1a286588473058c17a4227839e2aca0cec2a706720d7c5898de1033908860b882f4843b0d144b242098cce07c61478092839f10ec69341c5875a19f41f588c283871b4413641b798ae30fc1f58be8821f279c1f589de81f7150429c40e38d823b3206bc3a3033e20f2023c04704ad034e58a80878dc62c1a027c97109c60c6c02782a1229e0afc152404f8636021c1a4804e810f0a9406b808701c644f429240878d660a7c227831b010e1a9c0ed82cd01a6474a06bc0e3054a1acc06b831b227a071429240e381ae0c6c152844f0d6608c45548087021e152429186bf0be6147c33080e3018e0be410e826b0d8607bc0fa81e91fca474c02286cf2282125c2c4844101f60b941048e1d0ff6040c80d9025047240aa07dc0fb117e1da443740fb839e03ec5e38bc317820ebc15a40fb870a1b9466040d7864e021c152844f021e1acc31e831b1552148c35f85f30a3e07c41f1826b061e163406080c701ae323c45f40d781f60e1406b40fb8dca0f2a071c31b07c103663ed8d24810f021c1a4831b009f013c14f82bf23a5034e0f48842810f021c150833b0636124c027914f036e447c15181c3086e034c89082f31cee0a92043c31b0632036418d804f053e1acc043826b01c649948e940e389b21b441a380e3154d021e18d804f0d662aa406c86c3053e021c07d83410442070c7f2422181b21b0c18d804f0d660a7c04380fb06822aa48e983a90da2076c3ae85250b4a1a7c1f982d502c605c48e340fb809e1acc14f918d153a1b440db81c3108607a426e82fb23a205a46a140878636013c06c808701f60b1c02786b3089e474c1d486cf0da20d3c18740fb809e134c22480d30eae0d6a043c0d90d860c6c027829f0d660e9c2278aa9021e463454e80fb0da206b40db81c3010e088442185f303d2080426e82fb02d214e42aa8167044e0e6414388be844f0e1411343af8d4a1a8c63b4227980e089c4cd4399875e0e642d88807117e1d1c8fc916d0dc2261a1ccc98112ce25d44cb899b0d4a2102135c3a9009d036627180d8838b0a7c8c68a9d0d961b440db81c5038609aa06cc39901b20c6c02783e305f31acc554829f0e021d748a485a50d3e1b2c21b91d281b30c6c027913d07c6036418d804f05f20b1e16384378d660a7c21b42f98636013c22791d30d9e0be400e801f045a19a422e863085f30c6c02791d30da21b3c1f180d9053e113c35983a9061e0bcc05a852505f20fce0b28173238d0f8e18d804f07c30a7c54e82bf90861acc0f486a681b3) (q (ReplayFast.packedGroup 6 0xd6628f8be8866f0cdc1a3c04f14b90cde02882970a3233dc55f432b8c1e22aa187c0c902f643ca156c2ad066d0c362e884ab1aa9056e0af815b016e4692118c96102f6404c5de4139827208c217fceb31d6e14ac73042d585aa26ac63d42bb857610142098e7285f3066c02781cc85db06bc40d42e582e234ea158c5db07f902ae19582b0811702ac8d0808b046e119c8ee42dd885e47bc1f242d593560c32160cc050dba301a15dd03f081a39c215ac6c506ca01742208359038a15e206ac01b01a90a2e320912684db014c02c8eb0847312b425590ca844723d47c141e584e20792018c03104450886042879c843f172c42240858f3e02120f2c7af1b61076e33487fc810b0b7404241ab8042006c0e640fba0de12a483a409784e21092042c363010902567c68f8708063e22042c22506221acc1e58085128a08cc0f28df10cc206ac28f80df1afa014416981db01f637fc1108b4f012a24ac7c287fd1efe3df404b8f64812b147c1f88945062202520edc31103de0f82042c1e506c60212091c41b0a5a194c37740858622147c0d58d7d128a048c1ec808503b607d410f41db83b608e411086d1238d087e4a286150622147c06f8df1044a35f41b3805103d207bc894838b072e04341fe85810b12203c27489571aba427414581690a72087c491852d17ca15845f141e586c60792130c067086a3c220f2cd7d0622079410381f504720e2a0f2c2b5044a0c440d589450a4a35f42f98df10d66014416081db09ba079411086cf0da214dc17c84c904c20ff412982bb04da0ec46f789570b1e0b945fa8bfd17c22d0c4b6844718210b061128311035625142928d7d0be637c41b38051225207a40f782c1071619841308167099202141fe89c11aba0b543288957076209b216acdc5051509b612982bb057e1ffc3f6826d10e21b8c6d388db07a10ad64a285251be208943598311056a076c26e82f503ca1b3c8e284db101e098423042b5862214946be81ef07160b0413082b508c10b066f883111afa07bc1c58669072e08944a2912909ae18ca145d0a921260bfc82f421f9f0a3dfc7b28321043d0146027805084cb05a40b191e084c73064824904d0cee40a2107c6df134d06fe2ad8346831f18346be405180a214641454175837e098a039cbff07d6328a028c20f0a463414160820f00e60c041478051233e0d7c1a1838d0a3e35f46f885f30b0a18943308175031e0ebc36e82d5151d083e682820f00a20eaa107c073051e083c0e0917704c90b6610085c080e7341403982c180a20e1416040738516146416e8d0500a201cc167ca8f0dba2a42039c2cf05b20c040288d7d1be217cc8bc818f035624ac039418f980e31ec6608c5318561c7c65d4073875e1b746028c7918a2266465c818f185213346ad83eb00e61f5c07c87e30a050b6618081ab059e0a2c18080511be2089409182d918f6314c4cd8b79197632fc26688a71a490b661d786dd05ab31e46288cb916ee32f46ad84cd0b2a2292167c51f05150b065488309178d055e2a881568577198436f86dd180228fc656895511f231ca145c0511a0a094a113c653197d083e028825283f7400c24a41f38d6e1a9a0edc3c505e904f68ba813c833f0ee440c419d86023642081c17f0b0a1892028c497060206ac1808051092e040c14783e08207014424b851f0602013c1f880958a3e35f42f9851905ba37c40278103033a02540cf88350ed2073e0e78a5e833f02540cf81db03e611245fa8769190907ce36e844f0b1e0aec4a98b810f1a2d020edc1af106a1da422881cf8dba29720cfc19f13c6289471c8a06833f1b7448c89e10f1a288a091c6b3079635f46f881cf07c1040e112851f009e037c3598519079635f42f982dd1be2169c04a83e103f608b40e783d90206021400081db033e3dec1de812283b706bc11e8123077a3e020e7c5490c7a13dc175419f8ee220340cf86830d0a45ea0cfc2bb08ee2cdc5a68b53168e0c6c5a8412394d21b745354103820611dc2c78a1f0dba2882081c9f30dba27d204ac52f116a06bc3b8880d012a0aec2c78c570dba316204acb3916b22d6c5aa831b16b9014618084970356125c0288095020637c402782dd1afa38142f983f117a2334409184eb0fba1c7415f86811b1a1b7c5084175851e25140f8864522a61e2c0bf412382ea0ee42c8858f1811025624b809500a21b041808df105ba35f419285f3024618fc0bf87ad137206b40cf8cd108ae35ca091c5f3009e048c0cfc04f17a20334668412397a2334422b84eb0fba1c746c68d87141e1b8c50f4095892e089404a810386c6251204ac301092e0254081836309b21ae40cf8d7d1be2048c16480ed2139040e04a84970602040c1b181299afa048c094417f86862a7a0bacbd119a20ee416782bb08a206bc5c541299afa37c41c58387128a13dc0f782a91bfd040e24b8d7d1be2014404a83010206154c312812906c6048a094cd3f0a2d048e1cb80ed03de0bd2081c49706c6125c16e8df10cd2376c1fc8095060203b40b382d5155d0256028849705ba1492028c49706c60c0424b81ab03b6067416e804f0b4e0984028854309a6073c145822680a3125c16e830103b609842608df10cc214540ce86b30796251411981ab1afa17cc1b3804f05a615c40bf838b070e02140f781fb040e1b446ff8ccf169e) (ReplayFast.packedGroup 6 0x17bc6f3871120f21dcc13a828880233cd40088e8b08de00d404f8005203e004c01686d70e0e1be46bf40119e6a004400f8041007e413c7be807920ee16a4237803500761d2c3d58ddf002e0f1a01dc005203e1c342ba81310075022e0b18fc280f311bc01a809f087a081c83485ef0e1a1c4c90487ab0df22ccc83c8de720de12741e0810b0972138427d85730a490046033843d000a407c83b80670022004c79a81f9209e11bc03c87ab1bbe0e441e2407988de027c3e98679097501d63938106802f005c06681b2802341dc0278f35000a407c834820d002200ee0b09004802319ec237809f000a407c00884bb0027127c0b39074802311bc01a809f0fa61f443d5870b0aea01e40958131046e08ec7be906701be0be427085a7078d00160028e8b00223f0c0788f7d03a2005401f8aad20de41b403390730722100c24e843d009e02a483b8075200a02cc01d8f35025e11bc1e885750026130c04585770e26133c83486f90bf900ee0088fc301e23df40028e8b007e00548368aad20e6074483783910806013c0548075200a02cc0358067087a127402a80190116036c01d87b2811700447e180f11efa0014745803f002a41b4556907303a241bc1c884030152019c21e9077093a07e48278ddf0f561f4c2bd84b8803341dc2338083046e00ec0fc8cd90032413c83383bd077e064c0d8403ba0ee41a4106867b0116094477c401983f233648279067007616a40c9801881b701ac83b9069041a19ec04584bb04de1f4483391c9033609443f3822c80eb02dc06d80e10256050c2708f35002711bc3c4401182d20014745801302e2004400d8067085241bc02c843920e61274054843d20ee10040118021002a41b48028f7d016204b483a857707a23cd403a806b069a374c3e2906920ce092c8fa811f0459004600a906d200a3df4058812d00d605dc0b890750022100421c843d085241cc83b906f01f602a42bb805907a23cd401e80e301de05bc26e906b1ba61f14834906703f247d466c904f097e04742a885a90b160b52071c401025a13ec08587b524121b543e981d5030500460b890751efa00548368039200a04b40bb8cd30e6a019c027904f1e6a055400f809b06b241c40089077040e41a43d1807582de41aa008d04f02e241b42d4807501de158c26e906f00161014008896680eb00e427d850d20de03ec1c884051016248c3cc4015886a10cc0218ef703f2232a009c0b5000a3a2c01f804f234a1484033400582ee016c07e86191efa02d41d79075002a0014286883902d207cc80287eb1ab20ff48369071084614ac0d09072800b005402d8177075e41d407e8f7d0c3202d4050906f00ea4014002801309c213d46f4906d1a5a00bc1c8804f01b610ec0228f35025e0d643c4907108ce1172009c04f01bd0016027816f025602d40508347000a03bc35982f6800b016c696906d20d6401407d906f016a014c6cb84fb0a0e143c0688f35008a004c0718ce5000901d602d817702d2186200ac05b02ee0ebc83a80fd1efa186405a80a10d3a1a4434d80151e6a00ac0d382d305e20a9c154829f20d60d1c83681ff045e41bc07d807502d2401203ac02b20ea0284097835920e20424835802b20ea014c076807520ce09e408a407580d208b4007823720f201d4140921e845f02d46cb850d02d24014097835920e20e946ac8563065a0d84827800f1cfe419a0ffc0b5068e41b4015805b080234b4286856307ee05a4838843b200a04ac1ac41a7802a3cd402d8177075e03f47be8619016a02840b78169233a20e480284fb20de03ec09780ed1a5a013427a804f01c103b6802906b20ea0344836804d09ea038416182a11c76413c1c7839f1cfe0fb483890670f6214ac5bd87c10c2a114a068c39107da1ee43838ad6804f1a6c34884f50935005634d869100b605dc1d780fd1efa186405a80a100a6365c022816f02d24014068919d1072005428a8f2c802b03ec83784fb00d641ac022812b0026069c013838f002a0fb4904920d04e641a466d824b05220c9411740158802115469684890989004e837806b20ce09e43e28b4b1472005400992090ec214c41f6823708aa36b469640d182d24014035816f20d6011483a80b505a60a9c154829f055603b406d80e1071e04ac06884f507c2419c13c8321022a2d7c2959071074a41bc07d8d2d0df50456190806b03fe0c84035811506ba1ccc1b743e1845a092c128820a87a311bc37e8574878b10a483743af82e218621d5c60d0f7507c66f889450cc207c21cbc6c524a504f60648d0b02f604f21c5c895020211da1b1c4790982147c1ec435fa1be1edc7ed40778056026403b4359872611b403bc65f08e201da062c6990d3603121a3c4f520fd02e61a3835901723fca1acc40508123f9a1a3cfed1fd6103c7f14311803a473a0c4c5270ae104a61b18129009e1b04042412983120c440944337a0c242ac11f8f4c866720ac17c430386060bf402883050c350c0e1818009039d0c0e17e804f06060144372830515690c0e3728a4285fb0d1c609830305fa2c92181c051060a2b4217ec3331682147c5f4835f0a322afc60982fd15a208944f442fd819a0a540748d670e4e1e140828d01060605dc1a682fd17250cce609829706660cdc28c8ad1157e0c141aa8d010f0a359c1ac435f98260c744ea4337866e))))) (q (q (q (ReplayFast.packedGroup 6 0x462045c04d060a009c0278bd0809b009c01cc03900a2198a01ec04f147500e602886df0dc62c8a013c519007a00e402883010a46147c690800901be009c0268937128624ec49c891d07d603341fe8f9f0bf2251a026c02700a2013457b80798dba2be2026c05106023484013804d16361b7458e404d80a20c04291803d1a42002401c851f01be009c18180410d7e1a8434783eb07fa3e7c2fc8aed1646133457f87d70fc21f8c39f8d851aae140c2aa8b0301f2150489d40418196032451640278a460c0c182803d0a4600240138a7f0dba29f2013c51f007a148c0048305116a03a418280390602147c01e85230012037c690805100820fac377892d152a14042b08a830a82009c7b18409080a10347b08f5d06ea38aa020c4cd01d200e4180851f007a348429180090d7e1a8418280df0d1a1a3c02885030fca1e3c3ec8d251ffa24c44928549009a0ff401380411ebe160407f8fb0809b3ff44928929050e461c43983b11b7e24aa020c5490a720d3c084922d123d00f601c83010a46147c35f86af0d1e1a840278051008200f45958ab4807b01440268309123a28dc5168a2f07d6032c69287d70fc21f8c39f9137026e155412a803c809b01445148abb157224d45648ac31ab613341f587d70fc21f8c39f913709fe140c2aa8abd01f2150429c81090b59010618283071242290c5228a47149e133469280e907d620c201eca2f147a1584518403980820c0435f86af0a4600e41a5829100a20c0401e8067003a0784465403980a2152c18080410a4600e42c486bf06b61abc1028dbb02be2ab47db40418602091c0c583450a963c6c0b78ef302e605ac41391cd04ae2ab424582dd0da500f60288301033100ee39a815a80730c0435f868b0a46014401c803b05d20d9201dc3010d7e1a441d4403986021afc3488f3b0072058c172403986021464291851f0d7e1abc1fe8039030e0c0412380511a7635bc2638555018e0eb446183710cfa13346c28db3061500e6291923d00a2148c39a909b00760d942af83010a461cd484d851900a2468c35f851f0d5e0ff42a5868d007a1b3c1a485bb093200e40288b2b097a19f45048b8f0c863f7201cc0510172072407a88c3136a17dc01c403d8602148c39a909b0a3201448d186bf0a3e1abc1fe868d0ebe059c66985bf060602e40e483ad06e603d4778403b8e6a152c19f875f02c2057201ccfa31f3e100c2af8f9c805f2a6c36f8a8a804b009400f81cc805b3134627402782d205c484a85388033107c4fe40158a4e1192008c23f04ea19c44ff400f896212d417e400580223cd400a8e8b001e41cc002901f02ce058c83a8fc300321004211842d20de03ec83684fd01a10066002901f001e02348394017885a132200ac00f20e6001480f843901190046002901f002a051c7be8011002d00560088e8b00a6003c839885f20da001480f8d9702c2059c0b28163200a41d48358fc300d603cc7be85870c3a41a4233847d014609cc8388393094a33cc32f4011801e46d4839400f8032003c00885230e690046008906f000a407c0b18fc302ce41d427e8015001e12bc6cb8e8b08aa03cc7be861d03ba25ec06f851d0a262afa00cc015002241bc02c800f000a407c0c6816102ce05941b3900520ea41ac03580192436208c11b8ff720d10066008906f000a407c00a81631f86059c83a84fd02c24014035816520d6063424e8059001e12bc6cb8e8b08aa02940798f7d0c3a0e0c2339069118209cc83c920d0cd248240484015801e001480f81471efa005400bc0171d150056008906f00b2003c002901f028e3df40208fc3002a41b41c8803d0282401403587350802127421e80b1003200e483b814d029e04ac659816520ea41ac27e810b0f621ed48e486930c72177c5b48113102e377c1e18593053a1fe4294819705c219aa009c43d0e690046007801108521cd2008c00f095e001480f8d971d1600440098f7d0c3a0774322802d004e158c2419016805b003c002901f00263df40ee82371d160044836802f014a014c0b3842720ea41dc24f816102ca4014835806b005a41a4139876a805b092c13c828c804f077402281470c3a221c10c84f30f16496c40840139d16001400b901e8023003c002901f1b2e00b41ce814703ba107443084f5004e09fc28280df0bae0cf2007c005203e365c008906d00823f0c0b280db1d1603cc7be804d09ea003c1ce841d10c209fc8a883f90a0a165c2ea8d03068d003e008906d0082036c7458fc301e63df427a8005203e058480280b302ca41ac0b3907500263cd404f8069095e41bc22a84fd011641c41cf800f086209fc1ed8abf0b6633846718615015a419c316907919ba0a0436d8c0d0dda2ff45f585cf0b9a0b6c2948d14801f3cd4002901f02c240140b3907520de036c257845500823f0c27e808b20e200448368e8b01e63df427a804d01660594835803b0026015404f806920ee01e4007812b030a1f14148890120cd003e835900501be0374380875d1bf202ec005800f0c2a02b483340db8022157c836408b88d61d4203cd07913ba19bc0ec4041800a058c80f403f816a0d1a01dc01120da157c008906d0426082c2dc8e8b009e001480f81e30e2e00b67be801781e6022a008cf35013e11bc008840108061044207906f1d1641dc1008067040e413c00f9069047e) (ReplayFast.packedGroup 6 0x1bc03487f10fe61fd43c387230e7e1d4c08e86071be223f406e80e301a61454429889b117222bc46284b108e9038e03784d10aae038c8c78889044a226206ec06f0a42146c44d88d3044a038c44540d391a622740f5885481230224035806f00da22a446689cb0fe60ec43978091019621240698879064a20d44598885110218844ec88fc81a701bc03588cd076a383c43b88810a36063c43e80e310e9028e034887f0072028c46f85150a36235445d8089019a036c44f8225111e034c09e88c91a9a215a069c06f00d2034a06dc3350c0d028e01c887f00d601b405188d50a4222ec06d889f0c0e06943c887930f2a06b43bd87230e5e1cf4450811d018e215c1a280dd23d6285c47688b311d503762a7806f00d22324258847301120ec489a869509f1036e43f8039014623543628225111e1e9c42b80892269028e6ad8d630fc2227c3a782251eaa223a043c07911d2028c47084d100d601bc027853317a21fd43a98607010e0b5a051c4cb0a2a028c5e8408791ee0894027889117a2021c4708515014700b4048c0cd1395021e035891080f301e4027822500d601a401c8087011234fc10e85450122028c28d80db02f6032c09a87390ef61ca48ca84e50d0e0ae443b83b510f1036e03780691092213c42880cd01a712c41da84eb1fe211ca051c0a310ba212442a83d71095028e035806902f6032c09a87390e522bfc43e813d11190246035806917a222444108858810f01e40278339010e0244016408780f2013c1128339010e024604491de810f01a443d888b011204f410e885280f3013c12e82fb04ba01e4044821d17a201ac03486070f2a1cf44ac86dd10b901e603c808717a223dc01688911466181c28a83550f2223843c080391a0101e612e80790122380c028806b00de01b430381a50f221e4c0d6877b0e461cbc4508933018e028c50588b311a2237450b88fa81471b0c46c851501090246037806d17a223dc479860719e2282a03cc6b300a201ac036808717a200b40d2854300f2189443640878dc6097203cc1af065623c201cc08b00720c145e88519060e184c3078303010e01e45298a4d148e147c1638a4480f3024401c83050116183c1678039060a2f44051804d0672147c04386ab0116184c18185190b1e01e45208a7314fa0a6c6b54079810e163c0458039060a184c5e8851901460c9428f83030be601e416386dd14e901e65368079124d028e01c830517a2147c04580870c260c0c30785f30a32028c5478a7b14de1c7c53240a380720c145e8851f010e022c30983030a32163c05180d314da298c080897681a70b1c0968a60814729cc53e80db14d1024601c830517a2147c04580870c260c0c30785f30a3220d41678091064e29cc2498a7c81231b7453f84e714e9021e0458039060a182c0e68a92809b15241754039809a182c01c805116361c6c01c8301043e0c240518087009a17cc02885190a3e0244307860b15ea2c6c5888dfb028a2c640d78103137d028e02680510c162b0a048c60b15d1021e0268613060501e61dc8819232900e602686130072021c181851f0a320134028860f00f21ab458a4079809a17cc028858f00f22bdc576819f1a4901e6028807900a20b1c19140878122028c0288087115e06ca043c04d0c260c0c3078051010e1454069830300a206ec0978b0f15b22bcc1db80dc825f014418181bb025e1b7456f412f80a204bc03c41bb961a2bdc0978adc810f01342f98051010e2c3458a8aed15ba163c1c5408780a2021c2c786dd009a17cc0288b0f15de0e2c56f40a38122087c184804d00a21464309860f0606028c49a8ac715822aec08d8ab7025b0edc6488f4f0259028e02686130606183c28c809100a2147c0518941128e252449d81bb1271028e1808a488123087c01c804d00a2183c0488b17009a184c18180a30a32014428f81d515f1028e0288b228123013430983030c1e146418480510122163c36e833b15ee147c57680cd0772028a048c04d00a20c045608941068a38240c582470a96024410382dd04430acc53841b38366252210fc04d00a2087c6f88a370442184c515422180a201345e8860f0a3200f451a851f145e0b1c516421f80a228a4372803c833b06745e842198abe0daa109c0c917a1081691e84f883ff1b3427c41f38cc20e820ebc18503ad0436086816519dd066e27d897f0aba066a0f8c7a721a600b20f1c2a509bd077602b91be8083010449c80cd1239076624384c083ab0b1c57741d18c1e31b20e6c6dd1529072636e8c7e83770ee406e41b38dbe24fa0d8cc7b16c20d445d341a7a47a0f5403341a1809e02120cec8a105ad066e2ab8990832f0b444eb8908823f06746d241018202047a0c9c8db1955053e02785150441030e0619152829b152c6bd4143852a1b62076c2bb01d904c6361839681871b040f840ab818602aa097c5f708b504b62fc8d1a823f17ec20c411d81923c8a08cc2930451045636e82fc82171ac443140ff837603cc7d184111f3903ee35e8f8c81f303e44b4899681f317dc2fc899881eb1d9c49040eda08e410c2038e7a81c73c9482a40dd8bf6192206dc873158a3242068c0d1094a12b488240d1a206129c88440b995fe35e41da8abe816300047c88dd51f16087c7c440ad93e2195c4f740a593ba337a051c6a5099a310a048d19d212a)) (q (ReplayFast.packedGroup 6 0x10aa082c31d1e35040e78b91a481ff17642f0869e81f3430485e852b2011039e0d782bc81c7398c2958ec681bb03e403840db8d9a070a06cc9811276050c48740d397521b745d540b98a8a014a035ce9f0599014e57380e3147e014c05c83450a3e00242a5818b00760c74704824702e6066c159806b1e4e0d6c03081ef1155033e1a281570d160caa05cc0b90a461b7c48140c18bf201c204ad0cf174a0fea042c4b300e1017e1dc807080a7014c03885230181014e060851900a6017c28f808502f225cc06990d3127a3414378898f13160b1c4c6408581821464029805f0a3e034c0278039010a22fc86980a3157a20344218d050de217cc5da80b9175e0c6c5d8405f810a03645d1405381a6030428f80cf009e037c28c8039010a025435e8053186e028c3938105020e039402d831515e20a546c583b108263ddc0ef80fe80a7021402780390182146428f80df01a6033c04a857301ba014c02f831501b61c9c3f2810501d2039c55e8ae3127a358c6ad8cf70cfe13343eb87e10d0a0a6439f8137022e1cc439b81030e0a0f9c1d9839b226e129409340dd810a013c01c80c10a32147c06f80d3019e025435e81070e4e210c06dc0cf009e00e43bc8d090fb2356c571409588023db40ef80db1c6a157c0338dcf0129036e200805b19ae4ae46d540d3809e021445640c181b60216060822500a2034c0428d05227a01c406e8b6b131e311c60a8c92810b030429080710a2a034c0428d7d0be6089418980510de234142b881c7033a04f40bb419d8172013c06480e318c206746458c890efa1cb418d41c78ae201441ab81779bb2053a069c04f17a2021602780b9055e0304028851f009e037c28c8313019e346404240cf819203344b940c1809e037454280dd0182146463480cf01ba434c58140cf81ba030428f8c468183033c038804f0182145435880e317a2262457d802d052a00e46e183b902ed030606980c1017105de1958c8881a731843718c6881831b7c0278bd113122bec14a80391a1603a43bb85ff0f0605dc0608d0105ae0d3419c9182819f1484291851b038e033c05c80d30391071e02781c683931b7c63040d38dbe034a0e3c52317a106fe01680cd17a1030e06186570c9633020ddccb703ee32e208ac26b1345030e1138cbc80e3013c03840c18d4a0d543f74071822a073c061860900e203041818df10a3e146455f8b9517d62b4c0668f55052a03a444987771b4602e43c1896d152e19f468040c181823032061c0c10de23032060c2fd0bce03046828519157e147c02782fd0dba0722060c04f018206ec18e8071018605fc17e85850bcd06ee16082fd06061b742f38a5f08a2147c3d280cd17d501c608a81bb00e22e520ddc1bb05fa06fc31f8b8c8377002417e874905fa37c40e381bb05fa186c0e682c105fa0c0c14a86d90f7907360dd830305fa0c746f881bf0c760cac56786b10cc237cc0e641bf83760bf46f88615037e17cc18e8df30606198445586b10caa073655f86cf0dea2f9a0e4cbeb192e19520dfc2fd0dba0c0c30a81bb001206fc1608a5f15a6164414a8c3913c619145f086e31806146428f8abf10522faa0dfc31d1be20c0c30781f283771b1c17e8009022a1b8c6018519010906ce27e8100834b19042f54089988a02246a48f3c833f18ec16c882a833705ac8e6418f8dbe26820a2c3471ff504f60cd897f037e261a09dc6a9054502f60b780bc826b0724640406980d20772098c069061900de0348036825f01a4222412d80d21bca094c0690eb5040e034864e820301a437640e38dbe02e206ec6dd0171036e05c86df06ed03660bc897c81a7434c57d40cf95c625cc0f88c368173013c54380cf160a02e45fe851b0a42435463540cf809e2a1c05c8bfd00a22f4c5db82250a42146c5b68c491ac631aa05cc04f00722a1c20080b918d6033c62484cd019a31c45db8df10a4a326c65080d30ef2359c450829516da089458240d38d520fac3f2880d0a061fa40748c9f02522c12067c51f0bc502e628a80b9192a013c5438c4918e20ee45db8d791be21f746508ceb193502e6358832b0a32382a051c0cd14950246283909481133114381823d20ad021e23c83da80f30ccc8b3406f82fe05948cf406d809e00e2034c06d00d2219c482406d8dc201a4458806910cd01ae69d852323e501a603c85230a3e002403483450316152c01d80a300de01b45fc80d3084204c4225406980f2148c0048091110602e4043852300121464034834301b6022406c406980d601a442380cf10d102e6121824c811302242ac806b00d203344e580b910ae1f8439f895881b7152450040d980d601a442888c7019f03644ac409180f2147c291800900d601a443d88530072033a043c5230012147c0358069010e21ec01c809110a6033e06480db11360894410888a8123148c004851f046e0372043c5230012220c28c85230012021c11b851f00d201b401c80cd01b6091404887e10e9e3d5406780dd868a062c2a5803b0147028c069c08917e1033e42682251095024606689cb0a46146405c8aff0121028e03691af0841024646f88e310aa231c320821c810f021c39c877b0e52024406784e50d0e00e415c40919a4a21f2043c06b00d2032c09d4079810e01e402780a30122380c044806f00d6034c88d89cd11ce145446e40d380d6) (q (ReplayFast.packedGroup 6 0x38c27c869909aa13240338317003a37b41648669045a11a40808089015a27d2071c521247a012a055c0330096081c35e8a768097148428f84c90066182c35e8521034500ce00b8521001235f418e8df111561a3c346806f0066012c2888cef0b7613e41a083110379012e01988ab0d1e0c746f88d7d002e1484004851f0a2a012c03391a303f248f41ea81ff028613040c48039031609bc5e880c901ba45f486e8577206d012e019831d01c605bc6b780e306f222ac3488d7d00de1a2c18e8df1002e1484004851f08760c4427982110da60d0402581b900f2207c31d80b722aa07240e381eb02e602aa071c03300de22ac346868f1be20c746be80170a4200241c382ef0d9e13e42dd831106820842019c06f11561a34348868f063a37c400b85210012147c28a83fd01c60e041bf816109920cc40ce86690a2a059c0b0813709920ff4033923d03da00cc00e801f09f208b46f686cd0c6600e408080a504d6098c0fe819281c722ac3478df1063a35f42908199021a0812037c31d00dd005e18e8016815702ac0da80e303b208741468e6483b343dc295901081c708bc11380e2836b06d411782271d9506d676f821d21f502ae133859f04760a6200bc0170a9e02ac35f868f09f2148491e80f31a42068e004851507fa067601c82aa815714840558735040e48f40ce4101a18a436c12290ce81f30a7407c40ab8a2a147c29080170d7a182c05584c907fa0aaa079c51f0a42132200bc54f068a148400480170da603cc35e8ef5007210ba079c54f068a005c1ad88aa802f0c7428a80170a42147c69089fd1dea0764055826101af012475840ab8a42002401c404984c2433411790c8802f14541a286bd0d8e153c27a81a10dea148477a851f03b216d430580190d7613b40048039002e35bc0ee836b009208a47108e351d62027c24e810101e601ac0da8625233e02ac06b4101815e002401c86bb0d7a06b40d1837f03de2a34002803704fa0b7c12581008347068c706422989ea13b40278039085e44d42a785210a2a05748f281d90091005e2908515009e00e472680171fa208fc11d821d1fa63f547ec860b1075005e02780391c9a14840ee8fd9002e08bc7ea41dd89ea148428a804f0072182c00c81dd03b20daa051c04f031a08c406f8f6c80eb0334051807482ff08a40bf429d85fe08fc15242938dba28520e4c5210981071e0e4819b038d014e05c8052838f0a4c14e407183ee0304038413f868a071a09ec4ef027e09ac09e40f39d063f040798f7883bb08f41e68f88809312342408049028207741ee8189073a0aa2157c26b01f208ec17f42ab8542073a154c26b05fe08f4152d0cb201614ac86342a3826a158478c426184c208a41218eb484c3098475c42a185423abc11e90ba8543091411d8eb0853f025c7c3429d88be077214dd0b1047e42ca14cd015222614ac88641ff83fe170a149c0b708be1d62146cedb0a563b7a0d1c1a30415073e85f8eb5047e4322073c0cd01cd071e0e686d280a7071c0e78052850f18442de426b84d6434208ac115133909e668c81a0848f3aec110d0c5047e433a082c6691f25016602780390a32148c28f8df1063a013c13c80590656183c346818b01be2ecc06780b70209062e1438f9080b3148c28f831d009e01642a5818b068a00ec7048247085e0882144c23f02ff40c407b8fd2812f38d411f8f8880b31464291851f1be20c74027827906ce037c1438f9105123e1c14080fb0afe16241fe8f8f02fe3e242548059047e38d490d8207040207d40008f831ef2025c0024281848a0a02144c51f009e037c18e82791be2148c28c82871f2227f47c4828d01f608f4144428d8a46147c06a831d04f2013c06f8d190a3216241ba81a102890a1e1438f8713fa3e2411482899dea38d2143c21f05030ff47c4427f809e0fc213cc51f009e0fc4063854b03160d140ac816b063a091a133cee504ce39a2137cfd501e240ca135d0d70a564032131ca93195a267c1878b7c832f06340cb86b504c633a448c413d839204f2134c6e101a5005e28f801681cf039c68682ec84c308f486c425d8802180212bc40107dd095620083ec84a310043014071882e01c2126c3e900e1092e1f38070848b100c0384243881201c211fc40700e108f6205807084771044038422f882a01c2114c40d00e1089e2078070843f1014038421d882601c2104c3bb00e107f625b807083ef0fac03841f38bf601c20f5c52708c5014e29c805283bf14ec02941dd8a7a014a0ebc53f00a5075622c8052839f15bc02941cd8a8e014a0e4c54300a5071e26c805283671b0c02941a7895206ca043c39f010d00ce29081a6802300cc0084105820a095a0cfc599033d070e1cc8070838310f413041bb8d7a40c2076c0ed00e106760b681d68243048402940c3818606ea0cdc4d300a505de36282a70d3d055e3728c7880bb017478e41439566014a09ec53700a504de6f48052824f013c5484117938e264a068c3b500e101f631b84a301a1017602e8345051e373408b807d22c5045e1a2828f0d8208241c4407d8d861b041be8f1080bb0d1402e81f903fa29da02ec05d051e0d14584405d8d861b041a281c1022e01748af828f00fa01c409391ad0902110a093c28f068a470a03ec6c30d82118436486c10d8a148403e826917760b14740411786f6) (ReplayFast.packedGroup 6 0x634095807d000a07d40f381ed21b241748538d5d042e004413981110e12436c84881290cd2179489f900080fb013c01c81631faa059485a82df04fa058480680b302ce435c2af90bf00fa41740fc8cd31aba10a40d390c880fb0b7c09781d3071e0e443aa90c90bbe10a41fb84fb01d501d602d804f01fa3c147c6803f016a467441c851b039d01ce07685f30d7a06ec4a8823f205d01ae004879c80b300243e54057801209a2023c17901923db42c4866907fa3e34111820700dd00ce60f8cf8805b002420d80a2802b22fc004c31d0156015c06680330c260054027800901be00e47c8802d1be219b4082402d8066042c0238059002a02ac004806b005a30fc57687a712f101ae0238059042a01ac01980090156042c02c81f10e5501ae00a804f006600e405580cd0216011c4a38cff130900ce02c8015006601ac02c8009089a183c129800900b233440278009002a0164019841b089a17cc055805f09d61f7438e86811b1a002402780150066106c27587e10e9e01cc39f80ab008e00e408e8d0b0406362c08489c31562046458f40738066016402380150156013c01c811680671b7402b8059001211343078015009e14b4039803304a501ce02c8df10dc632ba02bc00900b23342023d13d044a01f40288009002a013c06f80a91f1a02b40fe80470dbe2e12023c04f002a089400480df227a01f402880a91f1a02b40fe80590a4a13ec3cf80471a3235f42f980ab11421dfc37f874700ea01cc7c384eb1b520f6402b89fb01722802039c23b00e501d60fe80ab00123144101817b047601d2056c051002a00243cf913d044a0164055802d22fa0b5c101805f04a502a6004801504fd006600c883b1f0e08ec7c6407d80b21322030c0f903bd01766cd87fb022a174461e899e80af0c3c05540478156013c0048953133225e44c282970216017c7b5403380be2baa00bc6a30d4a04d200ac185068a0e341478017002a0d141c680090066477491e875f040e113201ec3f9055500ee54086be806700cc00b801500b213046f88345070e013c004844d0c1e0f6401d80e1016e34d40e68039055605cc56d82ae8067005c00a8059098237c41a28387071a04ac027800906ce007c22685f30c1e07bc1ec816f0072047c01982ab02e6001411d88a315b60b9c02b8e6d1d763acc0c180a90e8100ee260804f0012149401c8d6f0a1a0aaa00bc015068a0e34694805d0c2644f400b91dd008e08ac0414017809e00e401d815500ba00541a28d35039a34dc37a838d002e44f4694803d03c2001408585230c260624431868d009e018403e82a3015a08440e584370b9616ec20e8d60815b12bc21981f91e62381c82d8fc108de2e6a03ec2e703f2417a030c1890cd2018405282a305ce10e486b40618852108c6af4017a27a0d14694803b02aa00f40f080050216148c309805d002a34d40e681890dea06b410884290872005c86b90c921b2172c1514017800a062433480a5026a0a8c1af90dd0cde005a02ec345153d00ee1a2816b070d00561a2838702d6002402783450aa200541c3805d064a148c09c83ab1a52042c8e681590f8e2e9401e80bb0356184c89e81e1042205cc3338429087202b4005807d00da001405282a3206a424c0ca80a904d500561928551068a0e341c3804f0012016401d844d03de03040d9816b00c205645d280148183033c6f8800900b214943588345070e05ac1928551068a013c00481591e2e1f1a056c551036604fc24281de8157013c02c8bd080e705ec083406f9c6a08f47c4404ba0ba1ea4853403d809e002460d403390d63c1435e8ee101ee3fca017c09900c5005e2e48bad24020942004c31d00de03cc004400f84c227f406b4009802e1484004802f001e00cc05689af01922462019c0170a42002428f85151386281450989af0f4e2462007c02f0a2a14840198df113fa005c004851f007a012c30783d3001e00e4864855f04c1012e01984f5002e1484004851f0a2a00e40258a0d135a26f448a87a71405012e0f9829303fa436407d821902c605c48d1886b01fa380201ec02f002e02b401e80c90dba246a017c0330762005c29080090a3e00bc02882251afa1e7c2f980ad00e6012c05540ad80a2145401984f504f102ae4cc892f056e254a039c79f1afa145429080331be227f427a83b1002e002428f8073015607f48be40ab80a214546eb81a0807b1484004851f17a100be6f8803309ea005c29080090a3e145401c803d0c1e062c0178bd1019245f40fe90d90182063a017c02f019201ae107917c807b148400480390a2a00cc6f889fd0762005c28f80ab0be601ac05680d9125e00f45498a7d02f607dc074903102c63f4a06cc0d9162a26643d38c7881b3078c6d480c9128d02b65e88b0d03c6329a035c0ab0d76148400480390a2a00cc6f889fd09e213d427683b1002e147c039917d03fa375c864806b20ba245c0fb80d9124d01ce2f9803917a203247c68f891b5207f403981d08157148400480391be200cc27a83b1002e147c28a818b0156084c06e917d03fa4362055c039009603744cc894703c624ba025c0c9005d00ce01986bd0096081c08680ab03360702007c0ad001e021450940ad936e26a44f589e70f4e242a055c0330d7a02ac28f85210096002428a833906861b3c103810d0c160ff410087350072)))) (q (q (ReplayFast.packedGroup 6 0x8043098d472345003e0388f4f16dd00360278515007200b2004c06b0c3e01b428c852307fa147c027800f001a14b400485190a4600747e990b302ca03c4818401d8dde07dc02b400d809e147c00780df0a32148c0c583fd1f12003439a8201040e07d40008f791f06001404e8669032204c47c9400d809e147c00780df00123e140b28d6e8013013c28f800f01be1464291800900da062c7ac800d1c6a0064027851f001e002406f852300da14640c58f59001a01bc00185891add003639a80010402081c0fa8f791f06003400240098a5a01041a9800901960052007c51f0a46187c00f800f0c1e480c0f0804f0a46003c307801d0a32187c00f80b90a3e480c1ec8f1d2082009e047820a801f007400f8027001e16242bf85230a32187c4fe851f009e35bc0a281cb010e02dc090817f05fd007e30f85190a46007405c854b0a3e013c0c38037003e009c35f868d005e00ec6b78c1b086e084201dcdbf0b7e16ec5df86cf210d00be0a68bf9005e047a01bc52310760fd469d401f8c3e00740c3860f003e15fc28c85230a3e01b408f82e705123ac472684fd006e017c62086dd036d00de0ab8074805f147c291866100221f2200fc523009e067200ec04f0072148c28c861f07fa1cd42a5851f009e007c017801d067e056c2c4800302ca0392017c5231de9007e2918ef50a46146430f83fd0e6a152c095851f009e007419f815b0b121604669923d0006007c12282271e8a432c866809f0aea127c0fa870900d2001200fc05b0a32148c7e88f8720b6034c0748243026a430c12681f5006e001200ec5230a3e146402a801d03f2081c0338d21003e0fec01d802f0006039406080a3217500be29180671f9248f42a58589005e023a00ec0550a461cd402d854b0a3e146402780e30afe1624556815b00ce334c1a5801d003e0fdc0be80b501520224119819f014603a62918fd1218213f406940e38a4648f400180550a461cd42a5851901c60b8c015849100ce334c1758563003a08cc04480a901cb42c412290b281c7148c66985230e6a019c00e801b003e038c0ba8bf90469038e00180550a461cd428f804f01c642c47a08f8520b211bc4d480cd13c9038e2918735015208b404440e185363ab206ece4d1d6e3aa4758836d09fa01d2007c5190a463484007407b81ba194c32686e500f503766188c350cae30b206cd0cf002242ea06bc51b0a2a03541cf91610746082a021c043002607ea069d0bb1dea3ac204ccd13013101f6372807c815b286478e8c288147028c02f80ac819f017c068806280931b740244009801203d2064c009059503160048196818300240e240bb801206c205cc009056902d600483ac816700241c240af8012252a056c009136902ae00488c28153002435a40a380120dc2050c00913b50266004886e811f0024148407d8012256a03dc009179101d600480d280c700245cc405580120d92025c00914a901260048ac6807f0024564403d80122f1a01ac009179900be1a58f1d02be1b4c03d8b3080571b3c70840118186017c13b4007868e00d438b4003809e00e46eb80111d6a000c015836b005e001c2b181cf068e1c5c02480358d7616cc6814007809e00e40039033005600441b5814b006a16040b0826b03bd00d6004802f009e00e40039033000600ac008836b0a4a06340b3813c805f146428a8003089a013c01c800720660044015836b0a3214540258149174a000c0a58dd70da600bc30285b5007900be28a804f00720044015836b174a000c38b8ccb055500ae0278039006a001e001804f0072004475a80fd1e0a3e3401f82ab02e214342b1816904d604dc5d283f68007013c008851b0c26000c003816306d614845d28d2107fd001e027803900223ad4819913d00e9000e02780392192184c86c80030b8e2cb486d40038a46004430985210096013c01c90c9087e436475a802b0b4e0f3c12e88130e2a46f4383800304ae001c01780631e920284673903307920a1c0b1861d02820312001c04f0072184c86c852300221484025802b0b4e097438a8707102a472421f83cf0256432428d8eb5011e12a4251806321ae434400181890a6a044c806404b8012013c01c80111d6a063406f903301fa3e32015c0110c2610fc02780391d6a00ac7ea803f1f1a03f401ac163206500ae09580110c26148402780391d6a039407b836b2066051c5d28f071e92119c04c802b105e00ba008c0090022148c3ce4011809e00e4008803504de48f47c64035809e00e4008903300523e3401a85150d62146428d81bf0e6a05ec0c08f490d7e07d410082070096001201ac009009e00e40148f8d002240cc01a80550a4606fc0c088bf019a1cea02ac035009e00e40148f8d02d2004439a815507e100d602780391bae147c290814f234500a605a91a50a4248f2008c01102c6059417a81f510850046027803900221464291816319a648f439a80671dea3f5482e8f8d003e00a485f8055015e160486b80352192187c1fd4035843e0e4425490d903ea081c00290a71aba0644138812c802300240278039031a058c095816102ce05947ea900d21ae42d400887350a36157c21490bf21920e4427e84a904aa0eb43d8831f21e9004602780391e920044014803500ce10cc85f40118012013c01c8f4902c63f5402a8165216a059c86b8161201a) (ReplayFast.packedGroup 6 0x1cc1368d690512401c74c8ea91c4207a413d8e1b014e1e82005c00900a201ac29183b1011a01cc2bf802300be00b4682851901c202ec0058289011e0372005c06b0a4602342bf802d0046002435983cb1a0a01440278169001611048f98155018e10dc267808f0ac208b40448a1a807b00243788668806b00240288246803b0ec4004806b1a0a1bc428c852300a219840618ebb07fa0072017c00900a210bc01786dd006900e65b7858f0ffe1c642e986e503ee01d201ac06b00121bc401680231a0a013c02c84670a320024028804f006a02b45028a1f0236163c06689cf236e04ec3bb4035801235a42f98051019a00d46d48cb8806b002402880e7016500be0168023001234143788051009e00bc6638cc1144e039c54d402f805a008c004806b0de235a428c8523005e023c1588035019a00c603580090de200d468285190062288450384e3143500c6004806b1a0a1bc46b485f30a32148c0288da918f632ec018803c806b01ac28c852300120144027804b152a26c453f8031850a07dc852402f80120144011806b1a0a148c0278031005e431438b8f93019a1b940254031805a008c004806b1a0a1bc428c80510f3600cc6e487dd0e3a00c463d81271ac62de2018cb6f006100ce016863d03aa06a2018c0091ad217cc028804f14422a540668da8805f00b401180091a0a1bc46b485f3009e030c08d82bf10121d34017864b144200d454a8b7f035e0902017c00900a2013c41a8a2501ce3312016c0091ad20144017802d07be00ca016c06b00121bc40178bf90cc200b40118d051ad217cc28c8523007200c406182bf100e1d1c0208d4b06d101066178c350c9630ca017c02d004600240358d050a3e148c028804f01be14b401783d91f0e00e602f832e805f0024035851f005a013c29680df0046146435983cb1a0a1bc46b4852300a2119c2a4864507fa00dc7c48f8701aa00e471a806f000615fc046885f06c63e3c6b780011f1605a41ca813300ee3d92016c06b0a3e013c016802f0c8a0f8c01dc06b00460024378802f0a4614642a483fd006e147c682804f01be1acc1e58d6900a23e1c06a803900de000c2bf808d1ade05bc0ed403986ea010a01bc04f0012147c06f8d051ad2148c028805f1256025c39a8207040207d400f8004805f013c03580090a3e037c0118d050de235a428c852300a200bc02f80d1019e30a44b7804714c900be03585230012341428f83d9009e037c02883e31f0d00b6011800900d634143788d690be61464291805117f21984016802f00be00c401b8dd11e3a01ec01c858f0cae194c4148c82807304d42668098806f002428f852300a2157c1ec8033885e3c72018c0090a3e148c0288ddd218a3c741ec402f80d600243788bf90cc2008c682851f0a32148c028804f0186377478e83d9218a03440668c27183a3e4c0fb8094805b2fe4004851f0a46014402783f31bba3c741ec90c500be0c62011c06b0a3e0052010c00900a210bc68286f10a3e1acc02780df0e8a01140a881531e2e0bac04140078012014421785230a321acc15383a70a3e35a402780df000e3cdc1558265011a0a2408f401b8012013c6b4852300a21cd4103820103ea0224002801b0052007e004805105a63e0c00081e51ef1007600480510441006e00486b3200e27240bb8fc4802700240288fd11f0e03c4817400d801201447ed8f9301e240e2005c00900a20182004c01b0c16004c004800b02d2142c286851b0a321454006804f099200e4155920307b2078402982a908fe035c1cf8ce30066023a00dc21b0015004e00586b10c1e1afa005c009012205bc0778021004602fc7fc800b002603fc0f040138012024407780bf004605bc7fc800b0d761a7c0b1919d02d200340278013003a184c1fb860f0c1645cc30a801b011e096c1248237024a007a00dc60b001203bc05f802302de3fe404886bb0d3e183c8b9861507ee1b440b1919d02d2013c00d820b046e049412f824f003f03246748039000a3d048458f85205a026c018401d801a0d2c047801b809e183c0d5820a802700240058163233a05a400d815905e6153c009401b801203bc05f802302de3fe4048800b0d761a7c309801b09921314145804d0c1645ca00dc00b0006182c00480ef0046002c30983f7003a006c01080bd017e05bc7fc80910d761a7c0b1919d02d2013c064860f22e6007c01c80e4803f03548d891b90fbd0076005800901de008c0b78ff9003601fc04086450fbe449c009c6130a49002e00480ef017e008c00d802102c605bc8ce8169001a1afc35781e10cd20ffc0098d5106620cfc03f800a8027013c01c80a501563ab46888f848017002407780230d7e1abc1ff866900420784346816f02c646740b8809102d200340cc8283011e04941088901035a0964319800b011600240b8809103ae04cc00282ff015e3444058400d8012013c0148169003a003400991a302de058c0778523087210a42198065011e008401186bf0d1a1abc0f08669041a06ac03c81a50b3a0ab46f28bbf00720314099805d0009004e10d800d801205a402780290026184c8d1851902c605540068f3f000600e40fe813300f900760048169009e00a400f820700260804309801d01b6468c36786450a320574260800d000607f40428568803f086c00491a30a4601aa00ec2070026)) (q (ReplayFast.packedGroup 4 0x284450801b1b523abc01080b3000e2de2002c023009e033402c400380d6148c0048d050a3e00041ec86f10a3201447c38281098a000a000c0090de219a4027806b0a461464004851f1ad217cc3788d05004600b4005801301be119c0288005001a07a40f78f931c6a3e0c7bc8011003209d40008037053e01bc61180030062121c01d40138a5a048c49586ef0836005c02f8038802300246b485190a46014471a8019053e01bc2448002801b002c002802d004e002c002804f00d6002428f80df005a146435983cb1a0a1bc42918051208200941fb829f024600d2002c04f00d6002428f80df005a1bc46b4852300a21cd4103820103ea001400f890702460cda005c00900d61bc4005855f002219a400e800c8023148c39a8549009e00a40b4815d02aa1624015400d80120144035851f0de2148c28c83fd1a0a03646b481f5000a081c02d86b3009e0bd40498103001a16242c08003020209142e880e902690036004806b1a0a1bc428f852300260044006401d80d60024005855f1ad207d429187350a920bac0158aad011a05540b4816d05e9002e035854908ce00b401180090a321acc1e586f10a46014401783b100be082400e82eb0c7a1e6c1fe81c30afe023401e8033006a08e40058329011e18c45b291f302de002402885230762) (q (ReplayFast.packedGroup 3 0x401f400580061b940008b2280070a540028009002a000c00340058012005442d877f0e8e356c00286e51a0d002628f806a800f01d4002c51900d5000e0368cf680030c54004806b0a3e14642918051009e1bc46828023005a00041ec800500062e941fd80070016017c85d800d021e27ba006c5230012341428f83d90de235a42f9851900a2013c00d8da90542298c533800f14d1002e003806b00121bc429185190a3e013c0028003174a0fec6828001005a01446138c1d00c630a44f681f7050a023c8524007801201ac682804f005a001400180010a46147c1ec80230de235a42f9805101a213ac3f0874f00b2) (ReplayFast.packedGroup 1 0x9e002402c8001019a0052000c001009e0162000c001000a001c0018048800f1b84002c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35547 : (runProg 6 (evenMask 217) (s35547,get4 s35547 0) p35547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s35547 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z7308,(R u1 Z4 1)⟩,⟨(R u84 Z1012 84),Z5278,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1818,(R Z5690 u120 120),Z1818,Z1818⟩,⟨(R (R Z2690 u20 20) u60 60),Z6664,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4291,Z7605,(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),Z5390,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z5810 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4711 u120 120),Z7818,(R u12 Z560 12)⟩,⟨Z1394,Z5484,Z1394,Z1394⟩,⟨(R Z2212 u44 44),Z6072,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z777 12),Z5023,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1646,(R Z5581 u120 120),Z1646,Z1646⟩,⟨(R u108 Z2487 108),Z6364,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3570,Z7110,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7420,(R u65 Z31 65)⟩,⟨Z1044,(R Z5306 u127 127),Z1044,Z1044⟩,⟨Z1848,(R Z5731 u127 127),Z1848,Z1848⟩,⟨(R Z2745 u61 61),Z6721,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4405,Z7685,(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5420,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),(R (R Z5836 u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6824,Z3018,Z3018⟩⟩,⟨⟨Z632,Z4939,Z632,Z632⟩,⟨Z1461,(R Z5505 u127 127),Z1461,Z1461⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6152,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3425,Z6924,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z5050 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5616 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6432,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,Z7158,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7463,(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5337 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z6745,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4499,Z7745,(R u65 Z428 65)⟩,⟨Z1319,Z5437,Z1319,Z1319⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5861 u120 120) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6851,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨(R u126 Z1539 126),(R Z5529 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2377 126),Z6228,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z6992,Z3469,Z3469⟩⟩,⟨⟨(R u84 Z903 84),Z5218,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1734,Z5638,Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z6504,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,Z7205,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4201,Z7530,(R u12 Z159 12)⟩,⟨Z1121,Z5363,Z1121,Z1121⟩,⟨(R (R Z1921 u69 69) u103 103),Z5789,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6769,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4595,Z7768,(R Z490 u76 76)⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6876,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4988 u120 120),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u79 Z1582 79),Z5553,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2413,Z6296,Z2413,Z2413⟩,⟨Z3524,Z7048,Z3524,Z3524⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5255 u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1763,(R Z5662 u127 127),Z1763,Z1763⟩,⟨Z2648,Z6576,Z2648,Z2648⟩,⟨Z3715,Z7264,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3783,Z7354,(R u1 Z10 1)⟩,⟨(R u84 Z1016 84),Z5285,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1824,Z5698,Z1824,Z1824⟩,⟨(R u124 Z2700 124),Z6684,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u7 Z302 7),Z4323,Z7637,(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),Z5399,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,Z5817,Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6801,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,Z4924,Z7831,Z599⟩,⟨(R u12 Z1406 12),Z5489,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u108 Z2220 108),Z6092,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z794 79),Z5029,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1656 u128 128),Z5588,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2498 108),Z6380,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3583,Z7130,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z7442,Z35⟩,⟨Z1058,Z5314,Z1058,Z1058⟩,⟨(R u108 Z1853 108),(R Z5740 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2752,Z6726,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z343 7),Z4437,Z7694,(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),(R Z5842 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6829,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4944,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1475,Z5512,Z1475,Z1475⟩,⟨Z2308,Z6176,Z2308,Z2308⟩,⟨Z3437,Z6936,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),Z5197,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5622 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6452,Z2576,Z2576⟩,⟨Z3633,Z7190,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,Z7481,(R u65 Z68 65)⟩,⟨Z1104,Z5344,Z1104,Z1104⟩,⟨Z1885,(R Z5767 u127 127),Z1885,Z1885⟩,⟨Z2825,Z6752,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z452 12),Z4523,Z7749,(R u12 Z452 12)⟩,⟨(R Z1336 u122 122),(R Z5442 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5870 u120 120) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3198 126),Z6858,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z690,(R Z4965 u127 127),Z690,Z690⟩,⟨(R u126 Z1545 126),Z5534,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2388 126),Z6244,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z6996,Z3489,Z3489⟩⟩,⟨⟨Z908,Z5224,Z908,Z908⟩,⟨Z1741,Z5643,Z1741,Z1741⟩,⟨Z2620,Z6524,Z2620,Z2620⟩,⟨Z3675,Z7227,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4219,Z7578,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5370 u120 120),Z1126,Z1126⟩,⟨Z1925,(R Z5793 u120 120),Z1925,Z1925⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z6777,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4623,Z7774,(R u12 Z503 12)⟩,⟨Z1372,Z5468,Z1372,Z1372⟩,⟨(R (R Z2161 u46 46) u58 58),Z6020,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z6883,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4997,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1611,Z5562,Z1611,Z1611⟩,⟨(R Z2427 u15 15),Z6312,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3533,Z7060,Z3533,Z3533⟩⟩,⟨⟨(R u84 Z1000 84),Z5260,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1768,(R Z5669 u120 120),Z1768,Z1768⟩,⟨Z2661,Z6596,Z2661,Z2661⟩,⟨Z3721,Z7270,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z7372,(R u1 Z14 1)⟩,⟨(R u84 Z1020 84),Z5294,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1831,(R Z5704 u127 127),Z1831,Z1831⟩,⟨(R u84 Z2708 84),Z6712,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4343,Z7647,(R u7 Z309 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5407 u127 127),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨Z1972,(R Z5822 u127 127),Z1972,Z1972⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4929,Z7840,(R Z620 u15 15)⟩,⟨(R u84 Z1425 84),Z5494,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,Z6112,Z2241,Z2241⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R Z5035 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5594,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7135,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7446,(R u1 Z40 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5319,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u108 Z1858 108),(R Z5747 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2766,Z6736,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),(R Z4459 u120 120),Z7733,(R u1 Z392 1)⟩,⟨Z1282,(R Z5428 u120 120),Z1282,Z1282⟩,⟨Z2041,(R Z5847 u120 120),Z2041,Z2041⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6841,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z657,(R Z4951 u127 127),Z657,Z657⟩,⟨Z1496,Z5517,Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),Z6192,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z6949,Z3445,Z3445⟩⟩,⟨⟨(R Z887 u20 20),(R Z5207 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z5627,Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),Z6468,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3644,Z7195,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z4079,Z7502,Z87⟩,⟨Z1108,Z5348,Z1108,Z1108⟩,⟨Z1895,(R Z5776 u120 120),Z1895,Z1895⟩,⟨Z2829,Z6756,Z2829,Z2829⟩⟩,⟨⟨Z472,(R Z4551 u127 127),Z7754,Z472⟩,⟨(R Z1340 u122 122),(R Z5451 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2095 57),Z5968,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z6863,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z695,Z4975,Z695,Z695⟩,⟨Z1557,(R Z5539 u120 120),Z1557,Z1557⟩,⟨(R u126 Z2394 126),Z6260,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7024,Z3500,Z3500⟩⟩,⟨⟨(R Z938 u20 20),(R Z5234 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1754,(R Z5649 u127 127),Z1754,Z1754⟩,⟨Z2632,Z6540,Z2632,Z2632⟩,⟨Z3690,Z7249,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R Z4243 u120 120),Z7591,Z247⟩,⟨(R u7 Z1135 7),Z5377,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5798,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2885,Z6785,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z547 12),Z4651,Z7789,(R u12 Z547 12)⟩,⟨Z1379,Z5473,Z1379,Z1379⟩,⟨(R u108 Z2173 108),Z6040,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5012,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u64 Z1616 64),(R Z5569 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6328,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z1004 84),Z5264,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1790,Z5676,Z1790,Z1790⟩,⟨Z2665,Z6620,Z2665,Z2665⟩,⟨Z3737,Z7280,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7401,(R u1 Z18 1)⟩,⟨Z1025,(R Z5300 u120 120),Z1025,Z1025⟩,⟨(R Z1844 u44 44),Z5717,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6716,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4375,Z7652,(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5414 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1976,(R Z5829 u120 120),Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z6819,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u79 Z626 79),(R Z4934 u120 120),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u124 Z1433 124),Z5499,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6132,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z5044 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1678 1),Z5602,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2538 121),Z6416,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3608,Z7145,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,Z7452,(R u1 Z44 1)⟩,⟨Z1077,Z5323,Z1077,Z1077⟩,⟨(R u108 Z1862 108),Z5755,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2771,Z6740,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z421 65),Z4475,Z7740,(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5433,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2052,(R Z5854 u120 120),Z2052,Z2052⟩,⟨(R u121 Z3060 121),Z6846,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4956,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5522,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2344,Z6208,Z2344,Z2344⟩,⟨Z3454,Z6976,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z894 84),Z5212,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1726,Z5632,Z1726,Z1726⟩,⟨Z2602,Z6488,Z2602,Z2602⟩,⟨Z3651,Z7200,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,Z7522,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5355,Z1115,Z1115⟩,⟨Z1905,(R Z5782 u127 127),Z1905,Z1905⟩,⟨Z2837,Z6761,Z2837,Z2837⟩⟩,⟨⟨Z486,Z4575,Z7761,Z486⟩,⟨Z1349,Z5457,Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z5984,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3221 64),Z6868,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z701,Z4983,Z701,Z701⟩,⟨(R Z1577 u15 15),Z5546,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2403,Z6276,Z2403,Z2403⟩,⟨Z3506,Z7043,Z3506,Z3506⟩⟩,⟨⟨Z943,Z5243,Z943,Z943⟩,⟨Z1759,Z5656,Z1759,Z1759⟩,⟨Z2643,Z6560,Z2643,Z2643⟩,⟨Z3708,Z7255,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z270,Z4271,Z7596,Z270⟩,⟨(R u7 Z1143 7),Z5383,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R Z5804 u120 120),Z1951,Z1951⟩,⟨(R u64 Z2895 64),Z6790,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4683 u120 120),Z7806,(R u12 Z552 12)⟩,⟨Z1390,(R Z5480 u127 127),Z1390,Z1390⟩,⟨(R Z2187 u122 122),Z6056,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3327,Z6891,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z770 12),(R Z5018 u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1634,(R Z5576 u127 127),Z1634,Z1634⟩,⟨(R u64 Z2464 64),Z6348,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3564,Z7085,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z1008 84),Z5270,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5683,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2672,Z6644,Z2672,Z2672⟩,⟨Z3756,Z7298,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z7314,(R u1 Z5 1)⟩,⟨(R u84 Z1013 84),Z5279,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z5692 u127 127),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u60 60),Z6668,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4303 u120 120),Z7607,(R (R Z296 u69 69) u72 72)⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨Z1959,(R Z5811 u120 120),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6796,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4719 u127 127),Z7820,(R u12 Z563 12)⟩,⟨Z1395,(R Z5485 u120 120),Z1395,Z1395⟩,⟨(R Z2213 u44 44),Z6076,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨(R Z782 u15 15),Z5024,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1649,(R Z5583 u127 127),Z1649,Z1649⟩,⟨(R u108 Z2491 108),Z6368,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3572,Z7118,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7431,(R u65 Z32 65)⟩,⟨Z1046,(R Z5307 u120 120),Z1046,Z1046⟩,⟨(R u108 Z1849 108),(R Z5735 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2748,Z6723,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),Z4407,Z7688,(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5421,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6826,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z635,Z4940,Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5507 u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6160,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3427,Z6925,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R Z5051 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5617,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7165,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7466,(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5340,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,Z5761,Z1873,Z1873⟩,⟨(R u126 Z2816 126),Z6748,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4503 u120 120),Z7746,(R u65 Z430 65)⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5863 u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6853,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z683,Z4961,Z683,Z683⟩,⟨(R u126 Z1541 126),(R Z5531 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6232,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z6993,Z3472,Z3472⟩⟩,⟨⟨(R u84 Z904 84),(R Z5219 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1735,Z5639,Z1735,Z1735⟩,⟨(R Z2612 u122 122),Z6508,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3665,Z7217,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4207,Z7533,(R Z164 u20 20)⟩,⟨Z1123,Z5364,Z1123,Z1123⟩,⟨(R Z1922 u69 69),Z5790,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6771,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4599,Z7769,(R Z492 u76 76)⟩,⟨Z1361,Z5465,Z1361,Z1361⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6004,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6877,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4990 u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1585 79),(R Z5558 u127 127),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2415,Z6300,Z2415,Z2415⟩,⟨Z3527,Z7051,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z997 84),(R Z5257 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1764,Z5663,Z1764,Z1764⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3716,Z7265,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,Z7355,(R u1 Z11 1)⟩,⟨(R u84 Z1017 84),Z5288,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R Z5699 u120 120),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2701 84) 124),Z6688,(R u124 (R u84 Z2701 84) 124),(R u124 (R u84 Z2701 84) 124)⟩⟩,⟨⟨(R u7 Z303 7),Z4331,Z7643,(R u7 Z303 7)⟩,⟨Z1206,(R Z5400 u120 120),Z1206,Z1206⟩,⟨Z1966,Z5818,Z1966,Z1966⟩,⟨(R u121 Z2954 121),Z6808,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z605,Z4926,Z7834,Z605⟩,⟨(R (R Z1416 u20 20) u60 60),Z5490,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u108 Z2222 108),Z6100,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,Z6902,Z3373,Z3373⟩⟩,⟨⟨Z800,Z5030,Z800,Z800⟩,⟨(R Z1657 u128 128),Z5589,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2504 u128 128),Z6384,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3585,Z7131,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7443,(R u1 Z36 1)⟩,⟨Z1067,Z5315,Z1067,Z1067⟩,⟨Z1854,(R Z5742 u127 127),Z1854,Z1854⟩,⟨Z2755,Z6731,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z344 7),Z4453,Z7696,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),Z5843,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6836,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z4946,Z652,Z652⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3439,Z6937,Z3439,Z3439⟩⟩,⟨⟨Z859,Z5198,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5624 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6456,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,Z7192,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,Z7482,(R u65 Z69 65)⟩,⟨Z1105,Z5345,Z1105,Z1105⟩,⟨Z1888,Z5768,Z1888,Z1888⟩,⟨Z2826,Z6753,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z453 12),Z4527,Z7751,(R u12 Z453 12)⟩,⟨(R Z1337 u122 122),Z5443,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z6860,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z691,Z4966,Z691,Z691⟩,⟨(R u126 Z1546 126),Z5536,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z6248,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩,⟨⟨Z910,Z5227,Z910,Z910⟩,⟨Z1743,(R Z5644 u120 120),Z1743,Z1743⟩,⟨Z2623,Z6528,Z2623,Z2623⟩,⟨Z3677,Z7228,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4221,Z7588,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z5372 u127 127),Z1127,Z1127⟩,⟨Z1928,(R Z5795 u127 127),Z1928,Z1928⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6780,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z519 u15 15),Z4627,Z7775,(R Z519 u15 15)⟩,⟨Z1373,Z5469,Z1373,Z1373⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6028,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4999 u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1612,(R Z5563 u120 120),Z1612,Z1612⟩,⟨(R u79 Z2431 79),Z6316,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3534,Z7061,Z3534,Z3534⟩⟩,⟨⟨(R u84 Z1001 84),Z5261,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1773,(R Z5671 u127 127),Z1773,Z1773⟩,⟨Z2662,Z6600,Z2662,Z2662⟩,⟨Z3722,Z7273,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,Z7375,(R u1 Z15 1)⟩,⟨(R u84 Z1021 84),(R Z5295 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1834,(R (R Z5706 u120 120) u127 127),Z1834,Z1834⟩,⟨(R u124 (R u84 Z2712 84) 124),Z6713,(R u124 (R u84 Z2712 84) 124),(R u124 (R u84 Z2712 84) 124)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4359 u120 120),Z7649,(R u7 Z313 7)⟩,⟨Z1235,(R Z5409 u120 120),Z1235,Z1235⟩,⟨Z1973,(R Z5825 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2958 121),Z6815,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4930,Z7846,(R Z621 u15 15)⟩,⟨(R u124 Z1427 124),Z5495,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u108 Z2269 108),Z6116,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3380,Z6908,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R Z5039 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5595 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6404,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,Z7136,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7448,(R u1 Z41 1)⟩,⟨(R Z1074 u69 69),Z5320,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u108 Z1859 108),(R Z5749 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2767,Z6737,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),(R Z4465 u127 127),Z7734,(R u1 Z398 1)⟩,⟨Z1288,(R Z5430 u127 127),Z1288,Z1288⟩,⟨Z2042,(R Z5849 u127 127),Z2042,Z2042⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6842,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨Z1497,(R Z5518 u120 120),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),Z6196,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,Z6953,Z3446,Z3446⟩⟩,⟨⟨(R Z888 u20 20),Z5208,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1714,Z5628,Z1714,Z1714⟩,⟨Z2589,Z6472,Z2589,Z2589⟩,⟨Z3645,Z7196,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z5349 u120 120),Z1109,Z1109⟩,⟨Z1897,(R Z5778 u127 127),Z1897,Z1897⟩,⟨Z2830,Z6757,Z2830,Z2830⟩⟩,⟨⟨Z476,Z4555,Z7756,Z476⟩,⟨Z1341,(R Z5453 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5972,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z6864,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z696,(R Z4976 u120 120),Z696,Z696⟩,⟨Z1560,(R Z5541 u127 127),Z1560,Z1560⟩,⟨Z2396,Z6264,Z2396,Z2396⟩,⟨Z3501,Z7025,Z3501,Z3501⟩⟩,⟨⟨(R Z940 u20 20),Z5235,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,(R (R Z5651 u120 120) u127 127),Z1755,Z1755⟩,⟨Z2634,Z6544,Z2634,Z2634⟩,⟨Z3691,Z7250,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z267,(R Z4251 u127 127),Z7592,Z267⟩,⟨(R u7 Z1137 7),(R Z5379 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1946 u46 46),(R Z5799 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u64 Z2886 64),Z6786,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4659,Z7798,(R u12 Z548 12)⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨(R u108 Z2175 108),Z6044,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3324,Z6888,Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5013,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1623,(R Z5571 u127 127),Z1623,Z1623⟩,⟨Z2454,Z6332,Z2454,Z2454⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1005 84),(R Z5265 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1791,(R Z5677 u120 120),Z1791,Z1791⟩,⟨Z2666,Z6628,Z2666,Z2666⟩,⟨Z3738,Z7285,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7410,(R u65 Z21 65)⟩,⟨Z1027,(R Z5302 u127 127),Z1027,Z1027⟩,⟨Z1845,Z5718,Z1845,Z1845⟩,⟨(R (R Z2741 u54 54) u61 61),Z6717,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4383,Z7662,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5416 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1981 7),(R Z5831 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6821,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u79 Z628 79),(R Z4936 u127 127),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z5500 u120 120),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6136,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R Z5046 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,(R Z5607 u127 127),Z1680,Z1680⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z7149,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7454,(R u1 Z45 1)⟩,⟨Z1079,(R Z5324 u120 120),Z1079,Z1079⟩,⟨Z1863,Z5756,Z1863,Z1863⟩,⟨(R u126 Z2803 126),Z6741,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4483,Z7741,(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5434,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,(R Z5856 u127 127),Z2053,Z2053⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6847,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4957,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5524,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3455,Z6979,Z3455,Z3455⟩⟩,⟨⟨Z899,Z5214,Z899,Z899⟩,⟨Z1727,Z5634,Z1727,Z1727⟩,⟨(R Z2607 u122 122),Z6492,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3656,Z7201,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R Z4111 u120 120),Z7523,Z141⟩,⟨Z1116,Z5357,Z1116,Z1116⟩,⟨Z1914,(R Z5783 u120 120),Z1914,Z1914⟩,⟨Z2839,Z6762,Z2839,Z2839⟩⟩,⟨⟨(R Z487 u76 76),(R Z4579 u120 120),Z7762,(R Z487 u76 76)⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u121 Z2126 121),Z5988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6869,Z3231,Z3231⟩⟩,⟨⟨Z702,Z4984,Z702,Z702⟩,⟨(R Z1578 u15 15),(R Z5548 u120 120),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z3517,Z7044,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z945 84),(R Z5244 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1760,Z5657,Z1760,Z1760⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,⟨Z3710,Z7256,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z290,Z4275,Z7597,Z290⟩,⟨(R u7 Z1145 7),Z5384,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,(R Z5806 u127 127),Z1953,Z1953⟩,⟨Z2897,Z6791,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z554 12),(R Z4691 u127 127),Z7809,(R u12 Z554 12)⟩,⟨Z1391,Z5481,Z1391,Z1391⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨Z3328,Z6892,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z771 12),(R Z5020 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1637,Z5577,Z1637,Z1637⟩,⟨(R u64 Z2474 64),Z6352,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3566,Z7087,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z1009 84),(R Z5274 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1815 u67 67),(R Z5684 u120 120),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2678,Z6648,Z2678,Z2678⟩,⟨Z3757,Z7299,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7322,(R u1 Z6 1)⟩,⟨(R u84 Z1014 84),(R Z5282 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1821,(R Z5695 u120 120),Z1821,Z1821⟩,⟨(R u124 Z2694 124),Z6672,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4311 u127 127),Z7613,(R (R Z297 u69 69) u72 72)⟩,⟨Z1197,(R Z5394 u120 120),Z1197,Z1197⟩,⟨Z1960,(R Z5813 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6798,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R (R Z4727 u120 120) u127 127),Z7822,(R (R u12 Z569 12) u44 44)⟩,⟨(R u12 Z1397 12),(R Z5487 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2217 108),Z6080,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z787 79),(R Z5026 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u128 128),(R (R Z5585 u120 120) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 Z2493 108),Z6372,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3574,Z7128,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7433,(R u65 Z33 65)⟩,⟨Z1047,(R Z5309 u127 127),Z1047,Z1047⟩,⟨Z1851,(R Z5737 u127 127),Z1851,Z1851⟩,⟨Z2749,Z6724,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),(R Z4411 u120 120),Z7690,(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),Z5839,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6827,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4941,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5509,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6168,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3428,Z6926,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R Z5053 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5618,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z6444,Z2556,Z2556⟩,⟨Z3621,Z7187,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7469,(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5342,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1876,Z5764,Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z6749,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4515,Z7747,Z436⟩,⟨Z1328,Z5439,Z1328,Z1328⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5865 u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6856,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z685,Z4962,Z685,Z685⟩,⟨(R u126 Z1542 126),Z5532,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),Z6236,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3486,Z6994,Z3486,Z3486⟩⟩,⟨⟨(R u84 Z905 84),(R Z5221 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1736,(R Z5640 u120 120),Z1736,Z1736⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,⟨Z3666,Z7224,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4211,Z7556,(R u84 Z183 84)⟩,⟨Z1124,Z5367,Z1124,Z1124⟩,⟨(R (R Z1923 u69 69) u103 103),Z5791,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z6774,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z493,(R Z4611 u120 120),Z7770,Z493⟩,⟨Z1364,Z5466,Z1364,Z1364⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6008,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6881,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4992,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5559,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2418,Z6304,Z2418,Z2418⟩,⟨Z3530,Z7058,Z3530,Z3530⟩⟩,⟨⟨(R u84 Z998 84),Z5258,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨Z2658,Z6584,Z2658,Z2658⟩,⟨Z3718,Z7266,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,Z7357,(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),Z5292,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,(R Z5701 u127 127),Z1828,Z1828⟩,⟨(R u124 Z2706 124),Z6704,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u7 Z305 7),Z4335,Z7644,(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),(R Z5402 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1969,Z5819,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z606,Z4927,Z7835,Z606⟩,⟨Z1421,(R Z5491 u120 120),Z1421,Z1421⟩,⟨(R u108 Z2224 108),Z6104,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3375,Z6903,Z3375,Z3375⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5031,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1658 u128 128),Z5590,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2507,Z6392,Z2507,Z2507⟩,⟨Z3589,Z7132,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z7444,(R u1 Z38 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5317,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z1855 108),(R Z5744 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2761,Z6732,Z2761,Z2761⟩⟩,⟨⟨Z387,Z4455,Z7697,Z387⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),(R Z5844 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6839,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,Z4947,Z653,Z653⟩,⟨Z1487,Z5515,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6184,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z6938,Z3441,Z3441⟩⟩,⟨⟨Z864,Z5202,Z864,Z864⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6460,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,Z7193,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,Z7488,(R u65 Z70 65)⟩,⟨Z1106,Z5346,Z1106,Z1106⟩,⟨Z1893,(R Z5771 u120 120),Z1893,Z1893⟩,⟨Z2827,Z6754,Z2827,Z2827⟩⟩,⟨⟨(R u12 Z456 12),Z4539,Z7752,(R u12 Z456 12)⟩,⟨(R Z1338 u122 122),Z5447,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2086 57),Z5960,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6861,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z692,Z4970,Z692,Z692⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6252,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3495,Z7000,Z3495,Z3495⟩⟩,⟨⟨Z915,Z5231,Z915,Z915⟩,⟨Z1746,(R Z5646 u127 127),Z1746,Z1746⟩,⟨Z2625,Z6532,Z2625,Z2625⟩,⟨Z3679,Z7237,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,Z7589,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z5373,Z1128,Z1128⟩,⟨Z1931,Z5796,Z1931,Z1931⟩,⟨(R u64 Z2883 64),Z6783,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4635,Z7777,(R u79 Z538 79)⟩,⟨Z1375,(R Z5470 u120 120),Z1375,Z1375⟩,⟨(R u108 Z2164 108),Z6032,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3320,Z6885,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5001 u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1614,(R Z5565 u127 127),Z1614,Z1614⟩,⟨(R u79 Z2434 79),Z6320,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3545,Z7072,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1002 84),Z5262,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨Z2663,Z6608,Z2663,Z2663⟩,⟨Z3733,Z7276,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,Z7390,(R u1 Z16 1)⟩,⟨(R u84 Z1022 84),(R Z5297 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨Z2719,Z6714,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4367 u127 127),Z7650,(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5411 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1974,(R Z5827 u127 127),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z623 u15 15),Z4931,Z7852,(R Z623 u15 15)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z5496 u120 120),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6124,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R Z5041 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5597 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z7137,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7450,(R u1 Z42 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5321,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1860,(R (R Z5751 u120 120) u127 127),Z1860,Z1860⟩,⟨Z2769,Z6738,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),(R Z4467 u127 127),Z7736,(R u65 Z415 65)⟩,⟨Z1302,Z5431,Z1302,Z1302⟩,⟨Z2044,(R (R Z5851 u120 120) u127 127),Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z6843,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4953,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1498,(R Z5520 u127 127),Z1498,Z1498⟩,⟨Z2336,Z6200,Z2336,Z2336⟩,⟨Z3447,Z6961,Z3447,Z3447⟩⟩,⟨⟨(R u84 Z891 84),Z5209,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1723,(R Z5629 u120 120),Z1723,Z1723⟩,⟨Z2598,Z6476,Z2598,Z2598⟩,⟨Z3647,Z7197,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,Z7509,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R Z5351 u127 127),Z1112,Z1112⟩,⟨Z1902,Z5779,Z1902,Z1902⟩,⟨Z2833,Z6758,Z2833,Z2833⟩⟩,⟨⟨Z483,Z4559,Z7757,Z483⟩,⟨Z1346,Z5454,Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),Z6866,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z699,(R Z4978 u127 127),Z699,Z699⟩,⟨Z1566,Z5542,Z1566,Z1566⟩,⟨Z2401,Z6268,Z2401,Z2401⟩,⟨Z3503,Z7026,Z3503,Z3503⟩⟩,⟨⟨(R Z941 u20 20),Z5239,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨Z2635,Z6548,Z2635,Z2635⟩,⟨Z3696,Z7252,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z268,Z4255,Z7594,Z268⟩,⟨(R u7 Z1139 7),(R Z5381 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5801 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z6787,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4663 u120 120),Z7801,(R u12 Z549 12)⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6048,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z5015,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u64 Z1626 64),Z5573,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2462 64),Z6340,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3551,Z7079,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5267 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1799,(R Z5679 u127 127),Z1799,Z1799⟩,⟨Z2667,Z6632,Z2667,Z2667⟩,⟨Z3741,Z7291,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7411,(R u65 Z22 65)⟩,⟨Z1032,Z5303,Z1032,Z1032⟩,⟨(R u108 Z1846 108),Z5719,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6719,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4387,Z7668,(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),Z5418,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1984 7),(R Z5832 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u79 Z629 79),Z4937,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z5502 u127 127),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u108 Z2279 108),Z6140,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3388,Z6922,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),Z5047,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5613,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z7150,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7458,(R u65 Z62 65)⟩,⟨Z1082,(R Z5326 u127 127),Z1082,Z1082⟩,⟨(R u108 Z1864 108),Z5757,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2806 126),Z6742,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4487,Z7742,(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5435,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2054,(R Z5857 u120 120),Z2054,Z2054⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6848,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4958,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5525,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6216,Z2346,Z2346⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z901 84),Z5216,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,(R Z5635 u120 120),Z1729,Z1729⟩,⟨(R Z2608 u122 122),Z6496,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3658,Z7203,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4119 u127 127),Z7526,(R u12 Z152 12)⟩,⟨Z1118,(R Z5360 u120 120),Z1118,Z1118⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5785 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2840,Z6763,Z2840,Z2840⟩⟩,⟨⟨(R Z488 u76 76),(R Z4587 u127 127),Z7766,(R Z488 u76 76)⟩,⟨Z1355,(R Z5461 u120 120),Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z5992,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6872,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z703,Z4985,Z703,Z703⟩,⟨(R Z1579 u15 15),(R Z5550 u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2407,Z6288,Z2407,Z2407⟩,⟨Z3519,Z7045,Z3519,Z3519⟩⟩,⟨⟨(R u84 Z947 84),(R Z5246 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨Z2646,Z6568,Z2646,Z2646⟩,⟨Z3712,Z7257,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z293,Z4279,Z7598,Z293⟩,⟨(R u7 Z1146 7),(R Z5387 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5807,Z1954,Z1954⟩,⟨(R u64 Z2898 64),Z6792,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4699 u120 120),Z7810,(R u12 Z557 12)⟩,⟨Z1392,Z5482,Z1392,Z1392⟩,⟨Z2207,Z6064,Z2207,Z2207⟩,⟨Z3331,Z6893,Z3331,Z3331⟩⟩,⟨⟨Z774,Z5021,Z774,Z774⟩,⟨Z1638,(R Z5578 u120 120),Z1638,Z1638⟩,⟨(R u108 Z2481 108),Z6356,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3568,Z7097,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5276 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5686 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R Z2688 u20 20) u60 60),Z6652,(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,⟨Z3763,Z7300,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,Z7337,(R u1 Z7 1)⟩,⟨(R u84 Z1015 84),(R Z5284 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1822,(R Z5697 u127 127),Z1822,Z1822⟩,⟨(R u84 Z2696 84),Z6680,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z298 u69 69),Z4319,Z7633,(R Z298 u69 69)⟩,⟨(R Z1203 u20 20),(R Z5396 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1962,(R (R Z5815 u120 120) u127 127),Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4921,Z7825,(R (R u12 Z572 12) u44 44)⟩,⟨(R u12 Z1400 12),Z5488,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u108 Z2219 108),Z6084,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z788 79),(R Z5028 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1655 u128 128),Z5587,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2495,Z6376,Z2495,Z2495⟩,⟨Z3575,Z7129,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3809,Z7439,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1049,(R (R Z5311 u120 120) u127 127),Z1049,Z1049⟩,⟨(R u108 Z1852 108),Z5738,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2751,Z6725,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z342 7),Z4427,Z7692,(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z5840 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z6828,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4943,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5511,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z6172,Z2295,Z2295⟩,⟨Z3433,Z6933,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5055 u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5619,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6448,Z2560,Z2560⟩,⟨Z3632,Z7189,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,Z7472,(R u65 Z67 65)⟩,⟨Z1103,Z5343,Z1103,Z1103⟩,⟨Z1879,(R Z5765 u120 120),Z1879,Z1879⟩,⟨(R Z2821 u120 120),Z6750,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z440,Z4519,Z7748,Z440⟩,⟨Z1331,(R Z5440 u120 120),Z1331,Z1331⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5867 u120 120) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3197 126),Z6857,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z689,(R Z4963 u120 120),Z689,Z689⟩,⟨(R u126 Z1544 126),Z5533,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),Z6240,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3488,Z6995,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z906 84),Z5222,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1738,(R Z5642 u127 127),Z1738,Z1738⟩,⟨Z2619,Z6516,Z2619,Z2619⟩,⟨Z3671,Z7226,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4215,Z7568,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1125,Z5368,Z1125,Z1125⟩,⟨Z1924,Z5792,Z1924,Z1924⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z6776,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4619 u127 127),Z7771,(R u12 Z497 12)⟩,⟨Z1370,Z5467,Z1370,Z1370⟩,⟨(R (R Z2160 u44 44) u58 58),Z6012,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6882,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4996,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1606,Z5561,Z1606,Z1606⟩,⟨(R Z2425 u15 15),Z6308,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3531,Z7059,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z999 84),Z5259,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,Z5668,Z1767,Z1767⟩,⟨Z2660,Z6592,Z2660,Z2660⟩,⟨Z3719,Z7267,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z7359,(R u1 Z13 1)⟩,⟨(R u84 Z1019 84),Z5293,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,(R Z5702 u120 120),Z1830,Z1830⟩,⟨(R u124 (R u84 Z2707 84) 124),Z6708,(R u124 (R u84 Z2707 84) 124),(R u124 (R u84 Z2707 84) 124)⟩⟩,⟨⟨(R u7 Z306 7),Z4339,Z7645,(R u7 Z306 7)⟩,⟨(R u84 Z1219 84),(R Z5405 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1971,(R Z5820 u120 120),Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,Z4928,Z7836,Z609⟩,⟨(R u84 Z1422 84),(R Z5493 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2225 108),Z6108,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3376,Z6905,Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z5033 u120 120),Z811,Z811⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6396,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7134,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7445,(R u1 Z39 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5318,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1857,(R Z5746 u127 127),Z1857,Z1857⟩,⟨Z2764,Z6733,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),(R Z4457 u120 120),Z7698,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5427,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z5846 u127 127),Z2030,Z2030⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6840,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z654,(R Z4949 u120 120),Z654,Z654⟩,⟨Z1495,Z5516,Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),Z6188,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6939,Z3443,Z3443⟩⟩,⟨⟨Z882,(R Z5205 u120 120),Z882,Z882⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),Z6464,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3642,Z7194,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4075,Z7491,(R u65 Z71 65)⟩,⟨Z1107,Z5347,Z1107,Z1107⟩,⟨Z1894,(R Z5773 u127 127),Z1894,Z1894⟩,⟨Z2828,Z6755,Z2828,Z2828⟩⟩,⟨⟨Z459,(R Z4543 u120 120),Z7753,Z459⟩,⟨(R Z1339 u122 122),Z5450,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2089 57),Z5964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z6862,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨Z1554,Z5538,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6256,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩,⟨⟨Z917,(R Z5232 u120 120),Z917,Z917⟩,⟨Z1750,(R Z5647 u120 120),Z1750,Z1750⟩,⟨Z2630,Z6536,Z2630,Z2630⟩,⟨Z3689,Z7248,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4239,Z7590,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5376,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨Z2884,Z6784,Z2884,Z2884⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4639 u120 120),Z7780,(R (R Z543 u67 67) u76 76)⟩,⟨Z1377,(R Z5472 u127 127),Z1377,Z1377⟩,⟨(R u108 Z2166 108),Z6036,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3321,Z6886,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5006,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u64 Z1615 64),Z5566,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u79 Z2440 79),Z6324,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1003 84),Z5263,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨Z2664,Z6612,Z2664,Z2664⟩,⟨Z3735,Z7278,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,Z7398,(R u1 Z17 1)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨(R Z1839 u44 44),(R Z5714 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2735,Z6715,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4371,Z7651,(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1242 57),(R Z5412 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z6818,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4932,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u84 Z1431 84),(R Z5498 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2273 108),Z6128,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨Z833,Z5042,Z833,Z833⟩,⟨(R u1 Z1677 1),Z5598,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),Z6412,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7144,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,Z7451,(R u1 Z43 1)⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨(R u108 Z1861 108),Z5753,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2770,Z6739,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),Z4471,Z7738,(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5432,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2047,Z5853,Z2047,Z2047⟩,⟨(R u121 Z3059 121),Z6845,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4954,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1499,Z5521,Z1499,Z1499⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨Z3449,Z6972,Z3449,Z3449⟩⟩,⟨⟨(R u84 Z892 84),Z5211,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1724,(R Z5631 u127 127),Z1724,Z1724⟩,⟨Z2599,Z6484,Z2599,Z2599⟩,⟨Z3649,Z7199,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,Z7512,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨Z1903,(R Z5780 u120 120),Z1903,Z1903⟩,⟨Z2836,Z6759,Z2836,Z2836⟩⟩,⟨⟨Z485,Z4563,Z7760,Z485⟩,⟨Z1347,Z5456,Z1347,Z1347⟩,⟨(R u121 Z2119 121),Z5980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),Z6867,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z700,Z4981,Z700,Z700⟩,⟨(R Z1574 u15 15),Z5544,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2402,Z6272,Z2402,Z2402⟩,⟨Z3505,Z7038,Z3505,Z3505⟩⟩,⟨⟨(R Z942 u20 20),Z5240,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,Z5655,Z1758,Z1758⟩,⟨Z2642,Z6552,Z2642,Z2642⟩,⟨Z3707,Z7254,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z269,Z4267,Z7595,Z269⟩,⟨(R u7 Z1141 7),Z5382,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5802,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z6788,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z551 12),(R Z4671 u127 127),Z7803,(R u12 Z551 12)⟩,⟨Z1389,(R Z5478 u120 120),Z1389,Z1389⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨(R Z1627 u30 30),(R Z5574 u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2463,Z6344,Z2463,Z2463⟩,⟨Z3563,Z7080,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z1007 84),Z5268,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5680,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2669,Z6636,Z2669,Z2669⟩,⟨Z3754,Z7297,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7413,(R u65 Z23 65)⟩,⟨Z1038,(R Z5304 u120 120),Z1038,Z1038⟩,⟨Z1847,Z5726,Z1847,Z1847⟩,⟨(R (R Z2744 u54 54) u61 61),Z6720,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4391,Z7676,(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),Z5419,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z5834 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6823,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z631,Z4938,Z631,Z631⟩,⟨Z1447,(R Z5503 u120 120),Z1447,Z1447⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6144,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3390,Z6923,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),(R Z5048 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5614 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6428,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,Z7156,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7461,(R u65 Z63 65)⟩,⟨Z1088,Z5336,Z1088,Z1088⟩,⟨Z1867,(R Z5758 u120 120),Z1867,Z1867⟩,⟨(R u126 Z2807 126),Z6743,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4491,Z7743,(R u65 Z427 65)⟩,⟨Z1316,Z5436,Z1316,Z1316⟩,⟨Z2055,(R Z5859 u127 127),Z2055,Z2055⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),Z6849,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨Z679,Z4959,Z679,Z679⟩,⟨(R u126 Z1536 126),Z5528,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6224,Z2347,Z2347⟩,⟨Z3458,Z6986,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z902 84),Z5217,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1730,(R Z5637 u127 127),Z1730,Z1730⟩,⟨(R Z2610 u122 122),Z6500,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3661,Z7204,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4197,Z7528,(R u12 Z156 12)⟩,⟨Z1119,(R Z5362 u127 127),Z1119,Z1119⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5787 u120 120) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2850,Z6764,Z2850,Z2850⟩⟩,⟨⟨(R Z489 u76 76),Z4591,Z7767,(R Z489 u76 76)⟩,⟨Z1358,(R Z5463 u127 127),Z1358,Z1358⟩,⟨Z2131,Z5996,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6875,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z704,Z4987,Z704,Z704⟩,⟨Z1580,Z5551,Z1580,Z1580⟩,⟨Z2412,Z6292,Z2412,Z2412⟩,⟨Z3521,Z7046,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z952 84),Z5247,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1762,(R Z5660 u120 120),Z1762,Z1762⟩,⟨Z2647,Z6572,Z2647,Z2647⟩,⟨Z3713,Z7262,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4283,Z7602,(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),(R Z5389 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1955,(R Z5808 u120 120),Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4707 u127 127),Z7815,(R u12 Z558 12)⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨(R Z2210 u44 44),Z6068,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z6894,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z775 12),Z5022,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1640,(R Z5580 u127 127),Z1640,Z1640⟩,⟨(R u108 Z2485 108),Z6360,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3569,Z7108,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z1011 84),Z5277,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5687,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2689 u20 20),Z6656,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3775,Z7304,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35547 ok35547)
