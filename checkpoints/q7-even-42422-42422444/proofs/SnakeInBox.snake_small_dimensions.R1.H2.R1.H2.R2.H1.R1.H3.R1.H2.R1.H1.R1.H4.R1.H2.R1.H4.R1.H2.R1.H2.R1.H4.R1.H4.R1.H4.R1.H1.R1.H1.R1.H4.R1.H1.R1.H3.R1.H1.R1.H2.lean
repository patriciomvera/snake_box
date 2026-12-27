import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 9150395792063801491480) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 116553870278714) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7010456383720266088468) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740205143287027277830) (lf 3408225) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 1144013269854748700) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 1035951066443415624) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 8560172040397571784730) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 98965375057948) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 7822230229749414133804) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1103509462792863776) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 107763951239216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48930482233353) (lf 112159514787912) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 8412634130898297126964) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 127552476479496) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140204243271902))) (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 8486367048604578218008) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 1144037459110920250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 9932767252) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161342116) (lf 139646432919580) (lf 127555161342116) (lf 127555161342116)) (node (lf 990904631520952460) (lf 9150666036628746534988) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130857723248810) (lf 8191210140623480274976) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 46732801122323) (lf 125351036682247) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 981879282807144492) (lf 12953460909) (lf 12953460909)) (node (lf 14967054547) (lf 16443490398) (lf 14967054547) (lf 14967054547)) (node (lf 2023635) (lf 118760409858116) (lf 2023635) (lf 2023635))) (node (node (lf 972865490711134344) (lf 139647037456456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956087) (lf 8486529193584326639668) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 972852292208951304) (lf 14832853197) (lf 14832853197)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8486457120597125791768) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 91269531746326) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3539321) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 136347495497756) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8855473108646722584676) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 127554355527716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954846693886673028) (lf 98965106786356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170899) (lf 7822239241346715402292) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621060294) (lf 76974940848136) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7986798647) (lf 130857453863016) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378253) (lf 1080989264223535204) (lf 1946378253) (lf 1946378253)) (node (lf 9371810785588483047582) (lf 7822284278442500816950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195679) (lf 7231817308207136849932) (lf 123710025195679) (lf 123710025195679)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 1008900880973791260) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485877828) (lf 1035940071326974024) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870067985174806694) (lf 909809593470238742) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 810731505138958360) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1008926169741606940) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 16442818572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 127554489745446) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671562903) (lf 119856096297018) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578662) (lf 8412580087702768582708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 87970057289736) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708437736) (lf 8560262135479863541828) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10805829787) (lf 1143997876691763224) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 9150593966940080570422) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 104463000387596) (lf 53332689952801) (lf 53332689952801)) (lf 3162395)))) (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 7822239225953552613400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681115941660810297348) (lf 126450682888250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 87970862596116) (lf 15369789603) (lf 15369789603))) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 1008906378532012060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104516) (lf 1035953265466703944) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712081641) (lf 8560027928508030550048) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570224147) (lf 9328607260) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 9371756731943835041836) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 16443031590) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507124957360) (lf 127555160834096) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 84122774184073) (lf 119856096297032) (lf 84122774184073) (lf 84122774184073)) (node (lf 483373) (lf 8265096207105371308084) (lf 483373) (lf 483373)) (node (lf 121510733439179) (lf 855758701360300040) (lf 121510733439179) (lf 121510733439179)) (lf 1148553160883421374))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1008911880453030032) (lf 918817891968155672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027628456416746422278) (lf 1117019159478976570) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003074085041039229124) (lf 7453367392674450538516) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161325704) (lf 1008911876090232860) (lf 127555161325704) (lf 127555161325704)) (node (lf 1062970472097415308) (lf 9150593983432754987092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974509) (lf 1044923081460154400) (lf 1974509) (lf 1974509))) (node (node (lf 46732801187861) (lf 810742500255236140) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 1080958476085690412) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577716441) (lf 1103490773510832196) (lf 16577716441) (lf 16577716441)) (node (lf 1728691) (lf 13288210502) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1080980467862077524) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 8855473082258443518004) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008927827197329612) (lf 8560289124092278980616) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 8412724187497681911832) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 8855446067257749012544) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726957799) (lf 108861718052886) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 1008918473160097820) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 9150666050922397696102) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 8560262117887677497380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954862087250813060) (lf 1008905281637974068) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 1108007568620961942) (lf 81372987424776) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16712130743) (lf 8560172060188781084734) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329101) (lf 774702701744455704) (lf 1946329101) (lf 1946329101)) (node (lf 4362477601) (lf 918834384642572342) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862863) (lf 87970325725196) (lf 140202833862863) (lf 140202833862863)) (lf 3178773))) (node (node (node (lf 188423) (lf 3211609) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 819754091852234780) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175202411205714526218) (lf 981901273039798344) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273498697) (lf 7231844337501482516506) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731785) (lf 954846692946640920) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1117015860944044060) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 134700107169812) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 7969885243834116915238) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 136348770959418) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 918833285130944564) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 8560009900915381501960) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 1044943972181082182) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 8264916047727113371672) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150611981338590085174) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 9395896332) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293467)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 106113677910169) (lf 954846689523875864) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182403) (lf 954875276826345530) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 720657309608706068) (lf 1859779) (lf 1859779))) (node (node (lf 352267) (lf 3457381) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 112155286781980) (lf 11879637129) (lf 11879637129)) (node (lf 121509793849541) (lf 1117019159478976584) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960171) (lf 107762877497376) (lf 16040960171) (lf 16040960171))) (node (node (lf 14161191059) (lf 116553869918215) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1026915279751823404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237781) (lf 1103500667773452336) (lf 121510599237781) (lf 121510599237781)) (node (lf 811091) (lf 108864402407486) (lf 811091) (lf 811091))) (node (node (lf 119307280507017) (lf 123154631229512) (lf 119307280507017) (lf 119307280507017)) (node (lf 532509) (lf 9150539922645040398388) (lf 532509) (lf 532509)) (node (lf 122610245001371) (lf 882780299124572168) (lf 122610245001371) (lf 122610245001371)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1080947480969412632) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 954868679756546112) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 972858889278717972) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 1116998268757737500) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 7969759141945038684196) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190675) (lf 1008900883859898412) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 9150539918246993887276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577667223) (lf 134703462613062) (lf 16577667223) (lf 16577667223)) (node (lf 2007253) (lf 130855172161606) (lf 2007253) (lf 2007253))) (node (node (lf 86871821664394) (lf 1026943869403299936) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117047) (lf 9372026952319524274228) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701855) (lf 7305577262904345001996) (lf 69825498701855) (lf 69825498701855)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 9371954879332323426328) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 8855473088855513284672) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 127553416003606) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 1144026463994478620) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1103478674856214536) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 96768163708966) (lf 16175194343) (lf 16175194343))) (node (node (lf 84022336846697872777953286) (lf 864791193341919286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751396) (lf 954862082686664756) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 8559955857719852957704) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 972881979022901310) (lf 2023655) (lf 2023655))) (node (node (lf 4228128799) (lf 864774695634042904) (lf 4228128799) (lf 4228128799)) (node (lf 12953567408) (lf 1080963973643829302) (lf 12953567408) (lf 12953567408)) (node (lf 140202699612367) (lf 720652911562194956) (lf 140202699612367) (lf 140202699612367)) (lf 3326229))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 918833285130780700) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1117009263874179144) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642341) (lf 8560027925209495666714) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 1026904286984699928) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1080990361923141660) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 105557948629003) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 1026919677798449204) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 96766150443016) (lf 15101272217) (lf 15101272217)) (lf 2089087)) (node (node (lf 14966579351) (lf 7084360455804573614104) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 105557948629050) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 882782498147827724) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 864774696171208728) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 1080980466318344250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 93468420816916) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1400971) (lf 3457383) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 125351036928028) (lf 15637815461) (lf 15637815461)) (node (lf 130305886871693) (lf 8855392030659290234956) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040878251) (lf 118757993938976) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 123151744991239) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 8265006130714777223212) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9003002018649834406036) (lf 16443293766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 130854635290686) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394313) (lf 131950455947336) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 8412724202890844700724) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 7969885227341442498568) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8265060162915189489688) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1035933474257174592) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 87970996813846) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 123151745351708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 104464611000356) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 1116987274916986924) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 16577716423) (lf 134705744511056) (lf 16577716423) (lf 16577716423)) (node (lf 8121147495) (lf 15570108496) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 1117015860944044039) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 1026920777309962294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 7453160222693544607756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 864785690750451740) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333810761) (lf 954875276826345544) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805189808295) (lf 882787995705966614) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 9060286475) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 1035944469373550620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 1103492968507588616) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 111061815083046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256632915856606773254) (lf 105562444922938) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 1080962874132086836) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 675614716265152520) (lf 66526426865689) (lf 66526426865689)) (node (lf 1693419988264484952) (lf 8560199085085080240196) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596059) (lf 1026904284635299864) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 93467883945996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277079))) (node (node (node (lf 9739988966106397196292) (lf 3244383) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1026919677798285340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 1035947767908483144) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404901) (lf 10335420442) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 1143997877296545816) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 810742494819418156) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 16442933274) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 127554758180906) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945346057) (lf 1116998270033264704) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 1144013269854912564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930329) (lf 111059801817096) (lf 136904298930329) (lf 136904298930329)) (lf 1720444884563509310)) (node (node (lf 53328528793625) (lf 8264952076524132401176) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042021443) (lf 1026926274868150330) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958095008) (lf 82473304375316) (lf 123709958095008) (lf 123709958095008)) (lf 3227941))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 53328528744465) (lf 9371756720948718764056) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021381) (lf 119852807815226) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 7231817312605183361044) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731907717) (lf 3440993) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 100059450884124) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1080987063388209224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 1044919782925271066) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 100064886702108) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 8264952087519248678956) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 16443015204) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 108863462883376) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573015638421454868) (lf 116557292929096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 32439015923739) (lf 8855355988668131672116) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 130851011411976) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140204243271870))) (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 8855301930079440338968) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172895966150788) (lf 1080989262411497530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 118757188632596) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044931881714614408) (lf 105557948629020) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062962225558880396) (lf 8412724220483030745172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130857723052202) (lf 8560145022098342395936) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 29139004497941) (lf 125351036682251) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 1008900880974020652) (lf 11879686289) (lf 11879686289)) (node (lf 14564352199) (lf 16443572328) (lf 14564352199) (lf 14564352199)) (node (lf 2023603) (lf 127556503011396) (lf 2023603) (lf 2023603))) (node (node (lf 972865490711117960) (lf 1026932874287022156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216705591) (lf 8855464075059188760628) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1044909887320621064) (lf 15101305045) (lf 15101305045)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8855392002071987912728) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 9150539929242110165056) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 8560036930209727168534) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 139646433034268) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574799) (lf 8560145024297365651492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087250813074) (lf 98965375221812) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 999917878626533526) (lf 7231754255613330292744) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17114800375) (lf 7305793463174249873470) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019320927797406) (lf 8265006136212335362102) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423)) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 1026915279751708700) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1080976068271767624) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8560262110191096102934) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 83572212318232) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1026943867054456860) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 134699570298892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 130853024677926) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 123154631229498) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578646) (lf 8486367063997741006900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210304249880) (lf 7231844327605877866504) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 136905708437720) (lf 8560289157077627813956) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829783) (lf 6641602569237720039448) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9371954895824997842998) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 107761535320076) (lf 53332287299617) (lf 53332287299617)) (lf 3195163)))) (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 87046201075363972919820304) (lf 9371765728147973521432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115943860034904068) (lf 131948912115770) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892579) (lf 7010483405318030360596) (lf 1892579) (lf 1892579))) (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 1080963973643681820) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104460) (lf 1080989262411497544) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1117024664621465828) (lf 91270202834976) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10134659219) (lf 105562444922908) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 1103509463463952426) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132506990739632) (lf 7969849220534656024624) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119307280507029) (lf 123151745351687) (lf 119307280507029) (lf 119307280507029)) (node (lf 483357) (lf 8412670159695316156468) (lf 483357) (lf 483357)) (node (lf 121510733373595) (lf 7969849198544423469064) (lf 121510733373595) (lf 121510733373595)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 954846689523990552) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1117024657037197370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 882786896194338836) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 1026926274868150300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 8560262115688654241824) (lf 1941733) (lf 1941733))) (node (node (lf 83417800140907063963435012) (lf 94567328596012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460881) (lf 1116987273641525292) (lf 12953460881) (lf 12953460881)) (node (lf 14967054487) (lf 134703328395332) (lf 14967054487) (lf 14967054487)) (node (lf 1108019663920054450) (lf 118760544075846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85231410240267290920763402) (lf 1008926172358901850) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 9150620987438333214772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 81373255860236) (lf 1826911) (lf 1826911)) (lf 3260681))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8486511163792654336024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 10066984982) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 1026932871938015260) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1103458883646619656) (lf 16040845519) (lf 16040845519)) (node (lf 13503584177088541343790) (lf 8560289139485441769508) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1237015) (lf 1026919680415924276) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 864790088797077556) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568218308758) (lf 7231790284410349322248) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114783975) (lf 891817185193279550) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 810731499300290584) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 954863182198407222) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 7010483400919983849484) (lf 14967070927) (lf 14967070927)) (lf 3195157))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 98959939239964) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 1008922871206674504) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 7305631313796454940698) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473609) (lf 954846693215076376) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1144037459110920220) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1103500665894404116) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452495) (lf 972868784883367974) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 139647305891898) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 954862082686779444) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 90169080578056) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 8191327255104513048646) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 9150359763266782461976) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 9371972910223507357750) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 118756651761676) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326235)))) (node (node (node (node (lf 286739) (lf 3260721) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 1008889885857628184) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 981896874993221690) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859747) (lf 90169885884436) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 3506533) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 116553870163996) (lf 15637815463) (lf 15637815463)) (node (lf 130305886871749) (lf 1117024657037197384) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906660555) (lf 108862389141536) (lf 15906660555) (lf 15906660555))) (node (node (lf 10403111059) (lf 116553869918219) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 1035922479140782124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 1103509463866605616) (lf 119311307415701) (lf 119311307415701)) (node (lf 811059) (lf 12751339582) (lf 811059) (lf 811059))) (node (node (lf 88520954912905) (lf 125353386082376) (lf 88520954912905) (lf 88520954912905)) (node (lf 434221) (lf 9371900851529957670964) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 7969876220142187741192) (lf 999920078253867210) (lf 999920078253867210)) (lf 3252619))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1116976278525247512) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 981890277923422272) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 1044916484390387732) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745452195) (lf 112155286896668) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 96768029491236) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108257235091) (lf 1026915282369413164) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 1103509465343000646) (lf 14967005383) (lf 14967005383)) (node (lf 2007221) (lf 13556645962) (lf 2007221) (lf 2007221))) (node (node (lf 981871590588432522) (lf 1035951068658057312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117039) (lf 100060390441014) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357932669026382) (lf 7453151215494289850380) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9372062965723380514840) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745221) (lf 9371981922920320254016) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 7969849206241004863510) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 83571943604235) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 981901273039798300) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 16442785800) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 104464745218086) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256524826167014998022) (lf 100064618414134) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134152566751380) (lf 981883680853540916) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287332377) (lf 82472499068936) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 891820483728162884) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 83567715778584) (lf 6375612447) (lf 6375612447)) (node (lf 12953567392) (lf 1116992771199664182) (lf 12953567392) (lf 12953567392)) (node (lf 140202699612319) (lf 7969732107153134878732) (lf 140202699612319) (lf 140202699612319)) (lf 3162391))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 954862082686615580) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758980291) (lf 1144030862041055304) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 91269800181786) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219409) (lf 1035911486239457304) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1144040757645852700) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 134700241387542) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 108863060230186) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346069) (lf 105562444988480) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161174) (lf 1035926877187407924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 104462731952136) (lf 16711884953) (lf 16711884953)) (lf 69826438225983)) (node (node (lf 14966841503) (lf 810731500642664472) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 918839882200645690) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 8560172032700990390284) (lf 123709890961569) (lf 123709890961569)) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 7822284261949826400280) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276964839618) (lf 1117009263874179130) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339044) (lf 104463537258516) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 15637717129) (lf 126450682773532) (lf 15637717129) (lf 15637717129)) (node (lf 121509793800333) (lf 8412724216084984234060) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040681643) (lf 122056528871456) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 123154362794012) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8412580083304722071596) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 16443326538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007251) (lf 108864805060676) (lf 2007251) (lf 2007251))) (node (node (lf 720660063086346376) (lf 131950724382792) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244535) (lf 8486511179185817124916) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 8560181037701221892104) (lf 999919527894007962) (lf 999919527894007962)) (lf 3449251))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8855355973274968883224) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 1080969471201968192) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780423) (lf 7010483406417541988374) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 125351037042716) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 108862657576996) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136316053) (lf 819754097556504628) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405331) (lf 9150666019036560490540) (lf 3691405331) (lf 3691405331)) (node (lf 14966907031) (lf 134706147213392) (lf 14966907031) (lf 14966907031)) (node (lf 8121147447) (lf 15972810832) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 1080963973643714614) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321435) (lf 675616915288408076) (lf 15101321435) (lf 15101321435)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 94562832187420) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 981896874993221704) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 8560172038198548529174) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 112159246352395) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 1080980466318344220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 134699301863432) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 11140726822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834835) (lf 9060286522) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 1116991671687921716) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 8559964864919107715080) (lf 66526963769417) (lf 66526963769417)) (node (lf 206716307161192) (lf 972885277557784644) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112407) (lf 1035911484024258584) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8855392018564662329398) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7969759128750899150860) (lf 1843297) (lf 1843297)) (lf 3326231))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 1035926877187244060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 1080983764853276744) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 118757591285786) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715081) (lf 94567328481308) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7084360466799689891884) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 1103489671180615706) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138960) (lf 8560172049193664806954) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143619751945) (lf 1144019866924613643) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341787) (lf 7822338320538517733428) (lf 4228341787) (lf 4228341787)) (node (lf 1117015867454554264) (lf 9127460872) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 1720444884026638398)) (node (node (lf 53330676293663) (lf 8412526029114077249560) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 1080969471201902650) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062240) (lf 7231799298206673846292) (lf 123709958062240) (lf 123709958062240)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 819738698957897752) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926090784102505085681668) (lf 123151745351738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 7305604288900155785236) (lf 1876195) (lf 1876195))) (node (node (lf 10268778629) (lf 3490145) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 100060390408220) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1117015860944044104) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 8560262112390119358490) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812111379) (lf 3892543495) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8412526040109193527340) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 134701180911652) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587504) (lf 11811815472) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573015638421454856) (lf 116557561364552) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 532539) (lf 9371864822732938641460) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 7231979435594699227144) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 140204243140798))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 9150449835259330035736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276964839556) (lf 1117018059967332410) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307766132901) (lf 122055723565076) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017453136398098442) (lf 3457393) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127554490237064) (lf 918839882200645660) (lf 127554490237064) (lf 127554490237064)) (node (lf 1062970472097464460) (lf 8486511196778003169364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 129757540335786) (lf 882793493264105504) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46731190542357) (lf 136348770959388) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 1026915279751938092) (lf 16174686381) (lf 16174686381)) (node (lf 14564352151) (lf 16443621486) (lf 14564352151) (lf 14564352151)) (node (lf 1859795) (lf 130855037943876) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 9150611980239078457396) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 8191327221019652587528) (lf 15101305037) (lf 15101305037)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 9150539907251877609496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 9371900858127027437632) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777123) (lf 104463671476246) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 954875276826345500) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150666049822886068324) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574767) (lf 7969885242734605287460) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 954862086377865268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621060246) (lf 7453115184498247565320) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16712130791) (lf 882809985938522174) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214830101) (lf 1117024658043895920) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 8412580088802280210486) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 7453178237092054122508) (lf 17114603743) (lf 17114603743)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 1035922479140667420) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 1117004865827602504) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243941) (lf 87971265249306) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 83571943997464) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1035951066443415580) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 1103500665357533196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911023) (lf 7969849215037097885734) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 125353654517818) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987383320) (lf 7305631303900850290696) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521933528) (lf 8781695121958818873412) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12819112095) (lf 7084324427007554584600) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 108861046964236) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244315)))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 864774695634288664) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 136347495497786) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7231844334202947633172) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 105557411708956) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 1117018059967332424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040960227) (lf 747685504442744864) (lf 16040960227) (lf 16040960227))) (node (node (lf 10403094675) (lf 9060286492) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 864785690750566444) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 16443113520) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 1044931877553176624) (lf 974947) (lf 974947))) (node (node (lf 88520954929289) (lf 123154362794056) (lf 88520954929289) (lf 88520954929289)) (node (lf 532533) (lf 8486457135990288580660) (lf 532533) (lf 532533)) (node (lf 122610245066955) (lf 7305793433487435923464) (lf 122610245066955) (lf 122610245066955)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1008889885857742872) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1144050653250650170) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9003056068993060733092) (lf 8560172037099036901396) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 774698310208405636) (lf 3391859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994466657705893576714) (lf 1035933474257109020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8855464092651374805076) (lf 5436465227) (lf 5436465227)) (node (lf 1941709) (lf 91270471270436) (lf 1941709) (lf 1941709))) (node (node (lf 83418980732527781374738436) (lf 94567060275244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174817457) (lf 1144008871808401452) (lf 16174817457) (lf 16174817457)) (node (lf 16577667271) (lf 1103500669115629636) (lf 16577667271) (lf 16577667271)) (node (lf 2040053) (lf 122059079008326) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 9371981916323250487348) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 7010429357724455305228) (lf 69825498701915) (lf 69825498701915)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8855446045267516456984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 9371954901322555981888) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 118757322850326) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 3441023) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 1080976068271767580) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1103472077786349576) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332299202606) (lf 8781695104366632828964) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 30238247673875) (lf 1116991672963498036) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 98960878813236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 7969885257028256448574) (lf 2089207) (lf 2089207))) (node (node (lf 2214846491) (lf 819738698689249304) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 981884780365283382) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587355) (lf 7231844329804901122060) (lf 17114587355) (lf 17114587355)) (lf 3227925))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 864790088797028380) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 1026937269984591944) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243913) (lf 720660608143589402) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957257) (lf 981868290979348504) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1080989262411497500) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 1103509461987557396) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452463) (lf 8560262118987189125158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 105557948628999) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 981883680853655604) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368537) (lf 91268592222216) (lf 14564368537) (lf 14564368537)) (node (lf 1941725) (lf 8560262136579375169606) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 6715425574329711493144) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 9371981917422762115126) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 127552744914956) (lf 123710025212121) (lf 123710025212121)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 1116976278525132824) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1117004865827602490) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 91269397528596) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3359079) (lf 1155211) (lf 1155211)) (node (lf 15637733513) (lf 119852807700508) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 1144050653250650184) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906463915) (lf 111061412429856) (lf 15906463915) (lf 15906463915))) (node (node (lf 12013723795) (lf 116557561364508) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 1116987273641410604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 16443228222) (lf 121510330671253) (lf 121510330671253)) (node (lf 1666396739890462770) (lf 118760007204926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307817394325) (lf 125353654517832) (lf 119307817394325) (lf 119307817394325)) (node (lf 434205) (lf 8265123228703135580212) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 8560172030501967134728) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260675))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1143997876692123672) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 1008911876090298432) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 5903651740395191353366) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 783720904639398026) (lf 116553870278684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 7969786163542802956324) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283283) (lf 1035922481624170540) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 14967005335) (lf 1103509465611436106) (lf 14967005335) (lf 14967005335)) (node (lf 2023543) (lf 14496235600) (lf 2023543) (lf 2023543))) (node (node (lf 119857371897994) (lf 1080987063388209159) (lf 119857371897994) (lf 119857371897994)) (node (lf 140200686117023) (lf 954863182198292534) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913153249393756454942) (lf 666609716033650700) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 810742494416699420) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 9150666030031676768320) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 7305793441184017317910) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 100064618266635) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 1008922871206674460) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1103489669972656136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 107763280150566) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256632912558071889926) (lf 1008906381149601846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098977826827436180) (lf 1008905279020417076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 7231799291609604079624) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023607) (lf 7969885260326791331908) (lf 2023607) (lf 2023607))) (node (node (lf 2080595991) (lf 954846689523630104) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 1144014369366540342) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114587343) (lf 91268860657676) (lf 17114587343) (lf 17114587343)) (lf 3211543))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 981883680853491740) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 1008926169741606984) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 104463939911706) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940489) (lf 1080947482513244184) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1117024657037197340) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1103500666028621846) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 11409162282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619768329) (lf 1008911878707740736) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 1080962874132201524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622493337) (lf 107761266884616) (lf 123709622493337) (lf 123709622493337)) (lf 1720444884563640414)) (node (node (lf 8191210140627843104918) (lf 7527082313574408159256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 954868679756480570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095064) (lf 1044912086343876620) (lf 123709958095064) (lf 123709958095064)) (lf 3326241)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 8265006119719660945432) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284410613892) (lf 1144030862041055290) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648727093284) (lf 107762072190996) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 15637815433) (lf 131948912001052) (lf 15637815433) (lf 15637815433)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 15235375275) (lf 127554087092256) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 123151744991243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 918828887084433452) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 2007120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 111063828348996) (lf 2007219) (lf 2007219))) (node (node (lf 972865490711134356) (lf 136348502523976) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956091) (lf 9150593965840568942644) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 909801896888844296) (lf 15101305051) (lf 15101305051)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 8265096191712208519192) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1116998268757803072) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 7231844335302459260950) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 126450682888220) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 9150666047623862812768) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 11006509092) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 98959939239947) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 9372062976718496792620) (lf 12282405043) (lf 12282405043)) (node (lf 16577716375) (lf 1103509466953613406) (lf 16577716375) (lf 16577716375)) (node (lf 8523800679) (lf 127557845188696) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 1144037459715145824) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656606) (lf 1116992771199549494) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195727) (lf 84671790792716) (lf 123710025195727) (lf 123710025195727)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 918828887084204060) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1008918473160097864) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 891795194960723990) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 123154362793995) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 1117009263874179100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843385361) (lf 1103509461182251016) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 118758396592166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 9328721978) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 1144013269854797876) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 84671522357256) (lf 53332287234073) (lf 53332287234073)) (node (lf 206716307161176) (lf 999906875724660804) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596055) (lf 1080947480969052184) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 96766418878476) (lf 53332690018385) (lf 53332690018385)) (lf 3424537))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 1080962874132037660) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 1117012562409111624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257893) (lf 127553684439066) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456905) (lf 98959536390151) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 810742495758942252) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1103509462390210586) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792662138928) (lf 7969885246033140170794) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48930482233365) (lf 1144019867797536832) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959840795) (lf 8043699249423435006004) (lf 3959840795) (lf 3959840795)) (node (lf 1794139) (lf 118756383326216) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 35736342732825) (lf 8486313005409049673752) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 1116998268757737530) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709823844512) (lf 7305586274501646270484) (lf 123709823844512) (lf 123709823844512)) (lf 3211559))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 7084369463003828371480) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681079912863791333380) (lf 125351037042746) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 693635711844433940) (lf 15369789635) (lf 15369789635))) (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 127005875298467) (lf 954863182198259740) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1144037459110920264) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 90170691190816) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812127763) (lf 3892543499) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 9150395803058917769260) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 1103500666968145956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507124990128) (lf 118759067680816) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88520954929301) (lf 119855827861576) (lf 88520954929301) (lf 88520954929301)) (node (lf 483381) (lf 8043735278220454035508) (lf 483381) (lf 483381)) (node (lf 122610379350219) (lf 7305766411889671651336) (lf 122610379350219) (lf 122610379350219)) (lf 140203706269886))) (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 9371810764144247308312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 1144039658134208570) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 127553281785876) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 127555161342088) (lf 954868679756480540) (lf 127555161342088) (lf 127555161342088)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857051963562) (lf 8560172043696106668064) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46732801155093) (lf 139647305891868) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 1035922479140896812) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967054535) (lf 1103509464806129726) (lf 14967054535) (lf 14967054535)) (node (lf 1859763) (lf 111063962566726) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 1008922873824018516) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705567) (lf 9371972909123995729972) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 8560262102494514708488) (lf 14832804045) (lf 14832804045)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 8486511185782886891584) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643271) (lf 107762206408726) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 981896874993221660) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 9372063007504822370404) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 1044925280483409956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 981883684142137396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 819754100241744018) (lf 9150404814656219037748) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108004269683425430) (lf 630578719991365640) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2040055) (lf 7969876249829001691198) (lf 2040055) (lf 2040055))) (node (node (lf 2214830093) (lf 1117024658312331376) (lf 2214830093) (lf 2214830093)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 693631313797922828) (lf 15101321375) (lf 15101321375)) (lf 3326223))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 1080958476085461020) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1144026463994478664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 7010483408616565243930) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 918817895927611416) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1080987063388209180) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 16442884116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 7969876236634862157862) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159251) (lf 131950724382778) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 9150449850652492824628) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297449857048) (lf 720650712538939400) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905574121688) (lf 972886377069412422) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14966595743) (lf 7822194189957278826520) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8855464076158700388406) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 111060070252556) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 87046201075363972785569808) (lf 83567716024344) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311491) (lf 139646433034298) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7305631310497920057364) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3424613) (lf 221195) (lf 221195)) (node (lf 15637733541) (lf 4832313372) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920055308) (lf 1080990361923141704) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040960203) (lf 104464342564896) (lf 16040960203) (lf 16040960203))) (node (node (lf 12013707411) (lf 9328721948) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 94562832302124) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237829) (lf 134701986218032) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 107764890763326) (lf 974931) (lf 974931))) (node (node (lf 119307817394327) (lf 123151745351691) (lf 119307817394327) (lf 119307817394327)) (node (lf 532525) (lf 8855392017465150701620) (lf 532525) (lf 532525)) (node (lf 122610245066907) (lf 7453367386077380771848) (lf 122610245066907) (lf 122610245066907)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1026904284635660312) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 918839882200711232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 909808493958610964) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918813498284261508) (lf 3424627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745468587) (lf 1080969471201902620) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 1941677) (lf 93469494558756) (lf 1941677) (lf 1941677))) (node (node (lf 83418980840614172431630340) (lf 94567328710700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607889) (lf 8265096202707324796972) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564253847) (lf 1103509465208782916) (lf 14564253847) (lf 14564253847)) (node (lf 2007269) (lf 127556637229126) (lf 2007269) (lf 2007269))) (node (node (lf 120407194820755) (lf 1026943867054456839) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 9150666023434607001652) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701903) (lf 7231790286609372577804) (lf 69825498701903) (lf 69825498701903)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 9371972915721065496640) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 122055857782806) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 3473791) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 1117004865827602460) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1103473177297993736) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584176538181550126) (lf 93469628776486) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 30238650343447) (lf 100064886734902) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 918833285130829876) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 666607517010395144) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783927) (lf 7969903271426765963326) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214846487) (lf 83566776254488) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 1008906378532159542) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070879) (lf 7305631306099873546252) (lf 14967070879) (lf 14967070879)) (lf 3277077))) (node (node (node (lf 1122439) (lf 3342681) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 98960878764060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1080980466318344264) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 8560009910810986151962) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288604689) (lf 1008889888475185176) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1117018059967332380) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 16442900502) (lf 1745107) (lf 1745107)) (node (lf 9372026984762097385646) (lf 96768432144426) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619768341) (lf 105562176553024) (lf 18143619768341) (lf 18143619768341)) (node (lf 855784546461073558) (lf 1008905279020531764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 7969741112153366380552) (lf 16711950553) (lf 16711950553)) (node (lf 16376496348) (lf 1044953867785797712) (lf 16376496348) (lf 16376496348))) (node (node (lf 12819095703) (lf 810731499703140376) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9372062982216054931510) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 8560145011103226118156) (lf 123710025212065) (lf 123710025212065)) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 106113677861009) (lf 1143997876692008984) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311429) (lf 1008922871206674490) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 7969741118750436147220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3424615) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 123151745237020) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849485) (lf 8265096220299510841420) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040878283) (lf 10738073632) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 119856096296988) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 1144008871808286764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406084) (lf 16443277380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023669) (lf 127556100358206) (lf 2023669) (lf 2023669))) (node (node (lf 119307280490633) (lf 126452897726536) (lf 119307280490633) (lf 119307280490633)) (node (lf 368669) (lf 8412697181293080428596) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 891787498379329544) (lf 999920078253801626) (lf 999920078253801626)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 7822338305145354944536) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1026926274868215872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 7010456384819777716246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 119852807815196) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 8560081973902582349860) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190661) (lf 1080958477897957420) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 14161600663) (lf 134704670638160) (lf 14161600663) (lf 14161600663)) (node (lf 8523817079) (lf 14898937936) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857170497674) (lf 1080987064931844192) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200551833759) (lf 1008906378532044854) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664121374) (lf 7231799293808627335180) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260685))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 94561892663324) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259970569) (lf 9372062987713613070400) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 7453367393773962166294) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 9328607239) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1026937269984591900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1103490769484300296) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 108862791794726) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256632915856673923078) (lf 1144014370239397942) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 134152566636692) (lf 1026919677798334516) (lf 134152566636692) (lf 134152566636692)) (node (lf 48933972287513) (lf 7305586267904576503816) (lf 48933972287513) (lf 48933972287513)) (node (lf 2039929) (lf 8560181070686570725444) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 1008889885857382424) (lf 4228112411) (lf 4228112411)) (node (lf 12953452704) (lf 8265096208204882935862) (lf 12953452704) (lf 12953452704)) (node (lf 17114587295) (lf 7969741114352389636108) (lf 17114587295) (lf 17114587295)) (lf 3227927))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 1008905279020367900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 1026940568519524424) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642313) (lf 108861986488346) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 1116976279532273688) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1144046255204073500) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 1103509462121775126) (lf 1794259) (lf 1794259)) (node (lf 62129856716849) (lf 118758665027626) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48930482233367) (lf 1026926277485690944) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 1116991671688036404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762026649) (lf 108860778528776) (lf 136903762026649) (lf 136903762026649)) (lf 1720444884563640382)) (node (node (lf 1318945) (lf 7822230218754297856024) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1008911876090232890) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 8560262104693537964044) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 8412580072309605793816) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1026932878448541828) (lf 1117015860944044090) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425541) (lf 108861583835156) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 136347495383068) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062970472097464516) (lf 8855464088253328293964) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130857723248842) (lf 7969849211738563002400) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1220629) (lf 123154631229468) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 954857684640268332) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834291348) (lf 16443441240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 13153992772) (lf 2023651) (lf 2023651))) (node (node (lf 972861642219094152) (lf 136348770959432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211759) (lf 9371954894725486215220) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853205) (lf 8560199052099731406856) (lf 14832853205) (lf 14832853205)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 8412670144302153367576) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1144019866924679232) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 8560027923010472411158) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 131948912115740) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 118758262374436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810731505810817156) (lf 98965375107124) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 819754092120686644) (lf 12148170915) (lf 12148170915)) (node (lf 16577519767) (lf 1103512766159634536) (lf 16577519767) (lf 16577519767)) (node (lf 8523800631) (lf 130856380121176) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 1080989263955099748) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287591070) (lf 864791188845625398) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862875) (lf 7010456379322219577356) (lf 140202833862875) (lf 140202833862875)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 954857684640038940) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 1026932871938015304) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076843046387410583718) (lf 7969885235038023893014) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 83572212072472) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 1144030862041055260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 1103512759717183496) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 122056931524646) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985504407) (lf 116557561364538) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 864790089333997620) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 8559982879317617229832) (lf 66526963769369) (lf 66526963769369)) (node (lf 206716307046488) (lf 1044942872669454404) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375858207) (lf 1116976278524887064) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9371900852629469298742) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 1116991671687872540) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1026943867054456904) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 8560145018799807512602) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879587985) (lf 98959536390155) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 7527082324569524437036) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 16442982432) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792259289136) (lf 1044928579018293290) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48929945329673) (lf 112159246352456) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959775259) (lf 8265060178308352278580) (lf 3959775259) (lf 3959775259)) (node (lf 52232909840411) (lf 122054918258696) (lf 52232909840411) (lf 52232909840411)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 112155286896698) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 84672327663636) (lf 1859683) (lf 1859683)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p32469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac3eb50c58d521c2a861c6bb05b1430617380ef078e0c4285fc6bb093d4006027806f200142f6313841ea177079c2f88220a01b1764410c4f70b311ffe35782da87570bc403581d7075640343ff88b3104142e63d887e191861f8285bc08d01ca0b14022809ea16b00cc00f8420a167078c06e50b182c2151a857d04904f301ac13c50ad87122a32044c06f01111f0e03790ac817f1f0c05f50ad8ae20222846c019211a1ed2855c31d01b91f3e44d87cea1531114853c6f709c542962f88546a12320cc3d2479980ce024c3cc9090a1470bac80650a1906a21164628844a13f026417b80dca13b03fc110509b80e60be406e509988a21382040c081212f4104106509584960e3418850938076028a848c4ad00ce0f7c222842aa11f213c27147c78f8e02fa846c8b30f211ef605f87bd11861e9403e508b8a26062c2bd508980ce05d40a94f918bc23e42843c7a910a542163de80bea01f403c13c48ad918e22b438a507d80ce41f21d5c3810755420e3d48810a10303a483fc067010141f601f8078a0f7019c020845700f541e61e38316a0ef1784273507580ce05d40ab5023817e408c1065073a07e1f92815c019017e40ac3c7480b90f6202a411c1d7011e208a417c8b3105d20f6412883c90470eac0d5882310f61fa281cd039017d1efe3df80bea05b0e0405f902d03553e4605f84e71f221ef2838c2fd0e0541be8208206a0db019c070809f00f641ae3d487b485570e04155506981220aaa833c859104a1eea832c80b10f61ee2827c09501f20b4482748279172209a3cbc79710b1418e2a5818f0a813fde27585591fed418639b875a90e7231c43948b9917622e23e2c7c5017d2176463885ca0bf0a2c1b8505d83d60f0a7c3c6671f0d416e1eb905981ee40da464c8cb11923fba82bc4cb0bb11fee07a87faa00b03140659004a0ab03ec10f480591862012829c8b30ffd41063f887a991661ea23ebc06b20a51e4e03487928f8303641e14793817e1f043c987d702b1201e40390410625414e01e80788f6723143d95009a0120c4a828cf771115405638a90151115413e02c80aca08f02440358231208e0ab43fe904d918a201a81cc7bd11861ec2401c0e5058a0c4a3fdc095009e02b23ccc83d0f2f02fc3cc87c68f1b1fec401878d0f2e1e9441d9038a0971f0405f5039a07201f241bc8b3106d4126401887b1075411e11882789f7701447dd5045813e0c44821c7b320832314407503da07a02fa81dd03b017d40fe45987d6a07b1f5c45987c0a0771f0c7db8150902b1e5c40a5039801210aa81bc09520091f4e46187d2a04301a4810503580d200fc074817500f2401e05f90070f491f9e44d87e6a03340643fd503383aa0542818c8c30ff51f8e46287e29067230c419502f817e1f043c98837085140b63f1902b918a1efa814c3cd077d409e3f68208a04b03bc10380bf2047401c3f641b5812e06d2810c107203f02fc3e087930fae054a80ec10b02d51f663ec889b1001406e3e9901991861e9280bc20702561fbc3e5c8c50f95405646588aaa02703bc8055011809e0634044500f900602fc3cb87c48373025c0dc500d846209da0dcc1130371402e1889009817e2034803c8c30f79401602b80aca0070314467c0c70785229646786fd0f3b1e74452500181ea02227bcc7370eee3de43ac4fff84c60d427fec09703713df62a28547098e09b21dec7371ef90eee1de80d707753fee36c87829fab1d540b1834306e5207e2ad84d90cee3f523d0c7a1103d1d8e398856b0ec508f611e823f0e553fe613883609fef141c3cfc8630eba1e7c45f47a39fc61e8c4644ff5810e06827f9c1ff0bd13fc60b183749fdf1cdc3bc4817918e205a7f6c7331fd91e8e3d188b50eb93fb619e83529fd71d247f04fe98e5a1a243b04fe78e6e1d727f2c239006d3f8e39f87789037232c40d4fe18e5a1d8a457c8af0e29217e45d885e9fbf1d0c3c14fdd90b621c646588709fb721c446588b48f371e6c40e836290eb160c38a8875117622ba7ecc30105693f5e35685a108ea127a7eac7591fa717947e8c8b91176220a7e7c01f006610727e5c5a31f953f362d28fcb844608840f283d09f1b0fac7c643518e660d427e4c1871f8f042c09f4fc58c8e1caa7e1cfc31b42110c6cc4fc39f7e368c2238d969f83032406c82209f7f11642208d9a9f7b01d43a884369f7701bc07d819301113ee641c8fb791361f627dac07509823ece21b86470c9a1caa7d8c0cf01aa00da11cc23704721caa2a1c7510a8601d426084369f5f03ec0f1818d043d3eb6381870b05fa3eae26580dc9f5316942524fa78e3e1c942a24fa58e8a1d927d1c4ad09c93e8607d81e3031a08827cfc0fb00de06640444f9d832a15ea43bc8c310ed3e6e0c3822982160502111c229018a088a7ccc6bb0edd1d9e39687669f2f1cb43a187629f2b13847c9c8331f23230c4274f8f85fa1bba7c6c09b098211f22a4c5490e42150a136c07507c610da12cc4f909f61ca438d835104da096401b4f8b8e76157c3ae4f8984760ad27c3c75b0c363e1645b888d918e22327c1c5a50edd3e063948721050a0dd27bfc6571ee13df63ad8f7b8eee3de645a8f77919623220d9c11b03653dd639d875c97f72fec1c2839115392fee557838b17f53dce27984f5006d3dc611d82ff0511327626a84d91939) (ReplayFast.packedGroup 6 0x50e0a4801f0285477e1cc83d2a3bb13c428b51db8d521dba8ecc3eb086d1096358870a8837106c0118424a3af016c24a91d587ca10728e9c7270c5d47463a38fe0a39f16b42f451cd8b3e13c428c51cb90ba223430c87110a094726397876ea38f13c428e51c5882614728e1c16323831d542a551bf8eaa0dca8dec32d0e0946ee277851aa373098c1ab51b789de14628dac4130c5d46ce3aa816306e546c6399876ea35f181434f51ad8b4211d42c951ab910217928d4c75502c615b42a251a78e664696357876ea3470cb41eb51a186020efa865c72f2195467e440888310ba22e4283870f0eb9467610285eaa337182430380368dbf1b7c06e51998ad217d28cbc7190d4146561938706a327024c046848aa3230c841e8448b89ae122a8c7c4eb0b094176180905ca31b024c25c8842a317025407b80dca31316842cc518780b602ba8c2c7b31069460e2159181a12201f28bfc7d30f6145f6305869ea2f7424403d5179809e02ba8bbc5cb09ee164a8bac1e9022606c28b9c09f0fde08228b8c119036105460ed835d02a145be27b859d0b76164a8b6c16b0a56068a8b5c10d22d307840d8516781ce011c24380a2a2371aac88d5165836206d408d8592a2c70ae41178806a2c3078c1e682269f5f44e47d750c78c26431a32ac6510caa1caa8afc0ff20b2015c16982d1015e44a48aec5a721471cc43b743ed87de0fb4395502d81220bb481647d986ba040c85187d902a1456e836841ca2b317142fa51578dba1e028aac33d06a1454e2588842a2a303e481b514f80e207bc06e514d8e9a17143c2514b80761144243807b229341ac050514783e205aa8a2c6ad0d49450e3738780a04f1f4c81351418c0a18a289fc6a9227b1b4c351513b830e087a89cc3210ff542ce03890b2a26f038401d8078a26b0bbc825513383e60ee2898c6b30edd44be1c081d7035544b60f98faaa25703f40445129828205240878350a24f1bbc30586a4a24b178c270512387b610a2890c6d501b9447e31884368fdf1ecc3f7511da0da1082837c03b037a41ba887c4cb221d0db61b683670e553eae1848faaa23718143525119813e04ac88bc7cd0f694456305865ea2271aa43525111a0820822887c77f21ed41e61609078a1f743ec095510d890e0282885c47f083944262d38518a20f1e943e990d8a20b178c104510382a63edc00c510187c6107287fc009085143f6396876ea1f71f4c3e450f99086409a847c843211d43de18486eea1eb140c096507382a641cc0d646cb90f61b2a871d0e3077143ce15b80b0a1d343a483f42d585aa1dba878d019214543be3d4807ca1db1324136504581d6116c82250eb856e02b2874c7a50fa6054a873c627054d43960298088a1c70c243c050e187b610aa86fc74d0f01437635782d8a1b7042c0b550d983aa041c0a950d789920372403c2e3100e0ab286ac84f09c1434e356876ea1a31dfc18483c0a19f00c408a835304dd42a63138420a1331ea483f50938f5201e2844c627210b0f8c2105079808a08bc04f9065055941de81f8152a037406c03c506d87d20f9c395504783b2210a822c6f70966138a81ac74d0b8a1e027dfc2e51003039402282c51f7d05664008fb702b10dde3aa837086df0dbc3918376a01f41242154fc383b24082040c06701013efe04690449f6b01ac8074fb380ea3eca465c0510111231e07990a88f3312d43cc478d80da1e32462c1cf2069150e2a1854491870fac7da42ab81220aaa45dc0ed213122ce258907691630b9c83c48af811a41b2455c6631f85229e0e79088913b0234849489b85d6411a44cc45b1f7d01f6033807c80f3019c03c407f80ce01fa03dc06700f506ae04781aa84ef01ac13b40a3811a028a156c091055906b604781ac885701b4215409f811a027a234c09308d110a60368428885f01b4217442d80da10b213dc06b04f50566034815882a701a40a9415580d205520abc06902ad0546034815088cf024c23340a1811a0282052c08d014911ae049846a912f22ec457488f9176225a40ec8bb10391f7645d87dc910f22ec447484b918e212a3c8c8b30f2121ae459886a8ff322cc3fc47cd91661f32421c8c321091e2e461878a9053230c4214819905220623efc8290fbd2216443888490c7221c4314895914e2262420c8a71081224645388908f2b232c3ca487d91962252412c82510f921be412886e90b3209442c4831904a20c243dc87b113921b644d886c8fe7226c3f9478f918a1e3a416c8c510591fde46287f68e2b22c438a479591561c5200cc79500311e463c880188f1f1e3c00c478b8f160062837c0e900ce41ba851c06b214540ce083806920651d8e3a387629fb302647ec4fa58e5a3e9223ec09b08f902d604a80b481630254058462b8e5e18aa1aac73306a93dfe0398f7e851301cc14442b581320ad27c4c0991f1114663988518886f01d421b416b80e205aa057c095015d02b604a80ac8167025405946298e5e18a2316c72f0c5918be397862e8a3f1cc428f451b8e62146a28bc7310a2d1476398851c86a71ccc1a943578e660d5a3b0c72d0ec11d9639687648367025c0d941b1812e06c20dbc097036d433602a8f9e9ee301cc7b850cb8d6e1dba808c0f700e24042864c181041141be8378078a03b078c0388187203902062f1845b0101431e30880368faf)) (q (ReplayFast.packedGroup 6 0x2b28bbc05f083d11b62d0846d22ed41ce0ea8107037605bc8394bbb8e7617149478bbb17f54a4634b872a977749e45dd528fa29a1cec1c58a8b07622fea946c7331f314a2e10e85f8a51317148cc5287843a0f4a942d285250e27640938ad6a50f048c0948a3ea50b27ec53c812517154a0e45b888d0c3121d619c81a910e94a0636c927f8e961e0293ec4ef24f71d5439547138e260d3293cc74f07621e1293bc4f70b2647642a5527587fa19d430c527383ca4832938c7370eb149be2a7867324db0ffc8e5526b91421bfa934c475094d499e315862900c24752932c7550a81498e1e8830b0df949866b68ed5087e3b5a92fc887114548a69148960a4bb025404c86b904d20b72914c09501320c8412d82d6a3bf096c1ab496192c224ac1cb89089ff71d2c7fd513d858a3762837c5a112ad36ee3a38fe89b6f41bc6dd84811b6d41be24184851cb140be0e6906e9fdf1d143b04e958ade47424b0c38912c1382e10d819c9c03086c1eb4dcb9eee1dda4abc09b0132446c04a802f003a1ab44ab49038d52240a38ac7151b5b218c282497d8d621dba4bcce091bfe06f46d548eb8b3a23aa4b0c38b11f5255e21084a692a3097c16b4947812a0264193890a928b1db416d493b8b4615a48db49278d9a21ec3e249258b3a088248ac09b012a1292475c09b012e16fc2cb48e189d6141a19bc09b012e167c19b486590ca2454470812911d5245609281231289219646f8901024e245240cc81910c90cde27885988117032c0458337005605ac46b89248c8b191439549258716249248bc1a91ce9242e35a82da918323044ab839d12a123061cd83a312f914c604c809511810cde19b808b205e14c43b6809501320e2446088fa9207026c04c913c91830c8416d47a184b60b72298c38b01150d8e48b8946866f00ac065816b118214ac298818b0a9a022c0a583370f42240c1b1839907461e1449347a1811600ac065816b1182062c485818f0f410cde1998339066e0d4c49d490b9b5a242a1b1c73b06c5256610d925e922f256470581bf1b95242e045838b122d2306045890b019600ac045816b0296230410d85f724be16ac74a838b0e760ce449383a31fde1e6e3cd88cc928f258473348c1928e022c0a591b70716240c48f89150aa223041cc897891831cec19c83628f4306a404a80971cca36f40e18dfe86c70d8c3ae87a11181269614b83d6928f032c0158dad011605ac066901d24ba0f0c92f894723be047c4d28e010716247a700c551071624524d2ce95071624542759228928f245c1c3894702762694700525f8b8a17da92ed01d07a640ba8efc13b07160e1c480502f9216022a74ac38b1205242e1c58385121539ee2d685829b5b026c04b8820935b00ec03d906b113926964d28551135925e604c80971cf63bdc1c08f14929f0e144bc408b9212253c01580cb02d6052c04588d712d21cec6d6854d0316063c3ae88b510363a548ef83629d2b0ccc19a8353127d371e0e181bb1b8d36b60458dad072e47ac4954e01812a025c73d8deb037a3a626dfc6d30e0d36b6065802b02d6022c46b8969012a025c10d901d12c649742ad895c92c338040e18dbe92b306ec0de8dac811700ac065816b011625a446bc7470ae63f820d3c5ad12c1022e4ac894f0056032c0b580cd0772026c04a809711ae497c04581a709ee166c1d085cd12d5235e4ac894f019603341dc80c1012a025c80e8225229a25ac1d08e751bc206fc70d408b812a497c0d3839b011625820d3cde1037a3a3a045d25f034e235c04d809501160e7c1d0896b229a258c1008dc91d2a06fc2bf8e091d3606240c5853b1ac23a6474980e10ab60f7c25a902ea4bf025c7328e7504020e6c1d08963229a25aa92ece231cf606fc6f5525b80b602c27bec16309de3df428b52598482090c3955257910217a292ac4b507be10bc850846aa4a70f9c277841ca4a301ac116878aa49f024c25b8842a49b0bc40ef904aa49704dc1ab524982f2055a923c5dd0b71491607c82cb0161490e0f581b0a4831cf43bb523f81fe48f60f280dca47703fc91cc1e701b93c8679084511e6948de71084511c3948d617b82c9246708d415a52318cea19c4647522f8cd619bc3338c8a9193232445a4f858ce218747c2875aa44301c4910522d9ee20a8a4d1d22d12fe0ffc4d1522d88020fec4c94daf890612046d7522b8dfa1e7445e52299eea489e45b885d0a0d45ee8bd8428a44b1a9c356847ca447159443787aea44301d42a4521f89921e0290ec4af088a460421652198e8e486290dc03b09060282834c57f08cd419615e809f20ca41a290cc56f0b8a151290bc7e70f6e028290ad08709c5484e18283b8a127424c3da5211a0d6027a907c349068d43d602590f4a41b026418080dca4173e3435686a0a41304647fe85cd0775481e08c8ffca40b031c1dc501f80d2407a901c061006d4806171822f05720ab28ecc4c123b140f60e7903d02ad47fe07c80b08f470e8c3d151fd85f60f0a8fdc4cb1f1d47e67bb8774962f2d741c98b16a3ef168c2fe51f5a3ea0e141c5838904b629628fad1f5151a0e3c12d8a56a3eb0e441cb825b161947ce549839117e947c60fb85e8a3df180430d51ed8bd2234644288d0a3d70c841eb51e984b60d428f3c13b06a547962d1876ea3c7168c28b51e189ee16520a4c10d0361) (ReplayFast.packedGroup 6 0x53403888f702da15748e9843f11f215ec2898e4702ea3a4247cce4d02ea3a6247bc2eb029a01c403788f9034223dc2ad8f3491f30bac0a6807511f239ae2bd85131b9d397e72f8457087e3cba72fcf1b08963c8a6e7cf291b8710fc78f48f985d601cc0388029004a006c013856d137e10fc2258d1d1e6e3b6c7258e971e3e3ce4294852101d2073c2108d4b0c2a187c75e88f90e55352e014801b215126fe03a8f2885d7053403a807300e201bc01480250036009c26d89a91a3235dc76b8e491e5a116c22e92d31e563cbc1758e1f0a2615ec7ce842102da14a42908e930c2a187c31381cf0e563aec47cc03f20fa08b43d287a70fa61fdc0ab824f06b2483a175c075135201bc6bb8f2d00e239240398ed709a6136c26c80d1023e05c408188f90f4a1e9c3d687d30f6620540a88f11137e37946a582eb252a066a175c9a900de01d46bb80711c9205c408f82ea9a9701d40398ed70186006c78182e521d60c4a4dfc06f00ea35dc01e811f01a201c401380a1113a070c15b8e931fb24a5477982bd1e0523e603780751aee00f40388e4902e201e224ec49d0edd23ce0e189be91e323c473581bf1b9d23c60e181bb1b85239e311876e899b406c45342eb88a2117422d89a9099a134c26d84d9029a01d447b88e70ebe22dc45a88bf111a3ddc44285e911e623c447c8d4b0af60bac7aa4d4b89de169c8e248f99eda3d5c209857a91eb19e43a8926e91e723d427688f31a961af436c88f91a9b1cdc3ba4d4b80ea01cc3a886610bfe18624e2c4750d3d23161ae82f120790bae03880751cbe073c0398ee9004e18543138ec5007e41f411687a50f4e1f4c3fb88a702ae0934006835d056e23147a682eb1fb23bf24d4c4d9029a11042218445087235344e2875f116e22fc42e88851a9626a428585e9023e07dc038806f1afa066c2bd4d4ba4ae1114220806f1a9635f292bc443088a01bc6c04d4d888a110c0378d4d1b0147c6014801b0d661ac420f4d4d887211140378d4d1ae9445e1ef8466a0430754810502b81a200947fe4da58e52152a6a6c0290036353434284209a9b3534220902b1b4a445c8c1c74d257d445e39880d501a21764851c59f0edd40ae6a6850f2145352e21c84450e6201bc6ba850f1a961dbc6a6c02900361acc311841e9a97111421c806f1aea144c0388d531a92153433184d9029a27143af88bf110a352c964816f0bd1352e038806f23e2066a4dfc0a1222e04b246dc06f011a024c46d8d41092a35e24ccd01f0ada234a46cd2d31aed225e03a806f1aee110c6c0478b802e001c8c144d18e861d820a6c14d25650d6e020807b080e20b43d3414d86b6053446b84d089db180430c44df864e0f5a268c68925922392201c5a12361053606880c3004a006c0b6814d258a1d8c0a2822104e50fe622881711c8d0cee6a684391a9509ce038806f2575053e1c3895a829b47442b592b300de00a400d92d10d0e0cec210814d131a269c20189b0829b00a400d835b0d0e1084038806f00ca1a0c27688d912a6260c4c989970d1209d4139899909be13446a98d75029e05341fc44ed89b21a2403789a9137e100e1ff8d7487f3100c1fc902a86770d6c07692b325a21a1c8e886630a9a01c4014801b08424b5446c898d12a6260c4c986830d12265c4cc874104ea09cc30084d124ae019402083f900fa1e94421878b03f20cec27688970bd1495e72391cb02ea495a96ac07525a711142288f1aa5a34b340b680d1018601cc0388e4102ea088474552cf8f4a20cc21452cd80e601bc6b652cba30a02827b5c1270a15369603a806f1b4a11147b552c991de136447a52c7a0fa1e9413a8842a58b1d242f352c38e8e4afa960d08306254afe03a807109de151a1adc35b23a146ae6be81771aa50d6e8d5835aa5774ae495d8d4900e201bc95ec16f1aa54aee03892b900de358295cd2b902ea05ec6fc52b99c1205c471c415982b209ea8d5d1ab256f03440b68e9b81860882474c06f1af521fe0b88e4a8cff05d474d435b8cfe4acc1ad854d0ae623bc47c873d0bca21fc7bb87750d7e1a2447a467fa56615342b988f30cfe19ec3b188e8a56b47e443f52b38e8e1d82958c7490ec14abe00d80270d6e1aec137435b8ec60d6a8e9c07500e201bc7248d7702ea3a4a1adc5730a9a0d6a4d1c6b904d218e68e983508bcf01cc038833d06e90d6e3a1876101a2030c014801b0d061a24343842111d246ac0fb8227255a01d4039807100de392c7948edb1af63c7c4d1843f130626344a98997130e179c3a0835b0c7213ac44bc897110546ae038806f1c9635ec0ba8e9691d3239447a88ef11e246ac474526f80ea01cc301865e934701bc6bd80751e523c7c21f89830d0e3f5c4d151aba4de46aa956c07300e20ec41b740098f5620e42228429001201ea34ec69b0d3a196a3c6c78d04f14aae3928729048942e607381d9037e15fc88690b920c94aa61ed843b08514a9e11692a585e609e2877c4e121de214a951c4ad0902119c202882f108d4a867d88436a53f132421b529d8c161a9a94dc6e30c16196a94cc495252f0f9423e529581fe0f34112821f0be2067a832c105037e06b23f4c74f0f05163e17480e520950aae2c78ffc83570e0415e82ab03560014009906485571fa43f3880b0f6e0aac003809ea0cb0b8c832529380d207743e2528f81ee))) (q (q (ReplayFast.packedGroup 6 0x9e4a48075004e3cbc22e8f28804f055c03880751c9225240b8803d1e5203b4815894902ae01c403a8e4902e2040c266863f1e5203b417585f11e5a077425883cb0be634640138f03079a034c3b7402780ea01cc76b806f00ca009c18582e511a90bae4a4807502ae01c472481711e5203b408180731dae01bc032802705d63cb40ee84b10796209c78182e50fae1e9446ac843012202347798de5053e0b347ec48279292055c03880751c9205c408184cd1e5203b41758f2d03ba12c41e580d101860f3411243cb80e201d472480731dae01941b78f1105e20d7446a903a85d701d426680711c9218fc79486630a9a01cc76b85ab029a0bac4dd88ef07960e641ae836f12a90f2e03a8f0303ee3c441e689750796209c3af48ef9292055c03880751c9205c431f8f290b560bac477807300de0c2c14f856d1a9518fe4a480750c7d4afe061801b015d4aee8e6841ca4df0b1404f4f539ea6114422b8f689ea73d4c22e8f5681a7034c0618029003647c419886bb0d72107a266c075099a3a4a70fc50108391336937894901d2055c01e807500e2133492b8e1f1c91495e2ed9256899b25240ab807100ea3974081817b01d200f4266526f804a03440ab81b124dd4a56287841ca4df06ec03a8e769c3f073c70f52578bc20baa8e9c1c323a54886061801b059a02b28fcc09104621e3a8e9c0e3014144c602181bf025926de014801b0b4626da85cc04b217144462d2913091e7010c07188f29acf1c9428e491ba57615ea0abc91b02ae397a6b2cd631ace10e46b24e5f80ea01bc72f8d76a1d7490c6ae4d97889e365a6acc4391ab1432e22190ea9c3f05d488880789237387c2288157123540ae3d28078a01315a40a04f7d858a028a70fce1f02ae01d478d4f67917a1d7a77ec5b5104a1f6a70fc445087e055c78f4d478f2e13924d5c7c70c8320942da4277845a09da26ec6bf0c81055e6a3807500de055c2898d49252a387a0abc4dd1a8e055c03a80290036143c20e85a50b4212448158f7d1ece387c7948f271cee3bf42bf8195135617847494f7d80de00a400d850f083a168481584910b4a35ec6a48d791aba3bf42bf8195135617846b04f678036351c28781570b5601d40388025088a112c7108f39028e352c1a88f558e521c8c2a54eeb9aee115478d4d9d889210ec6ba4d4782ae16ac91049a780ea269c31fc63f0892111479a463f9eaa3caa2f6c449088a112c7b74157a4ae055c2f68d9d1dd6111421f84490c7e351c7ad463f9b3a3bac2f68449089610fc2228f6f1a6e3d6c3b791f10c4618fc47a4eeb8bda367403a8eeb1eab116c7944eeb80ea3caa75dc7551ef936762f689a69adf23248304d478052006c28a89b78b4a10724d3c07500de35dc6be84411af523de16290088ecb1d0c3b248e982ee073c10648c58dc21e0a31fcec525861a2a2f6c63f00de35fc92b81570c7e23dc03785ed11d210e4462857519a635d447a876e918b01bc4628d7491d318fc47448f99b3a12146a348f7929218fe31f845107ee246a31fc15700ea00a400d863f0bda23e42ba88f7084223d48e448f9a4ae01d446288f7a5a63c7a47ac0290036108435b841c91bb3a5c2228e92918b144c77e463f80ea3cb42228f3689bb00a400d8421219610720abd25711ee05344dd81570c7e153426e89b30cde1ce43ac88b710ba2374222843f11f215342b688c491bb23dc0a689bb09ba26cc337863f0a9a1ce43ac88b710ba055c92b806f1af610e46ba8513118b142c4d344dd8c7e15340ab88f7029a26ec46e925700ea01cc038806f00ca00a400d8d6f11ea198c75d8513259a35fc6a98f9d0af610843a88d6102da19e430f89b70cc235ec26e86bd095e23146b98f790efe26f275dd25702ae18fc6b7806f1cbf35d46ccc4391af523d66b7814d137601bc47a8d809adf11142258f390052006c6b7851324dd35be222891b80ea373a31fc15711ee366448d84450896112472f80730c7e3baa48dcd9911ee05344dd806f1ade3b144d9866f1236369a6b7cd9902ae23dc039806f0cc6246c6b7863f1cbf3b144d9463f829a26ec31f863d0eb2460c45a91f9137936660ab88f7029a26ec03789a70aaa397c6cc8d93087236826ccc8f7029a26ec4d3855500de397c03a83f71156366272fc8f7029a26ec4d3855502ae10fc22589a71b334afc3af49bf888a3d6a0abc157137d133e2678d98937f01d40378d7725a626fa4d8c6631cbd252603a806f1aed23d633786750cee26cc4d888f5136d133e7aa84511ecd055e47b925700ea26fc0ab851312363caa0abc14d137601d44d385551e5600a400d842111ba01d4039807100de01947ce8d7723a63b5c7248e9301da11740e78f2f1a963aec83e87a50d0a19f43e989b71366055c26792c6923723dc0a689bb24ae1584477813b12360e544a44f6da58a116c22e8f6ca58b3d9c22f8f68a4af495c03a8e1ea57f22dc42e850aa577169c277851ca4af495c94ac4451c4149be33e8420a4af01bc6a4520f87ee17fc30f86191361471641c88371f6e412c006815291ef176c47b50eb887a3642854c6030c553ba6392871f0a8d23de47b8ee89dfb009400d81409dd301bc1758d7a9d8b1d4495f4e6b887e3d7a723c5a7236d23de1758e2105d623dc723819511f1391e1758f3500ea0bac2248f2891f3053403a8e6a91ef) (ReplayFast.packedGroup 6 0x2d9a97dc8b70ebd4be602982dea58f0c8496352f78e7a1afc3ba52f5872a2b7a979c39515854bc646b8220a31f48dc6a449e18252049c4f0489989f61caa2f6c5ed11313f76275918f1fba1412977d1cb116d4bb6094812713a14bae2d68d6ea5d3018421052e781e6423a790cf211af94b962628706a5c71e7c28552e18aa2142a96fc32105bd4b762d0876ea5b719f4315426b882e09ac31752d991724182920c6bf24814b5e0f080dca07b01a481e52d5958219c455f52d18a9e154456052cd8a9e15446464f8587fe3e12964c8b70eb14b1e12f82de96972a345a54e259c4238242f08e2496b32d641c58a7ca58b1d0c3c252c3870e273a95fc32305bd2d565aa92b7872a4abe1c38a9696ab2d541c58a76a54b4a0c951c387252b0e54549528394e649f61c58b50951b0e341ca838715192d2639b873b16912d2e5a58391070a29aa937c027128149a62a7855116ed2d2e536838b16952d7e5af83851699495e537925187162d32877c0ed21dd06ae17381aa8f471cfc3d150bd80c242f28b9c0e322e545b60f8916ca05b075c816408181da0202867c10b219d21fe333887e8f1f03bc3c744dd8e7a1372004c0ed001141be19b906ea49b0f74951458f811a163a923c06b2499432607490c8a47f12c4923521d81da487275dc56d1d7548260f992088fb3076c3ec48c78966231a3ccc0ed0f3126f604a89bc91cf0784473516181fe4582898c10522613df60228f7ca197112c86552318b4249a2917c73124f948963339230a21b039c886522185f648fa4acc57112b1452e073914a916703c445948b181de22c2457c03b115d25562568954a42307b40ab40c39276030a8e9c04323a5255e2d28956a3df19948f750d183e6434244ec0e1113946be35591ae855707b41554f898ad64b0a17fc2ff1f11483e02c826ea3f31a0421b51f38996460e18180dca2f3135c2f2513b8d0e1342879c5eb0dfe07dc18583d6a1d7499480e4fef8d063fba3f4c3b10fd141de3a68782a0e70044214503b8e4e197a815c6050d5618aa80cd2250d413eae80c80788f1b1ca41ba478b8f161e320fdc8530dee0ba482584e709c607ec23f90f306293db626581f30efe17627a9c74d09ee17342a04ef38b9a47824f8c387070a27c274dd1f3070a0e2c5534b07872a0e5c5834e5f825227cc2aa8a009c9327544e9855513bd330e339866d0cee330a455c4451ea517b62f688aa913317b46d188991b4d37965b88c6d02522aea2f6c5ed1ed9373e3aa853b06e935ae33286730ce23242644cc8d245e3222492c03b12490aae08d82aa937b01bc07a8faa937703d48bc49b780a2042c0c4814093672974531840114bd26a62788594934f07b40a449998c1e00da4bacba5070e30924aac3dd0902119a4a4c64b253d2496070921100f123d60f180f72275101e026844f0c2e101a477c6ad0c2211cc34f48e7924a3ff246dc2330511235602d80ac91a71134243804701ce12bc1ed92a9106a20dc4168853080a154c270489780aa022243fc7390c024a0c3ad48278c7a4a923c7c1c324dd1df62d3851c8c7f13ac282435f838a0822139c20d072208220abc5911ff9054638d87170a9500a60e78028825f34bc3b740d58afe41ca069c1f70bd5030e03880750a92035406891cd23061762014c0ef203d009e0ab802900de009c03880c31aa6111443f40c382ae00a40b88e5f018601bc014815702e2334c4db876f023e24ec47a40c38052055c08f92b704e501960688e9a8053009c0ab807100de034c6a98103134e35ec21c84af112e35d41af81dd0efa35c431f8029104e01bc069815700e2354c08189a71af6009c21c8d7502a21f54097889700e635b46698065018623d46a58d6b045a1e3c1ef8d7909221dba061c11f01a2030c49d856d044100a603780d3134e35ec01384391aea225c66980290036107420f850f11cd209e069806f004e35ec21c8d75011a236c6a0847f257d1df603780711aa601cc6b6802900360b94079901f1332442c46d435f825e034c03780271af610e46ba88970886269c2a680731ada01d40388d7f0be226a40a689bb06be25541b783991ade26f43bf877d1b060dd431e87270cc226ca1afc14d137601bc6bf80711aa601cc6b6807506ba0d7c6b98d6f0eb226f445b877f0efa22346c1863d1366483c3304151825e034c03780271af610e46ba88970886269c2a6815700e2354c08180731ada01d40a88d7305d635fc2f889a9029a26ec6b789bd0efe1df46c1863d13661984393920f06ea22444aa88bd06be1d62097c0d300de35ec01384af02ae01c46a98103023e066c6b088d3039e03c492b9077025d18fe02482991ad504be03780711aa6073c0398d6d00ca00943f8904b04120bc40dd90eb1ae5034e4d38075004e11146e780d301c237a40978d1d093a4afa097c0290036126c94a40d382ae00f403c80270896111479c87a701a604bc0ab8027088a01c472581030f961ecc01e80d10052009400d8827083a4afc2808de9226218fa413c0d1004a11fc24a8de9014206fc31fc1b11cf104be0ab8027088a01c4725810300e63b6c4d387a70f961e9401e80650052006c799809307be49448fc8ebd1dea352c31385010a1e107c097834924424abc25244cd839e0f2e081815285d707740a940d3804e11146e1402780ea252401392d31e51)) (q (ReplayFast.packedGroup 6 0xecc06e52898b464a22a04ce231afa05c472648c9919249c2a03c5ad1fc5501635082ff0cc14f4613193d0a807025404d84a6a803059c2a38c2d0a894ffe0b38374a7a74f1c9e9415b82b60dd236dc31f0db61c229fec7210e4604720d5c0e503554fee393871f06e54fae304825526fb09f412247e38fc61e9a502c39d14094af63a9865ea5732e745eec38d18812f2e5e58bdc98af07847fe414580be05125f7cbef18ad44f627c83f49de31d549be4b95971218fc5ca4eef8dae1a8275ac5bb23c13ac67608ded05823be2757d2b91ac24af46a448998ea222626efceef227a3aba6edc09b27d5374e6e98ef11bbe0b0475a4dd39ba60ae41628dda9ba7374c15e8eb0a4f74f1c27b927aa7f340342cb53f797c249929fac2f705fa1a829f9c2f705694436023910ca7e3176493253ef83d2044c0b553ed83d63ff29f5c3e5006d4f669ec8c050aaa305a9ecc55127b12c261c4838716114fa619382de97af0ebc7bd43f187e211f25e5cbd70ab62f2a411c2ed10454f9e0b4837490470e044114c2d898e10da5f7cc2d07362fba9f2c54d0a914f8e30286b1235e1a9411a93cea7c30cf493d48dd91ba35829efd29f0e112f2e5e58bcf0aa22f4a5dec753278e1caa519cbbd14654f761ce8bb2a7b70f8c9e553d98ab6300208bc375022e1caa9ebc0c7018a0efa9eac44308ba35da9e9c75511314f46315872706a14f3e35286d705694f365918551163d4f2e19f8341006d4f1e1a193c6a7932cac59a854f16614f1e1a28036995332a4515855f18d532a62ac855114591d7639b875c978f1c3c2824a3397fa0e8c5e3455d89a617aa2abc5571466157465451c38eaa13ec1a2872a995716ac96c4c95992a2fd65fa8caa9887058c1b74be1a38615ea5eecbe117b931066208c3d1886153c6254c41988215542a88c34992b325465a854f197d2fd62aa8551190d285e1cd8a1697832fd41d18bc0977b0e841ce8bbca78b05a48e0481d903a23329e1c10f02221caa934c75b20c249a29e0cb8309a62dd29dfc25f05b94b6696c8d4ca77b15347f54e5993ee15845b54e558ea219726aace591aaa111472a53bb8a8e451c2a053b98cce19c45d453b7858a24929dac6f71a8d4ece80e8546a763031c06283c0a75f09f41ba53ad890243ba9ced39d175d4eae15390e5054133263348cc8a7532fb43ac53a7a72a0d429d0c40127414e9683384e4a7470a3c1ba53a187fe31929cfc40107fe316a411c10510454e763398b76a7371d4439589998c1a26629bbc60f26ed4e66206851ca72f1af43c04f679ece186a9cac25304c200da9c9c5ab08c616029c8c4350cc14e3e3aa8ff0a71b419c270538b8db21c0a9c4c8290f613fee7fd8c3a9ecf22447b353878baa1e029c2c26106a94e0e20083ff18c54ad62a688630c7d372e6e5889e910f221c44151ed8ad646da3bcd1ed0ef1222695a85e88fbf198c3b04185830a17ac3ef8888a677198c26850d780ea435a99cd33b071a4ce299dd33b16c13dee2a28547098e17623aecf7b0eb915762ae8c70a7031af42d59330915322a42f2537f89f24c6a9bec4f90e5522a644288a8a6f71c8c3b053798d0e1d829bbc27f0cbd4dd6301862c8f3f1cec3cf863e9fa73f4c3ae5373804200d420e4e7b89d639ea2abc55714654dc62a885550ab228b22abc5530aae3212655ccab0ab631ca9b7ccab0abe291a5f0cbe10a9e2f4a620d36f188149a639c8bac973b49a45bb8b9d0a9e2e42934d37124d2156c5b5537196de15545c4536f8ab630c25ebcbd70aaa2f3a519ca4f1466153c522536d804e23925f6c7370e761ce45f6536b8c120954317536989ae13645b4536789861314998536589de4c6a4bec72f12f94d8e3a982850c0619f432e522ba45641829b0c6bf0cd61bea9afc6831f494d7626985e4a6b70a443844b07960e29fa8bbc59f09e2145c8e683e522ed4cbe30482550c5546563a8872a9b5b1ad48ca4afb9b5a224a536ca6d071a0e549974a63872a298a536cafb14d93f762008fdc907721ec41d5359824e141a9abc39314c14d5620091caa6a7049450153518e2e1c6432d534f96020e5c5395325a64a224a9a6c39714f121f643e88b49f0f180439c8f86a6971ce45a15349865a0f42838d0710e154d1e342870aa68b15549a1c55115714d063a98374a67f035c10f533d824e274a99dc39316354ce61c78b04a66f1d540b18544a66b0cb438353338e923fa2998c7430f014cbe1c98a5894db29541c78a6ca63f1ce498f532d8d7a1c1a05ac05901694cae10d85f695f70e4457d53298726297a531c39314c52bee1cb8afaa64f0164057532590c6142a991c2a913760b7a990c09d05bd4c7e333875a931b097c16c493d804e2632483c3090e0d23fe47f8395070e241a47fc8ff071624f298ec4970edd25ee1e3877312f543ae8758548a6371d3439547458e8a198298cc38b14dd4bfe338867516e92d9e97f8b66a62f19c433a8abe9fb703641e04fd18bd23f443ac45859fb616125afcb5f071a0e1c5f8499d804e26724b7c02712dd4c56019802302890d3619a834ca62713e401b5311824e3fda987c32505bd4c361c58a74a617218c44953098e961982983c3f307ca18a2982c66b25ee4b6696c88cca60715442aa8c82a6031afc3358f78837307a40dc52ff872a0e3455852fd8ce21bf25b3ca7f0722) (q (ReplayFast.packedGroup 6 0x13bc8d4494d9276168c2b4805f0a2d20460b1819e8ffb4ddc4a68dbc8fef1ff482987f710224252a2ac6d122f94dde0e18dbca22b1d449bb8b35006d39be070807c8f8f074407887c69cd31a148154e65850a0a826e6d40b0f0937261fe86188d131a243b34dc19b8206fc0dd8dcc9b8337040e18e689b6337246d84e05a22a1bba701ce03037a38326e4ce0f037a38126decdc9037636f24a6c1bf1cc924e60e181bf1cdd1fbe4e1893904922532107c0e30386474c3f7820ea8a700fc03d48138fe6204a8d5d1ab030205d47265451805e107aa27c1070359513692c82b4a897130c2c89296a893130c94b4207839e05d41035447a4b23f62a22d083062138de0e88e36a8871fcc106442b87be12d42155441807601eaa1fc033003e1ab4355841ea87b07b40d84ae5806a00cc1a3906c8573024417182b9201520c641887ba955b2b944ed8205155950ee5618ab90b5a2ada882c0f1220919ee301867b0c553f1e0288fc6a87303ec1135435803e0222892c4412249508641d86c8a6f712fc25985e4a6af1aaca105347a0020a7a3bac6b505b11b0e23a91888b5f1b0c2d78774a5e3167c77952db843617142fd52c182c6068293ac13b06ad2bfe1ca8afea4c703ac960807ca4bf0c1c46d5241966a4f1c9c751dd895a138a808c06104dd3ac633192b29bb3098c9bd83509b334f2c01b813106a52cd630684330cbd2cc6261847c95931ca4391854495532aa44f4855113cd27ae5988b350aa627aa554c55f0ab22cba54bc6fb24be1862544c3a515121abc5304a8987122a5a48fc6bf24c52466305865c91470844447c3af079d0e96554888f117a22d43ce8f77074a3fbc57288a315c636ec57386650d7e490448c86fc91471a1c3b087230e3e3ffc451862a874b0e9454b48a394ee097c9ab43a5874a2b8c55488a315d22a241de8ac9268e247c5734ac984c65112544c3a515c60e8c54483a7255d247e35f8ae5123b181496d43a784c645521d2c3a5074d24661cc91dc874f2a5c1c48a60874b2aa45648ae711462ba439b888f116a206c7bb891f127a0adc1908d9925be0b641588a97074a0ef492083870d7a2b9453b860b22fa47a48aa835706661c8c1a08a8900ae0d8401b827107d619821d2caa9123a24641cc83a3074a0e9c54483cf1bb21afc5728285053e40441b74dd9916a3ddc45e879d0df63534a1992fc9b33096c9574ac98ee2223c45b888d1b322ae4574868115ca180493a8ac91bb2298475892afa55e29da758c32d04b6468c86183d122aa079418083c29bb3223c45b888d1b322ae4574868115ca180493a8ac9072621fc53b83ff15aa169c8d84d99865a2ba439b888f116a3ddc6cc48a395d21cdc44788b51eee198c4518ae30ce22b9c1968d998e0a1af4a1a877691472ba4451934715cd228e331866b15ca180c315825f04c6227ea1d8a60911f4bc453094391d622b9c447889f15d24184a21867115ca42a4571489f9fde1d8457287230e3e0d443158a7715c609243328ec0911f3ac4573866320c22ba47f7868715ca2b8c55c86010d7e227c185829d0dfa2284451888d111e186426e843f1b31227e7588ae70cc641845748fef15ca1afc3438ae325e250e444f86fd287a298412482c5057229dc1a8835707a20f5c19f90591fb2376244fc89f1eee4904a1ac39907a13ac675886630d1241845744eb1a8724d1c571832d25e23ac455c86690cea2b947f78ae89d6329848308ae9286a0aa43fd8eb0a68f0cb49a35439a5e22984a1c8ae5287e2b9ca238ae9263e5102a23c32d048e2984a1e9440a87f50e4572824725e2298435f943f15c6498e33291ef20a222341cc88a124c551161c38a76a88719ac8305439a5e22984a1c944195c650fe131943b872629daa1ccfef28754bc6190943915c64bc4123943d287750ec574543d9fde2b941e8839920a22b9c344870aa0a3490482891eea5e30c8416f943d15d20f441eb80f703ca4bc2a1acfef286950f6a1c8ae32877418433a8ab8a8730c8412f82d9286e2ba483086630c56180c572866f157150de7f78687286b4ac47b882a0a86703cc258900a87ab0c9c1ea543180c2376aa17c88d10ba18741a585088f371cfc3cd8fe2a85b3e0c110542b81e6429a814c1e5205150a629c853324b11ef603387bc8fc700f408281bb01d206b43f1807aa84f07741e552a9895e4aa2a12c4b507be10a2a11c105039a06b2121c2b504861a7a864c5df03a64322a10c6050d41410612f829e9e2b1b4c35049a98b3e26a241fc85d107d393e76e835d1e2919fe727867f1afd209e25e822d104d081e0748207208201ea0a7d26f004e053a2f3c7550bcd507e2d588c8a44f489c3ac541d8d6a0c9c3825231815e0b7a8eec30b07a147160f983c28f1f010c3c74009895e0022266c16f09991b6e34086da84d71aec13551b58d6e46d24dec1f313793df60728f7ca01f1ab49184eb58b3a3ad23a4c59f23b915e63a4857883f720440fd4fc3811e3f0a72fc1251cbd128e03491c48943128c3b684a0904f18f48078826a8371144020807aa2f705d400484451f6e229c00a800522f540860479020a833014c7f25417864a096c154541580be3f3c0a046ed8e961bb43c145798af23f82a09c05f083950461a083528dbf0874a0546dd8dba1b7aa07d40b0f061e141e983d1281b0bf491d540b876a) (ReplayFast.packedGroup 6 0x3a3e192890b812a02644854e45a24e1a8a6d8ce8f02ea39124e3c3b107a1253e848894e93871ae404a8099277d23c64788db092a3025404c8950929f3ac44e1899f0ce6271c72f894ea0771c8c81d542181820074044541b832e05024b4c0cd01960efa4a7c94f12d14ee633192b0a66f13bc2b48546a66b06f410452cd8a261082965c83d0f8d48763a5860b28c9483627b859aa39347642525189806a00cc1a346298d6e18a26b3c5a70826359c8da5157806613f48c4943d0b2542be35c91c8a123026404d911aa1070b7407c80aea0e3096c16c50498b9a437a806d06b113933ee07d90e4941311142288cfa93db27b4504812913993eb6142868a9f5719843454e5f928e258267dccfb1a6539669dc8ba10cd62e8a68dc0ed01d6343a18bd083062d336684d865c82ab040c0aa4ccf911a1872408d4210859108e8489424863f16ac2a04007800e1cc4396831f084620440948e4895bb405430c481188461ccc3968e5f1395108e39687330ab2049c0928a7e863f001c398873315ba0c7c1ca8e58863f2b7439889d50ac22ad213cca8915d5001e13c831f08461cbc38c872d0ed2001c03a8811010e348c345864b053a10d41eb83d10422333a408c54d023e067c0d181e3042e20440458cd91a4533ee69780612905336639680750e5e1c643b4868b0c9610d406e831d07a2333e90686a0800f09e418f84230e5e1cb46918d190d1618c4667800719f6334a667cccf053a0f5a667c54d0e2e1c6c0c6854684f333640428ccf29061cc4397842107ca0f6418f872d1f561a2c14d8295053a18c46818d091a1a346468d822d05ca12d413c9049085d3eae2118d22999f333c68b844d1a39333e68b87310e66333a777c45508b634aa685c2e504f1333e2818cce99bb1ecc8e94cd999a60c7c003816d08463364397872d1a46345c345863119ba346467dd21d1a39337631894830c96193c02d80611a4a34246708d03254e03847d54cd999a61cc4399850308aa333e5b5838d186100e605482de800f108c397872d0e6200e4003803d0086012c0248cdd19aa332c666868b210a475c14782990c62335c66c8ccf19a2336c25a82e5088242bc2164bdd895e3e54a124af581ce509424192ca93130a2414f495f83b60f2a3cdc0ed28350e9624190ee863f0e9418f821b23450c7e1d2842319f615343cd947712be26242fb831f01b917de3b582130b8e17da4c4c76b0b8617d24afc54d0e5e1cc404b8099003a00bc57a84211a5e33f46858d270a060e044af431f863e1c643b48eee863f0c7c3b483030e0d1e6e1d2854d0f36262438b871d0e364cdc7f885c5060a0efa3cdc54d074a26245ee94770f352f7606683b893131dac10981f30bed1e6e1d28cfb07761b7481a43a599f6153408f87170e5a1cc4399871b173a51dc4c4868115ea0e942a28547185a47642638033033a51fc06e879b0dba1e0c1d98bdc8f371534a3f84c70ed606c480643a58e621cb42a687170ed21ccc38d814b02c60e943cd854109921c1c19692b88f371c5c48387690b56132c99a879a920f17548ab43a582c215344c48af528ee33ec06e86d70e621cb439992b9120e1cc439687170a761e0464a8733173a0f1495187330e5a1cc45ce876902524b441d2490799f615344c48af5120d1e6e398872d0f362f2a483c7310e5a05842a6947701ba0c7c3b48fad1882241c9a44fad8e361cc439687170a9a15042d5816128ee058c5e5814b0ed20f143cd86dd0e0d1e6e396873118821ccc5ce83350f36325257ac7170e3600bc06791f90a8e058c045498999f6153408f87190ed2262404c809b0d4926264c48af499f7153467d876b28e932be65792cd1971111e2aa844699f71ccc3968731173a2f7410b91a298db31fc9668c6c8847108ca4087330e5a1cc45ce838727b12bd63b4870320e251dc38b871b1f5a0374264854093130584a3f819c888f156c6514423888e2bd42a686630e62108c2818985290d108ea3b86630ed61da42fa90710bfa521c2e185c70b76462c04b802f1312243c2118cfb03522572a43d4770ed61da42fa90710bfa1c2c2e1923aa9035204223c44708b2117c229872f0e6234ac66d8d31290b015484254838e5e1cc484254818e5a1cc4399948518e12bd639687332906520457a948596ee04a45604af5a9065204397872d0e662bd45d2812915dd2bd6a40872d0e6619cc5d7812915e95206397872d0e625202a41c72f0e625214a4186750cee32b2a42c72f0e621ccc2aa8de50e664bfc3388129157d520e397873118da19c46375481995e32cc3398c70a8ff1c5c38d81e703c61512652cca50abe290256ec72d0e621ccc5c88a4502462b72a3ec5510ab2292aa3dcadd024e29faa3cc5510ab229323cdc3a10f3551de38b871b00e201d42a344238ed61cbc3988769003a026c2528422a8eb08642fe43798ea60de2a39c6af0c161a82a38c6a90da61c0aa37d3c3006d51b61d89190a8d74624a34c9a70b25519e8e592c89427275c1c58a12a8cb1b8432d54638dc21fa2315c25f0d7218aaa30c0fb04414f4e9e98036a8bf1b6433c86b10e0551761d892790fd20f4c1e8940d89965032a2dc6e1266151663a685d70f09515e3a586e10cb920fe230883f0c7d4dde2f0820a90030f1c1738800a35313bc851c75502c6151a84ac731214535362d68d4c9b7b))))) (q (q (q (ReplayFast.packedGroup 6 0x50343c154f5a15a29641c28a56a15b0e3c85653db80ea4f6aa79c1b1036e07b42c94d8f9b22120c6c74e579b6e395a98ac05f262a1082a78c09d057a377aa77c02100620502a76c30522654cfe063933ea9d72dc45b4840116d5290602f911c9387270c5208125025227f2520ca4102462e32a74c0f70165539e36987e8a9cb03ec93954e38e961e12871d0e30f09484e0f79212987f0e6c1d18c3ea0d312dc83454e1a93612bc967520583ca481411254df84fa4e3a989c111262505660ac836e9feb085c7fa54dd85020eb462154db8b8617eaa6cc21b09bd51a635790fca12b1ad484a4821a8d22082a6bc10d18ad535607b94c580ae02ba9ebc395173d3fc639993cb0e55330e3a882851fe2310c0b187290e3a1c9c2a2854727ae131c0f9843301ba2ef417d8085298a0a7a660c6d320ed22262d6888899131aa435783308cdf32246618cc90cea19bc6604cc99986332466249c58d5a2712664c61519863322a69c035056a0c0c47754d18ce20ef26b8cd711e0a11447805217808e038c0de9217035918b68cd862c8e27135c37d461b911a205c389861aa99f1ad412e930ea99b1b4c3c151218d6a0c9c38546d78dae4482a65c4010c311df620a877ca993455402e8feca98f0cf48d9465b8c1a10cc32d54c580ba014c0cf54c3867a4e3aa60cf171df20e0473e54bf84b64552a5ec6bb05bd417e19e915520be0f42a5dc3b1229930ce1c28c32a97300cc011813ea8fb51f4092812714f951f656d8123171d3296a3e8ca4a473026c2619238a813392c71081711af537e60f094609aa75024a5c8df902fe354aa5cc17902e635221b9c7210e520dcaa5bc32707a152d630586050d1546ae0f08220952f19943008a96978746ac5e154b38ada46daa58c6b90c5d52be3e6812ca95b11d48a2426784ce04f41aa54ab8e4e1c7c1b854a986a20d5c0878057015e169c0a054a78d72097c48e523d8962077c4215225861248f2505c10d1ff926564ca8a0b07420e8c5065153838620026b5c0f122a5322664492251ad6324aa52c6ef098a1a92a51c5571c455286237949f8d5a45f2a4ec49524b516e62f085b8984f01042288c26a9371114613402f80ea03740178436a1af0bf486b5497895e073c0bb8441292e00444f0549782ee1104a4b5499898a0bf48525497839e128a870c4af08724382a4ad1d90d3d524e302862ea923192c13689490d160fbc355862ea91f0f8c4a4548d8d5e0b7a927c1d3249d522e2ed84e0a9130f1486854878232046ca3f54819f6e1eac03f547f8ca6196439554778f021c7c34f53f988fe3e327c8c1d31f214f762be85b4a7a303a40c0807aa77f0bbc15644a3894610a29b8c85909c14d4e21c9122a5cf03b43de479381fe42ca13dc4ad07ba11a20acc291079d003e1848949099200bc06e400d83b601a41ae800d20961e4c829801304f50036006800f02b1480e37b92e69f2312c47c851dd8dee0c4a852c06f01fa037274cc1d105ce210a71cc09105da412a654d06d2405313e01f8c2781da01f25fbc0f30df2139a5f7c4bd085928f643d8856942f1bdc50b4649a14a152a322c6490c8926fe51e89bf1b2528f621c843f1b41155e2ab8ca926e215842ad8a3c93af27544eb855113bd2fae1a88fed00ba05025e2c5590abe328a4bcc6b5064a41c23fec7fd12f12ee65f58c4f0736309a1cec39d178a0e8c5fc439d87420e745dc4a278a5a148c3954a1781e6201a505c995142e289a46dc8db055126564ca8a0a97873a646b081791c7128ce5198bee95532f0c1d18bf693d72aa44f54e2f92ee291a715c161033d36d60df89b2960305a452fc7550a89279e4f38b0114be049c52a4b018246049458049e793ce272409489e293e327c4506838d13dd36be6d78e2a9b6736cc71784851b6936ce24384811b652f863b5872d0e621c6c2fc8be0a32b12bc2f1844109cd26b607089aca227015c0a34bdf89022f7c747c851188b21142344c1d80be051a5efc48123b92ede9fc82dc94f703b422d84e7210e01ea503d06709c5281602d948292331b4448c49e1a03e128c00a84288427084c2fd49db87e211f48c4872a9387276c56c812714f526565028a0692ef27849a98a808487090c3514973873a0e845db49678bb24efc06e49658a0610ec515495187424f724a7cbdf183a0e6c622494b837a45ca4a1c391070a2a3a49bcc39070a3022499c445087236522c3c4910b0e5122495c021006a10823d0c7a1126e1ac433193d10f4224dc495895114d924be27791949257397c49b47a1929e1e8433a8933125e0e4c495894f0f4219d44b99229128524ae4998385071e24aa499ce8f126d1e863d0894b12660e344bb49338f42252c49b8947072624ca3d0c965126e1e841c48932926f265488989c312ce24da889c9c3129e19dc889838912b9444e4a78677125d270604d8099222526564ca894f0cea19dc4e04995929e266c3388994a8eb135c2f54951864a2542209c6b70825500e27581250a0d1e8604a80990d6a1e82963c09501321e8247dc39311f5104e2d38413280524fe35c92c6925351d44948389127d51d61c3839312554fe600e802d27f1259e1c48966a8cb3ad4110543d866e00ac00e81408fff025404c87fea7f30c9413753bf819e032c04d809727f14a7606680cb0771449e04d809925393ac639187270cb5) (ReplayFast.packedGroup 6 0x37d415e8f0c857f3c246f685971df10aee6ef82bb057e3aca2a9ccb50aa632fa2cbc0e7057a201c50b86f91e8108c606784790b2e166489687250d4d06ae2ce85bd0b2d006671087d722ea39e403883491fda0d5c1a9808b068206ac782904f246a0a2c6f48ef51db6010c0df823100d600641ec939480330414047879100321f943e7912f02563c4c0b6847183de05aa0d5c35704b63fb41a983410fae06ac78981ef02d605b4391872906ae38848ba8e79020a0d2468e8471288e37a477a8043037e039415e911883570d4c1a083571fda38843eb91751cf20414047834905ce075c8ef84711bd2010c0df80e503563bd417f92331db6035c181806b02d63cec0b6812b0f921f343f08843231a1ed40d684bd1e6602842be93f91e511f5e3eb901706ad1f5e1ab825b1c421f5c72590331e0a48d41458ef51db6415485687d91e2542b60f283cd05f640a41dc833d0e9e0dd282ac297281140ce7108de900861f5c7258349061642b411a82ff24663f6476d80d71e260d74ac18e79037e40cc1e89054a067040c87d9032ab0745c41a950ad9bd238843eb83491dea42b40df8e7922d204641a952138c16289a82ac16d20aa5022856c2bd01ca38840218e4b0206027c3da87cd025605b467d940888e3016423880ac8faf38847258e9706920d5c3eb8de9202f0164238825b01591f5e0e7816f0206010c0e180e30256405c3e683c50f6a42b404f447181ee3a5c71080f51af605ec01e80f91e0a037c1a484711c9645d473c81050376073409590170f9e0f141e387ab1e261f5c9098eda88e303dc74b8e2101ea35ec0bd803d01f23c1406f80c5018e073c710810306923fb41a991711cf206ec80b83c5078e0ee478940d1a2e254e406885a108e24f2aac0cfb921b155fe04882e32095428688b90a1284955f61e8957b8dbe0f5aa7bd279076253daabcc401264a532a46ac4a511aa127aabbc25f29614df626292969b9319a43008dc885630ac4309937caaeb1d3c2df8784aae7184c1225571836e06d40dc811b00660364ab7c4370a9555b60f681b4aad71d341f1921f086d410e26b86fe90073df48218802aad313bca59856d235254841f18516aacf254460755658aa223829c5c6812715558e370917caac30794a2c5451803a5142717c5c7160125de4bb8e2f15be048c5c9555f8066008c0a3555d82ce0472aadcc2d1dd155661b983050f1942260309088aaaf094412e8036902703bc1888813041955567e78c1ca8f703341df4b5196a255544f74b51824604945a84b9189de478a522c64704d92806500947b024a048c5c84a01948a277c0948a00a73b4bfc9ce551789ee545aaaad5551526049c4e755558252048c5085517aa2e164a779c4f70b9a3bcc3a691750a890bb617882ed1d9d3a1e7488e931ac23a1c74b88dd07b60134a705553949a288c10089dcaaa3274c55182051571545e27b951723c1553e4dd829eaa9b3dc4144830726ad552e3918546983f153c60f554983d645c2aa3d277177314ac8ba91e0873b0e745dc554597f20e4454c5543aa7e55065ac8387072a2a72a9fc6710cee54f6603953b87162aea90fc5d5243d53cea798598aa7304640db5521826604e401b5335839a4cd2a4bc60b2a411f8e0e687e2a32b03c4a4b5075839e41d28abc0f1232924ce2218932925f1cc4497447188e2455aa15c4b3285506ae0eb81aaa22f12d488b427b890209ea627c45d189d539603794e4a6a712bc9a955378d76100a909c36b2425196e3a8865aaa6b065c4655499813652629ccc5a72731515e30594568bef15c42fb544181c251023bac3270ee939be01d8e6ea35315b48d4502985f640a259ac751166954ce0b99426a84706eca114f158d523c529f4c6b527d14a2e2d2928aa2831aac8a049078e9a241aa2ac6a928a92536277894c9bb31a1c6ec41fb81de07eaa0cc06f2831045e1a28116a79f1aa49e7408183020202867c01f219d4f8639993e09dfb3bf41e551838d3e1a94264918291b7236c153553181ee461a7f2c05d1fc94cd607193349dd712544dd4d9d846a3f624dfc05b07ca125420f48f781ca23da3c6c7210f19249e0ef8773124d133e2678d9d137d133e77584ce91b32364794546788021544a3352efa5de1d7aa97c79d0e2554b63a18fe8aa5749b497d5529850a0dba37dc6bf0e7a1beaa93c5a323314c2e0f581b49b634c2c30c462d84aa18b24c6c6b9064226326b9cdb11ae51fde11682c501ca01143fb552586ee05aaa3bc1d303a223228b2c0dd0ba21b9c8b2876d28ed45968b28596aa47548c06e85d31b99548e2e89142aa431b848be86a72a3f1abc17f551d8d0a18aaa35c47528d613fc0a0805f00ae403a6e5c6a50d3e0c0c37746fb9b961beaa8dc6bf152d54662d38516a62b144c98a52cd80be4b32a8bd1750a852bf61c38afcaa2b46241f655138a8e042c9dd55118d0e4ac2a87ce8b1c8205d46b6550d853e542e1828288aa130e2c52d550786a21c8c7f055058762417aa81d4f70f092c561c38b14a927085ca8053838d56524a456c3391159326627b91ac9063011c202883101411b0ea5687250d8531be9c18c6f07fa3262a80c32b07ad1dee452877aa2f712bc8bd54ff839e08223f1c17b0fc52a9e0918127154d50b607f942ca9fb502ca2c86dca9f71d2c2e494f98dd61e02a7bc3d307a2)) (q (ReplayFast.packedGroup 6 0x24f4726819f033615340fb8027121a0a9c3318e4f12a61cec7e885ab1c760d4c7214e4f92de01cc038836f255a37441cc941f134139366ef807500e601c4037857b1aa62394153829f1a96133a6efc027121a377c721c3951281377e4b7807500e20d4c1eb87290e461922061c56d1bbe030a71fd1790e2616ac9cb4d499a9235746a08d751af242e46bf4e3b80ea01c47aa4e378d6646c271ac559024a55e26eec96f00e601bc1908ddc8aeb15d4716c96f00e201bc10d81a09c2f167c8e34e11895e10a26f2c0b700f5377e09d814e9bbb096c14f4dd783a608226e9ce4f1c99374603a807300e21e348e04db780e201bc0cd8eaf26d925be4b78027070a256a6cdc07500e6182c370930898571804332861894c7298c9a68b04836713c40d947c38ada1f0a5cbc76d126522ae4558da31cd63da23e1c13b0f8601bc038819e8f8704ec8f387290a3614643e1873106ae1ca439183410eda50c439391df126529de1478faa94e70e24a84497587122c92499c69f0d4a0c0ca2648ab915624cc6cd483f961e0e5c54747c3867e479a32cc74d2ad6151a1dbc3b728b1150ea7e940b20ed0afe241889c847708ec32b829526b50a1e2b8821284ff09fc0df81bd1c2109fe6d581bb1ba108fe4dd87fb0b4a42fa11dc2bf0cae08eca4f89ba84770afc037808504fe025401b8087050610d406e86590ca60a440ae8295050a0a3411f93750476149c0f992390bae06741e7897506d508ee32c808504fe195c1488435057e025403780870506037401b823b09f6374c0ae8295050e0a14146823f26ea109c2a1854d032e06643e1856d107e07aca4383cf0f1225d66918d031a2e345430b839c907f05740b689751c4e29cc41f8de5069629e45cb8ba317322d5c26c81a91d0520fe1a5883e94e73b3475b8e891c7e3b1c7658e7101de0ba42598fc2907f30ac5398a7514de29f441f8a76985730ac92883ff24f930ae7538e81037638b241fc4d907fe20fa4bad54312ea23ac6158673181908ee11d85a113750afe13f82830522021c04286530cae0a340378435224e00dc06e8dd71b6e482c15f823a9b6f1a546db4dd78cae375ca8f917c9baf194c32b86a69ba704c49e583529b8b025c96b4db5a9d62e2c1fd8b808a7f14fc6f480f31bb914fe07280e71e090a1e2b98fa4847f08fc1438285047e0a1c1f18055052a0a34037852f1b8a36e404480c521b50a1e02a948307c610dc29f853701b603240448163047a0a2211fc3e3050e36d47b8843723b243b406d8289047e1a9a6dacdb500aa0a54146806f1b8b0f8c65a86590cae520c277856d1b7204cc11e9127006d36d6148805529060f8c14a828d00de022480080c101923ef421b865304fe0dac6dc85271b6936e665a91b71c8e1db4854841e9b6b0f8c21b8cb5006e13ec32986571f7a520c2a2850f1b6a50fc80c8db785be0bfa6dad4870b2932d6210841d167b1adc85449e18f020f0a143c055050e022402a827d29060f8c14292a1068a0a546168755051a36f4815911c850f0f8c02a948300de030406493c7086e0a1c3298b368947278400884a2947b02340498dc48b1b163426183f08d27178434946cd964628f425982e90dee1b320fdc4b303f52cee3aa85471dd21ca459b4b399ee6147259bcef127a52cce41a882d081113f627f84fd006d2cb66db8e571b72121c7304b2389661bdc2734a7f81fe0f3419848898e7a222250bc49b230d27fe302957691d70e2c1c38a7e919b1a2c15448b982f243a244dc89b03aa073c0ed8e669137226c0e681d71c75226e71b8e348fb33dc435047d7a6a646148b3471f813247ca361c08f208d1a4e25680f1249e43522c4d55b1f4d15e62aa855116450efe034806b1c850dae037805128dd08ee0d785cf23c106ae1b5950a823b06940f280fb035616ac11d8fa10442066408e830106120efc27b854488f319bc3458f3c877f1c8438f8595057f1db4350423b834a3ad20d5c1a51f7601bc4ff818d023a03341808309077e08ec39281aa847727fc0d2811d06020c241df823b04364d5c3618199031a3eec35087690d5e1aa423c82bf0af20eec2df927e8af303340379559010a2ef215fc21b0b3a26ec182830906020bec0cc91cd073202142fa866f0d1616fc79e82a10776091c7f6826f045615e415f85968af319bc2bc8d6f166615545964579966e2cec59e9051167111e67cb857907750efe308847b0d4d08ee0d289ff023a03ec0f2822507660eb418086c306124d5c18282fb019a3eec0cc91cd031a0e6411d876d0d5e1aa434986a723c216348e883bf00de0694616866f0d16151c15093fd272a11e479e43bf937618c472a829b0836198c1ab83bf08f32e7464a8bcb1fc6233445c906107264f221dfcdd3077e3b9c6eb8db51c2d0efe44d8ef684770c0418480cd031a01bc3ec86a10d4616240d5c7270c261f5a08ec18d1f7603ec0f2806f035608941e6811d01ba08c63ff8960823b01bc067847922ca0f0c11885990b361db426586a30d3e1c9c38f8611023a08ec1ba423188f201bc39284ff09fa1e3411d82310eda1a9211dc23b05fe3ec4357804f25f106ae07d81e500de086c0d580dd11d60efa4ffc0fb03ca0694a3241ab88f206aa403d47d13ba04a44ff46938e4a1a4c2cc47d986120c048cb876e8faf047404280368b7b12cc90145979dfe) (ReplayFast.packedGroup 6 0xdec36fc72107e216348a141a98836301c6008c03181a30242008739127a519c4a08c0507e21b9c81a412f83523fbc1c0837d035254f420083f3025e31ec64784eb0eca153431f886111224cec276412f835254f4200841b025e3e5c2b7858198ea135c78f412f83521d0c3ef812f035254f4246c95b07e60e142758401091a3e5c19083d70be616a2246cc3916be18048f494bf06662efc3a08adc87e710046018c0b181230ac44988630c7e15347cb438380361d0ca81940f06560f5c36f85a8835304bc3b5876d03521d2c30586e1224e558c3958f8d1d624c241428293070616a20d4c1a907032ffc1bfc38b156506a60d4837d98020c7e1c58ab483531a2c337841b06fe3e34a9e84011d020df40d484eb08020c7c4b7437f8d1619bc20d837b2a7906a660581a9157d0dee1bd837d98060e2c55b437b88023a042758941127a0c7e0d4837b157a1804276831f11150dee1c28aa2863f0df41bd87951e921ce43a083b117a504be097831f0e5a1d0c9b3847d07e61cac1998fef06fe2ffca34899686ff25fc1bf8c0328d2260a1bfc46309d60dfc1c08401091a323c3b286010a9a1c5431f874110c22f4444893b909d912362008f970a9a3f7431f81a910c222446158abc870351a44ba437f89d6301c6058c09080219943008c2b15ba224c3a0886317664ef431f431f863e2ffc1c48b1d0d5e0e1c3b7873316d10c7e0978f8d01360dfc3a5860b0dc24c2490e866314ee0a14149838107060c7c63a8c7718d231f44ce8bcc863f0c7c4bf43818036182c7c686e12612487414982850e96026c0a686a11662130c3b480330f06276ca76940b06ae0f5c34894931f3a4eea18fc60b0dc24c2490e8293050a1d2c53b86630136118c34a82ff07062c7c1c08401063e4c84246431f89d62134424885f10e218fc2c0854d063d2c7e6038c0d176630144cec73b28cd0e0e00d874b24fe53ec3c1957b29d90dfe0978f8d083619bc3458383180631dc6348c7d18f24e7c39c8e8128ce0dfc63a8efb0d3640d21c1c38312ff300441dc389133a1abc58f438392fe1a2c337841b09d620ec6058c93191e322c63787390c023a0477d838315b920ee4bf868b0cde106c41d84011d023bec1bf896f8802302449e8c2b11261d3495a8540907725bc357883a92ff1a544bf8c01133b0e1c8d88b6a92ff1a2c337841b12fe20ea4c9c401181a21fc604483b980e0e063b78733070e2dc2097c12f070251a44ce9469132611944b7883b12b710044ad89a198160e245944765991e18043b28feb0cc62f44a6583390e8240524adcf970a9a18fc430889118561b3e6048389164d1a4600d940f065655f21c0c12f0d222674348846508360e044c944658c161b8435343818cde1a2c4b7883b0ee213ac2008efb12823a047ac8465127a0e041c18f490efe1a9c7b285ff0c220bbc56e8c2d1eae18ec367842a927b3034604873928ce171460246918d5e1a9438c876e825f24f4097872d1fbe1a443b7412f927a256c097899d97fe265e1c48b1c825f24f44ad812e9327300c4c1c389164104be09788c58e962312097c41b0cde1a2c4b7812f107730041c48b1e825f1004097869120ed1b3e41d86ce92df25d4603495b8d5e558c345866f12de256c5ff496f8d5e558c345866f083625bc357898312b630024c3c3851861260e357897f880204ba4b7c68b0cde301c4adc76f19fa0dec6934953870a30da49ec301127a1da4357874d289925067b18f590afe3a0249ed0fd08361dbc38c869f0efe1b84337868b1a6a33f469e8d2f0afe31dc9cf8c68925b31c49d08c8c921b04dc2bd48e58f161caa40cc3370f15205e1008a2c8f17006c86347458b7e17d2316c56d2399189600d93a68be3168486945e78c222cc22bac74d23c24fbc93b453f8b3a1534779434d8b9a15120a7c01b0c590536370927e80eb1034a8c40718c161abc35382ff0e89009e6c78d428037009c74a801a804f006c0a685ab004e053c71d8350804f006c74a8027003605342d5893d069a179c29f807500e2254c7c487470a9638ec4c184e909ee0d4c4c3811f0a0e16b442d89a112b60ce46cd89970e821e543008dd913250d362f385750a7e091c00d807500e23a547c48747029a16ac2a584e9004e23944c189531282049c9ac88190699179e00d8e95003637440a6457591ae006a29fc54d23a2006a061c3db080901ce1ed88268037009c00d896f121a0c84496406f84360f4a032c26905bd009635685a52361006e2f38065127626742f380650b4625bc039806f004a006c061854d0bfa086c09f91b1054e0a7c3128ec5172247c434540c38bce01942d1919900ca179c061824712de01d4039806f004a006c0138575027e0f5c6ee82630be241644c98f071e5635f479a8edd0a7e3e1c17284af0f15030e039806f053d01962f38817018601946db4817933a179c01380c3023e24f4039806f11ca0a9c14f855f0cc6091c72789531eea22dc40b834d24de3774486892d872e24b22f3cddf004a006c2f381410ae238b22f3c99d1bbe047c039806f127a390c7268983054e0a7c13185e70aa2198c6a5899312a61cec3ac9467116e25fc42e8fd72aca261a726cddf1c8601d4038806f1c9a133c2f68d4b06a21ca4aa54e4d92de377c7ce83d69c87009400d81469ba316ac6e84ddf933a01cc038806f1bbe))) (q (q (ReplayFast.packedGroup 6 0x6c2a1400f8036003a4a1c01b1951250600d9430927b006c912492d80362ef2481c01b2335231600d8966915b006c855489380364452445c01b281521fe00d8d988dbb006c36e487580365032438c01b1bb5217e00d927a909b006c9e547df80364f1a3a2c01b27291bae00d92728bcf006c84f45bf803648ea2c1c01b244115d600d918a89db006c89642598036096206ec01b01b900de00d803688cb006c7b943f1825204944f943818c224dfa1bfcc9318ca24b44268c84865f10045594071865e01c41c08a730da636b218fc74d2a8e3bca038c071063e1684232838110b629ca18fc31f00e217341c0837f08ca235c2df83f108023e5c268854d0cc6160c2ba8a31157e04942858861112213b22c1ca2d15720494abc860128b632021f8c46507e201c2276c4ed0b0514fe1c28c3c88cb11941c080710a7e1d02232c465063f0c7c1c0446580360cbc20d85bf00e211942f3899f18ca324c4968c8509ae1bac7ad85570e9a17348248f531eba13242ef8dcd042e3a92375c01b133e15ec3a685cd20921af454b8c910dd6524c6e645e788ca0cbc2df83810e8a318c64193030e1e19bc3a5899b10be179c39d8bd08e8b1d142a8838b15711d161c587de88cb0cbc2df838100e21d142a6846518c6324c5dd885f99260e241c3883f165206945ba47458b3a1d12232c0710b7e0e041c58ac10b3a11943efcab30f2b19c43ca432f865e0e022dfd53b070316fca9683808e231c44a6545bf870230046038071181616fc5ff85a10fbe2d3442d8393161d216e35d90fc8fbf30042df853f17fd16fe3a187df07e230142ba854d1fc115d620091cb110222848bc93810e250fc62ce856f0e890e0603883f107021acc201848c870301c460383f1070230346008bff10b616fc2ce928124f225642ba485b980a4f64387866718121b64824470f8802519c386870f15f618621f8c07107e2123429fc7330be10fc61f88c0d09d230040388bff0a7e173493c484d89ae3d6a29fcc0d180e2c7c5d9873b0a7e20fe9aa92c887e32d7c5f88071107e54dc1f8483f980201c45ff883f071e52fc58748498ab21e5241fcc07080230342748b1f0b7e21fc0a68c0886fb4f6460640718dfa01c41be86b310771b4c19287068f3f182ca0244658a9a45621bec37d08ca1e26605838b157d1d961c48afc88cb119437eca73107d1b7e1c98b4c88cb0fcc23280710dbe1bf43a0c38726311bf6038846507e63e5c37e86bb04b6477c96f80ab22511b7e54786df0e430e545a646df8dbe235c50746fd8642477c0ca83d68dbf006c4ae87432a060ecc1da84d10cc63e5c2a6872d0d763e0c6028a8f1806500c0ff886110ba1e7444085e90b564cc435e86fd06160f5c373918b04b652f22c1d45b191d11961be858308c9179e00d94f68b07160c284c5091819160e2748581aa760e2c98b44e9980e19c4605446587e601c4a9e846509d214261c58ac089d301c41f9953d08ca0e2c55b838b070e01c453784e90a0b1d3ca8244e98e6613ac1c586ad1f062a1455c873b0aa21d6445b8873115a180455e956327260532232cc0b181a300c2758465091b2d341ca8a8e88cb25740d48bb30e761ccc3568f83151e4f6460292270eb2047c0e288b71fa222341ab85ab048e05348f78c0887e70cbc1c043f1871e2c3a197c38507162a8a038c32f2a5a01c21c1d13f0bce3c52197c071065e316c5ff8c59070630bc1f886d9071236b458e43f198ca318439c8c5f0c0213aca738bc907e216ac43a8ab287e31b4c86f4383870a2ffa197c0710706006c36986a91206241c2a1832f0e0d0e0e1c1898700e20fc4340837a87e30fc403886d307e630f461c87390cce519c81a8c3487e70e141c143f192a60e0e0388c071802300c60684010702300436994e70e821e7c5d9438192862fc2155c11f23bd06a600d945c834b198c097c25b06420d5c154811b9f760f5a038c2ab06fe0aac18f8071025e06a40dc841b0702100408d8c7b18f230ac44988631f2e153428284e92432160208dc381080201c409781a90e8606e40d284eb1f2e153431f885b10e2160c2d59331258a1b9c9f68033023655ba1c0d53b055701c409781a907e22ffa0d4c7430e5a516c30582ab03da481c395412f80e204bc370860b0e961e043c181f305564fb490380330e562cc43b4869e825f0e04097831f00e204bc345866f0372069420d87710352100472d838307e60e2c55e4383880231ec647838309d90fce20081a50ee230ac44888bd07064c7c63e43839126218c445887109d618fc2c1850903ba54cc3ed8825247e3d7a0d4d53b025f301c4c98c0080e304bc38d81a90dbe0e0ca2d86e12ac6231423280710d5e50a47ec4383870206a41f8831f025e1c940d486df07e61db435280990d3e1b9c1f8872109d254ec2008383191e1d942a6850510c222443ef84ec87070e0c1f88c3307e20e14246866518710fce0d483f1107606a409784e907e610043c4946912b63e5c63c854d15f630aa3c4c3f3035231eca34895a87e704bc0d483f10e3621221f8cc0707e630020d4c12f0e4a1c840d486e107e2525c330853302990fc6392872107e23e342c680db01b24c243c4828513c121261c491a516491e569aa92fa8e8340d49ec437ba43a515c7c6949683530e04345866f025e06a418f812f0cde1a2c0d4841b2a76) (ReplayFast.packedGroup 6 0x4ce42748bf18eae19d419c412f8eae04ba5eac28d06e92f4e191808705512f46373847c979b4f0c0a044e98c5613a25dfc4fb16212ece2e285f8975b13f42c94b91a8f2329c2af8a428c571d5439787a10cc61814355902b22822dac315932f04ca25041f3893284cb099412a80368c1304440a240658d720192303c6070c12147a3a0c40f0e8117062e085f896d71cbc30291c296af07cc2ec415f875e057c1b74b118eaa5002525caad03fa08045254aab8cc6448254cc6070b112926a5f8ac2947f0e2c55548c9872a2a6240dca490aa228fa274c81b09d20e341c28b57297e0e3c58844e989d22fe41c38b61297e232249bc38d1759206e40d86750cce24dc274c4e9169b198c58fc32d21892c76277854a904313c42cf88209637031406485d8961f1cc4278872a961b014428e4ac3a9ea0e441cb838b1619238602b82de86d31ca41b4854a8a3f04f447044158b4e105428c8517081a265a20ac5a709e611944cb84150a3d2a3e5478201180929b64a68a6c9037206c2744a6d883e2e4248cc7690e15206e33182850ea62462390c32514d913a63ab866f0eaa206c33a87570f42198c1428b350e4213a41c3939c956704340db4a9d870e2a723f4d27909961fa2539c4cb05fa03724aecbeb29de059c53b48e1826a00da3d1c7a314f20e1c54c415b868a056a467c38d174123261c48b1a90e70b9c91e481b90362bb433b8aba903754fc1c58c228f470e2c1ca8b568e430cf47f687210ebb042c1ba47418fbe276a390c74522a916065dc854a8a7f13e44b343a3843a54021c1c60b125d0ce60978508855704bc29f4213865a1c220d2c1e5119e0882097c21307e6257419c81a5055604bc1c1838b180a157c50787c30e410e0e1098383034904be10983f312ba0ce40d282ab151e04bc5b587c30e8104be1d195270b5635bc331812e87ab1acc385412f8712296c0978740855701c4155838b00e20aac7f388bf110a22d47bb8383180a0e5c58790951806501c8e7839903ee0f521c1c5a30e62476a1bec56917210aae54787a30b56549c1c1943a834b084c1f981a505560e2c600837d0ab2283c1cb94d9161d0aae55a8a8f0556156472494d914e5069619c895d07e6084c2c0838b04260fcc4ae83390b023f9c45f8885116e21cc42e8c0718020e545a68397161e1ad43ae8c05034a2c7c5ff8403180639ec8e781bb11c11d76a6c8a0f024a500c2858c03080254dc5ff4581951e0e8c3ae86bd1b5a29ca19cc07115090aae9a18ab484e311ec34f42138a122ef40388a8507e6257439d82130f860aac539838b06720e8c55d931720c222d440d86af06c209c412d848d86424d1c96f42ab84261f0c5478a0f072e2c3c246855f05563012246c071150a13a410987c3141e418445f8885151e0e5c5878c0b055630147f981ff0b5a16aca3a8c0309de46b45ff42ab8b46469a109c2130e821234109c509055601c4542895d07e6084c464838b07122ad455d85810a9a15442ac8ab91c9216742dd932a8b031cfc41f8ab30b421602464c07107e6301c6008c0b151e23243ca839717fe54dc58745818e6646c42f886af1639084e284821305571604274421380e20fcc155854d11920e2c55a92d10ab22ae41098e489193153460093d90ab2283c109c21b00de0f5c8fe85c704250aae0388a8512ba1cec15583a314e60e2c4648ab5157650ec41f8ab3157b169494642ab92ba1cec3ac88b710ba30045478c03072e23841558b0e950b303c1c58ac292bb2a145d946e58dc61b9406e490f921e2efc4878c3f17e12546371929b098245f2487d567073625445ea4071921e54b4038476587da3eca038c0710a110e0e84a8a7280e30fcc4ae807128da14143b2407180e21d044ae407192ba01c453943338da61cc43a684ef19821e04a23838280e3243c1f98e5f12ba2a141c5873b07e601c455e87c31572274c7c588b50e9a206c1994a8587162a124aec3f312ba06a45d98a8f0e422af46028a8f0e7625741f980710f86283c7c588b5072e206c587874d06651b7e3b286de921f01c44878bc98ad63e5a5dec7410919243e4878788930715d416b490f921e0e2c1ca8b4d121e0e2c606953d0ce2243c1c5839707e62c3c4ae81a917661cec3ad88b510362ef43a5833384b60d441998982921f243c3a08a8e921f54f496a8ac1121e0fcc0d48a850e761d6c45a881b151e29cc19c8bbd0e96260e190825b23be260c1eb8fbb07323fe414f4bbd87e61a2c0974bbba92627ca5bac4ef12cd2dae56089d30abe2ae218fc5cd063d2da618d8b5f8646037259dc5d501b92ce659c88f991f2120c2408de291f33c742438de6804f009c47c8481090e351259ccde91e66121478f4b3792c2222a594c74d0baa53e2593c56b1fd51b7e36f8b0e8a7f14fc6064b2583de152a590c68b15fb0a9489582a095f70a941508055225513a62748c0c95bb0a8485282a4957f3eb41544abda51201c2483c3f126790d56a7783548a87241c2a148ad865622b200dc01b16711c7e00d871e952f006c6e24a7780362cea4f9c01b281d13f600d84fc93b7006c59b499f803655a24cec01b1fc9266600d9556932f006ca9049938036460a4c3c01b2a45260e00d950292ff006c91c497580364c4a4b7c01b1331259e00d939a92b7006c6614959803649024a9c01b1fe11b5e00d86d68a87)) (q (ReplayFast.packedGroup 6 0x38a26afce0d087e383a6adc17b02ea37ec21f8dfc81ab357c6cf80d51ab5361e6328d8708aa11346d14d879b2a116c7af4d7d8d661c2ca47870692df1d4459a896f12a518be28b876d0c5d0dfe632837e99f733ec6f84d57a2aa0f0a1bfc12f06fd31966c98c65089e11446d34c659b42115c7b74a4d9926319426b8c84946328c451484d7145928ee6c384391b11276645589d894730e5c56044d59476293426a8a3896572cac6b64d559aaa35f46ab4e678c4a0ce2730d04f20b535660d2862500e1355e6ac8d569cbb32341e74e5b91b20ce272bcfc107ad147e426851e9477134c26c8a3a9cab2bbc19c4e4f8b4e129a726c29d052240ea724c09b08e631ea631cfd90d4e24f41eb491f80e2247a0bccedd02f23902181c41b08420f9435688ef0c220c0c3524b378d5e4b7a2e4d2e70f7a03846f4459d8b3a2cdc37383b50b922782630cc610c6a18dc7984c619dae18cc7714c5f9e723c8c2438dec923f319c6318c61123e317a2ced3f30f820f0c87b859d2031390e7f78d6a9c774e0c438911a9c5b106c4389144941f283c1c589d296573b5c2228eda93b304bc59549d5a94a1a82181c303056927364ee89d913be27344ea873b1f0937d635086a301361e2a6f9c8ab067137c67dd83569b273d847ad845d1b25354e02f842081d7354c07549a5852e26941eb83d1010e3fb410892290e121b7618486dd0785379e7538e811be640bc6ca4ddf86a20cfc6b540eb865a1bc41e280ea9bbb11446f44ddb81c6408a160cead1baa0b047674dc58066008c0a04c91a2520d5a646c0c701ae088231cc6b7081e18e2638cc9318e232446468dc518c92cae56083971655374601e803b1b55370e153950b07a126c6074820c915726c44554d7d88a210fc72e4d6baa1a0f42685cd0b08a211746f94d0b9bea115c6f84c01834a0f4237fc4d90dfd2bbe6e88aef08ba113c6ba4aef9b02114479148d998022bba454c29d02360d5a312c8d91152370c6bd45198a2610346b544f58b4e13d4a8c8519081a04d42e08624984b08b43fb8d0a95df360479c84451e5d183e1e992c507a203fc85d460d8e4e1834307851f8a3e0d4a18bcaef07163092179c4d3194103ae79f8d7d1e0e3b746f582f301d60c5c89b48a9a5a610e46ba47c181b61f0237fc8a90dfd08a61a8835300ba08a24d2c193134930163138c049ba33ce46bd84571e3d09a64d1826917e72fcc1ab4c2ba64a30aa6e6c1251b8b199430095789207240c6dbc7df245d21f643e875a9b3701c45bc4d99860a365e1838782869b13dc3a6834c8e231c44a174d8f89ae1c4ca3a91790dfe4dec17481d320492ede04c809505b90b6e35a8099012a2edc16d4d8d8182033419847ad838a51d218cc7ad102a0c626b7c265123935ae2e08352980b30141a84d67a7b630ca4fcc391071a272a4fbc9f70aa227e258cc1ff1631352e0fe8aae998715ec9dd4aa78822213250dd2ed154e286a63ec2e72865290e1ed8cc2900f201ca3e8a429677175c59d4a6f864a1ad430349079ee20a7a1f8c3f1120e29ba17cc2f905112b9e9a382de8c0f0b6416f8f71268d104e8da84130c0e359a557caaf040a2b9a2e0c72918f916762ce85c09533180c54c43698e460da2387c5510e1d2c8e0798b2285e312c41784cb181e232c2654c0f119513516074917a8c13143430442878b8e0a1a53fc2fb14fd34f63a6921e947b023c51e4d3589e64e623fbc2e50fed25663aa895897bf12b45ef4d278b4251aa67ec4c929212fae19e8bea8b7b0ba42de4cc3888a5382660c30b29e132ee0778e988b73074c6b542f183a616e2006c2f10019282622e8a08996312bc8924ca983a64dda597c57125b515e69e493cd0af2156c5974ca7a19e0dd25f9c05f2251283633e937493a327441c88385139d27464e8838b14192be633e8af8954b329c5f9838b1549329e1c883851521327e141831b053d2f0635d80a9257d291e3a88727193e2132109d349234607941968681042515862aa8561148d2ed61ff83fd1821253e4a78bc107420e145da4ca58e6629049c2911c91ef023447b4bbb8baa2eea64fc4330cc1323e39993db12cd322e130805f06ad320e28f874506ad31f619f851f0efa2132509c55b0ac2284a63dc84d18f513d639484f509e61892607cc0f269d28feaa28385147d31ee43f80310c492eee3a68bba98f30b448ff46918e9653ec3484c7784c2492a63ac1ff233e51d2634c9bb2459068e10d81a2987f0c847004c3d83e230d60f78784978b175c86f4b13973215445c542a393760a8a54dc38d171913fe0108251246106be27f85d3035e166a532c73b2695206e652866710350e261c48a6507162c4a1c4c39707122a6a58bccb10aa232ea40dcbc510350526aa481eb02920d4a584cb09162d30ce39483412775170610a85c08d9b03cc3664927897e249a611c55915a90d5619f8354981f0e549944c0d87262722605c395070e2a6a410c8212399302649d94b914d9301e7ff8c0588220cfc28f4b758e622dd24d8c9b12196365c6c64c01a7aa35ec2258f28967b15b420a46d9932e52ca2ccc4ef0b3e164c2cc8b0f0b9e45c2109c21318021b641e14af984c62cf2445d14d0b8a4a2c4454a578b3a53ca52aca5707120e2c1c38a5494af301457c839514ad30161cb839314d5300e1fd8c9e9803031c14193aa97ff) (q (ReplayFast.packedGroup 6 0x31ec141826308e31a2c72d42839bbe18e418e868b11b504c605a80190506094c130813106a61c9c426825b0827534c1fcc473228904c63a88733069e25d44b381310af6544a141caf906721d441ab83510e521c9c1a0833f0b32330c09b854117760a0c19093f31c5a1892141c29f079e0a0c8e2425984b2258205ac0b50032169c71b84ef0f861ccc91484f50a3214b448d813507120fe44ce834f07d90fe61a88413067e1a2c6e1831d11b50e26219865a84b31aec48a40b58032169c71b922909ea146405a838904c609621c4d22909ea1464209825986721a2c45540b5803248a427a851909de196c306847307e9006600c9155067a1d5405a88d70ec64ac4075c229274502d600c80b5067a1d5439983ed29923fb48aa83a7297e094c10892a1185a00ac09a84fb219e0fbc52f40b580323fb408f8755067a53248aa80eb0e660e9ca5f82530a0a02d4108868b0cde09643e194c72986058c8ad83991fb20a2c455837f0a9a15e453b85971336260426b899086ff31c41c48a852602268212cc019074e03ac108866f0d1653247f68259028200ac380425980323fb419e922f026a09641bf80c1019608821bfd4c90f15096600c915504b20a2c1eb425980323fb409a833d245e13bc1d380eb297e24bc8aa80b50a0a094c123875529921ccc1b883af1032247c12c92650bb2033c4a18c5e84b3144c62f4211867a0a14a619341070608a200cc0eb042209641bf91d10a4e14bc3a387610ec6235c3998dd91fde0a6412d8261083647641eb83d1016a3f0421b803307da0504aa481a500e2006426784d507f248da1bfd1d10a4e1d1c3b0876311ae0d5c894802312921e044ae8fef086d0c168fe83d284b3096410887470ec21d8c46b8dd90532106c1eb8d5907a1096610880eb0ec6235c1ab9129004600741a887270e520d548e887471fde390c18e832b06420ad412c860f13e60ed42ea90db0a9509663a388d712ba03747c789d520321db42e78580842303ac1829229063a0cac190847104b22764449826304a6098414c821107de35541bf812f147215e21f7c7330af6289c1f7887e84230d3c42683390862355406e857b0a5e08440cd4893a452224a4ecc305245209644ec825304c2147c1f18263053239524ecc47104b20c1418e922901d6224e1a888db06664e0c345425988e20c14190831d1126096446d82630836276212cc89308e20c14190831d245203ac39982990d160d5c1a882590e460d0419f944d198604dc71d45418a82152a497c8ab1b0a17b2449c305063a11c4075889311b6098c72d48db86a20a9419f8288912748a414c868b06ae30149c14471a4520c1407584710866196c44988db04c6094c130841b067221fc6c348dba4520d5c1a89413109a283409b8d870671224e91484330cb60c74195843501ba1d4419087330532191c1498cfd06ae0d445238729026e51342bd90190d42173c3b695168cb718344978341067e320a238c4710cb6224c131902a9127106c6f9465b8cfa106c7334471a4520c14306892f06820cfc641802308e20a2c14c889288e348a4306892f0ea21f0c61983570a262834733430581d611c432d830523720ce420d868b15dd0c166ef826308361a2c46d82a7060a0f3c19c8f9d08a5196e914847101d6196c1ab83532372098420d8339109a10cc312465ba4521ccc32d805d069e098c129897512ce04c42bd85571aa20dfa32dc75106a20aa414f87290c9e0f5c2cccf9d276515060c5854088e303ac5ba83572372094c19c8c6506ae09849148353109a10cc1a087270e46094c3e18d49051e196c45589410b320f447b68471163935261a987c3148e0f441eb86e103492dd63e180eb16ea0cfc1a7829f1a92542c72e82889a9303ac5ba834f027a0aa4914884d0e4604d427787c30cfa10cc19c93bb0a2618925bac135027a48a41a88fff16ea323e1298c658d16370a075cdbb01d525763e08fc107a503ae19680ea8e030cf4399857b12b919661e183530e521c8c83143c3a03a3e742a4433399164f6a075c73301d60ccc8aa94c3051e1c2c3b691da866703ac1eb83d1042e397c2a181e504270f0c18486a90e0d03ae1e883d703ca088406080eb0af6084c7f694c9067a48bc09a878a842703ac2bd84ef07ae32341e881e50e660f0c3a68333047a084ca85433387a20524075857b07ae079464683c325e20a7c12d8332899f352400c40eb87a20f5c0f2822101823f0439980eb22aa3fb4a64833d0eaa06a42678f9b02ce13bc917899d07de20649f844cf8eaa0dd41198a7712ea0a3c1f6947f27bd03ae1e883d703ca08840608c8d07861d346c880eb1916133c6b38352899f1d34a0a84ef026a544c647865881d70f441eb81e5191a0f0c6c8834d0e9a3f042ba8d9f0aae16a44be91b10672319426787010d0247e401a80330046542c0a080ea9b3f13bc28b85450eda36567b687069b234074a08816a9b0f15ec2294d858a2650526b4cf5108a23d1a6b2c647144d35463a88fc52a2503566d48d5101aa35a26aac5ed2202114e6c38c6508be114c22c8d909477355451d843f08a23d2a6aacf451b0a11147a1433b867635526a7c60b0a7d0cee6a78d6502de0cea1bfc41b06fd364e2408c5c8a7f226429f80369abf476494f91ae9ab74a5c6e54d4f82e2356c6af433b8676353a6c4cdb31b5e) (ReplayFast.packedGroup 6 0xd3e297854d0776088c1d3834f0c4a13d41c28a8f1d0d13d661b8c2f18722a8c61d8dcd18610e9e297852b27de15ec1dd82230d061a74497920d121e0e9c7438e75037a37821d3c223074d11b612d8a6f0d02505a212c31f23d21ca419f91df027a147c39187270d5e109423644d58236400407e948c88db544c1f584310866372a212c31f23be1abc28891b0880736ec2bd43ef921e35cc50743c3886e4a7c8ec80db04850e9ea1d95511d410dfe35493cf0d3d0d5e019859f08f653ca1aac0d7018a0cc21a9ca4b14410d3e4ca8a3b141d0c7e0078ac2860b1d34373938686071c9c1fc884c84b30ad44ea425388f6295a109cc1507162b3a108c7230e5207cc59241a58c2237d47d886ee8347156452841358aa6294a043c4011965003e043800f0746046c3e18e010ae2086c14b8291053a0c741ab8351136e48a456494db0b8e2b7208dd0e5011201441ab4087810e468c0078fbb19f60d5c14d89a4810f021c00783210236477a043c00f026a0a3414b805312c20a6c12981a306a61ca43918727109a2cd40d2808707a2084421891d918c508461eb8fa11f3e151a0d2c00f052e33ec1eb41a3801e04d414b811a826b003c1ab8fbb07ae258409a8351001e0d5c028884d067e1c9c391872901fa0a449f98089166a065c0c48ac90a8e2eec8fd91d90d4d04d6454800e81d71ab44ea40d58b5a316a05ad0ed0bd901be6018cac804b328c1fd8c9a80330ff41ff8c96801f00640379155067a02d470083d107ae0ebc10e94bf004a03544be800f0b4608a206ac73322221d5419e80d517d608a401984fb06ea1924147828527bd03562b4837d20da29b2012c06f074e01bc8aa8755067a006405a80d506ea08cc7f683d10732380408f94bb29923a54399828f050a03ac5f58a41006613ec58880250a9a2bbc1bf40eb8e660df409a933720da4a8206ace0122aa1d5419e873302ce08a4277837d245e08e44a18621004a514205ac06f0eaa02d41e6905e816b01bc00c80eb016a15c496040b58eaa0cf48aa822905160dd2007c97d0d6210942f985ef0e0e003c2a4406f816a01bc00c83d7043a0854201854304260f4205ac32d00df02d412d80b5003225840378e0107ae08546c880d506a61ca43918341067e192474a82630e8a10cc63240d5803201bc4b080b500ba38041eb82151b223a54131825312ea31943a881a480df2584108801900de15c40d1406f80320d4c1d1831d016a0d043a2806f079a5524131829905162cd48278247078a3a5419c893b01aa106c2d28bb30bf2171c8fe40d58cde114c45585270a5e476475780d51bce27346858451127238ca037c7230e5201bc1e9821501ba36442188648842302d402e834f12c200641318211079a03ac12c8ca508421d3401991fd050e050212cc019016a0a641318e951ca9084614c831d00320e8c131805d1d2a01bc1e9821501ba170ca9381410066108472a40b58032084419080b4842348a41a887230e520d5c1eb8ddf203a06961e18648816b006418e80b5079a06942b88b2f034205846ab41a5803202d40a48eb5079a0c741d1922906a20cfc39387230e520d5c399802501d62f34011859d0d22355c3e085c708fa2e5c2fc40eb8ad247da05ac31d06ae0d4419f93f300320e8c91487270e461ca41e9901d042a192406e843523b210c494f86a6803302d446b87470ec61d8400c9155067a03aa00cc0b51b7602d43a391d111ae006410881a520de1684236831f177249dc2e78259191a16fc6004259860a0f5a0d2c0b51bb202d43b188d7003209640d28c8b17e6094c181425990b6096c35d92df178252a20d2c0b50422474446b8019034a183c1d983b504b20f5c72b8575094247646ac4259a4521d1c3b088d706560a6406e835706a2175469e90db1b49069691487470ec21d8c46b895d07de32340d286ef07a20cac14c85bf0f2608841ab835106aa401412c43efa4521d1c3b0876311ae0f5c1e9831d06560a647c791fd229e0d5c1a88355200a07cc12cc7290e4e4fcc250920b0a9508467f780b4826328440ff8a92816b02d4a5f8131016a00641088755067a0e9c39994c9223a45541298fed1cc20fbc12c89da87df026c25042598c221c9463d878b0af62c42108c0b5067a53247f680190b4e48bc09a86ad122a1e2a098c211016b006409883ef0d6602d46be83d707a2079412c91d909aa1c2c007870689ab03dc2504471983e306a201c90b12c10fbe05a82591bbe098c6474259803202d412c813108660fbc1ab835306821d1212cc099012a25844a2825887df04c405a83c38e660a0c02e834f04a614fc3238653054d0a0e154864f053d02d609880b500320fbc141835706a6413c1a0833309420fac3a24283803202d409883ef05060f0a1f7c01d012a026c4b084a124ba42121e1d1d9064245441e1826304c2421425043c3a3b20d4419984a0850704c421a8751016a00643998af9063a0cac190833901ba454414183511482094c130829907de114a141c01915f20ce409884330ea202d439987290e4e0ccc426944d094231dc2bd84530c96482c2d085cf2a2d04c600c80b5245204c4359840323460cb49a481e507860d4c39487230682330c32c8bbb05050f0e3598d9507850a0e3e085d8826302d4914813100320a0c7ff8470899f1a2c46c428386821c8c3948cc318ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c1a082dd178217541a891df0e521c8c393833f050604dc63d8e49060603441ec859d1ee20abc06e836b059628f434582f9032606240cb866f077e128419985531d923aac7768e851bee398c7b7822d008a039c0de809f020e42321b5c5d506821d5c345844685070c7c12d8351067e1c9c39191df05ba52fc35792c70e660a0c2cc82f900a20dac181912908e610341658e4e8b3317542cc4283863e096ca5f82828bab0c7ca5f86af107601322e1c03712ea042c2a24447863e52fc12d82a11ee2111a16ec31f0b860c942e1831f04b60d4419f872723be0d04a5f86af258e01343ab85d5026e31ec2ce8b690bae0584564819705b917563ab831f297e096c1a091df0b860c6c1a8833f05121754648805105b9175618f825b23be0d043ab813d1641052623d81488b870c7ca5f86af04b60b7c28b84468b330d042cc459d88ee1b9c34f45998eae1a2a2cbc6af074e1a94350802317a1103e899878086830c7c35792c704c60d042078417109a47a21a0c31f04b652fc30286af04c611b4963804d0b02017c1a887290e460cfc1a0954d10e246bc373859700ca2da42eb85408293174c3c281490b35019612d954f00c9165e18f826304b6160402f86af258e301c6484581a3be0c7a2a1c03f29350fd639983f526c909c66fa80990f1609c401b41fd840a07f2238c33708e114662658dca869b17343a6834d186a438a282c677025d07f60fe8a6086ff0dfc4b98aa8872345dc410408b81160e441028ae888e31e2c5874391944a022c558438587220e141c58ab087232a7c1c88bfc804f362401381711659104e289841288db4764876869e888f1abc83844258d5a4572041c08313bd0aae8ec83c3006a0aaa197cab5065e2aea209cdc51aa5069630981a487eb106455341a58f16069404c8df485bb1a2c17c41a79ac2069c748411b85f22bf416e811a80df31bc03743bb81b63f6a131c26327050e6e308841286ff3084626839b17c50c5e06380c90ddd06963c586990d1a03340d242ab8c220dfa141c6af0c0d01ce6368447195d01360398c77063e47a48ef87290e461c9c026951d294e1ae492e89a318f60f941f191af1b96132c2a0404d863e096c026950700e615cc026c31f062e2af418f91e9067e096c02683250d6a25e499182df055e1a044dd8988809b003c039831f04b649d48ef811f0556146420d83170bb647a419f83bb18ee1abc9638c7b08da2acc14182b702da1a2c3378bd305f23b0c73f8f49298a064c0c4804d1bde3a8c44d894a85071abc08f82ab0a32106c1dd83f505be26ec1418a3a87eb1abc393872307ea45f41f5866105263ac21fac323050e1b921d3d08305b10c5e18f91df023e01cc12d9275001e31dc282831705560e9c4bc825b064a31dc93a91e9067e477c00783bb02da3924157945505120a7c0cb819303120fd4620838527b211c21facf0b1ea23d3c74f8ee51ba6394c07982e5012612b481e43a7801e0e74519894f084a19d41ff8e490a16515443188bf27510c5e0078073063e096c93a91df18ee14148f4928d0d764b1c63d8bc10e4e1c8c3948e4907f223bc1fa908509360b7c18b91fb0a810c5e18583f70d7a047c15585190e461ca41dd86e51c9a154c1d3908b0a9616ac2a1831717f619cc37f877b197d150e51f86750a85154e2a690b08a872fec74d92fd239622821fac3f5094233f47bf82cb054114661ce8a33129e109433a83ff0a1621844318891117e1d6438686188a0b0c7c12d86af0a0a0c944bc932305be1a0428bc9bb120d14160398c77063e1abc9638c7b04b649d48f487270d5e46c42d4847b0d4a1a7c96383410e52096c20d83f519fa13247bf896f1b9513d62dd951688db31ec27e803304a510965198555129d0be615482f905490d8e64e8a4c811707fc0fe8c4a8107293c1008a2480e7003c045811b010601cc8fa8c9080e701cc0458cfb23ee022c08d8083084a324412d831e811711b400780cb0182087c1dd8363287a022c04b84f51786265447188df122e23b227ac07308da0074015800f0776032c060821f20120d8a236c07309ea11b418f91e904b6477c3948723068237142828ac90b8e4eec2638c2d193e2d7c14145058a0a451c2fd446d89ea003c0398733063e096c8ef912900ae11b499f85f3291a1dbc1918c8888db01cc74a825b17e609a4236854d001e0eec03982ab157a145c4e88a3b0a5e35ca28bc39d14662fec74d8795154914160f18d9089eb01cc2d1831f23d2477c3948723027a109428b93db2a2510962b4807287df28941c28a14874f3d446c584451e99069e21f8e9280e7003c1118073018225a408d8363287a022c06780cb044617641d38d730cfe23044b181a712d50e9e471838b11bd0d8e0458095012e3abc4ca836311bd0d3e40b8a1885bb031c1444073801e088c18f91e904b6477c35787290e461c9c1a084d508da10948948bf304d2008c02b82dd05be01cc1d38bc3141e088c5e1899507761c8c394834f277630b4564434fa6be155c1a743a7a1b6544c06c843726be155c79082aa869f35a46c54073801e0eec111857b00e60d3c7f783ef09424764312434f8af60d3c31283a70d062524a4a43a795de0d3e1dd890f1ae628a45158a31145e10047a240738af6003c1dd852f069e128434d92b3052618944878eb91e1e3b4c78880731e31) (ReplayFast.packedGroup 6 0x2b142308ab489e31d7c45b92ef24da0cba200c04d07ea04dc5a484890cc61aa48de86d110360b646078a630712100433389c325c512260268b49009a0fd409b875b117e22142448b99162627ec5c08a7903fe17ac2698b708913013437343f5891245541fa8c3f14a9056e0ad814687eb13c424481370eae13cc1fa848922aa04dc53143f587ea12248aa81370ad230221fac4f1091213a48aa81370eae0fd4279c32109e62afc14f44f393762cda278c48922aa13c452a4149843615c40a492c109e602140a343f5981e0fd4a9586de89e3251c8c883a3075e1b5c6d6433397262e1454083331405122602686ef09e204dc244860f0a0a2e8a377c489026e2fc2376c40125c51ba637589828dcf1a74351d283107e17522e9c39515b627744248acc89ff0c843578b3709fe26ec6b54489881e174c244840f187e013434e92a30ab218ba34ec5ed0ab24a0a244c40f0ba6013409b87a3009a1d7c45b885d0d3a0e541c392a309122a4234ed28310ba12242ea42d986424b7c63482d889e313c4348c681081e1b44a0e44f1881e30fc537435789e20d5a279c033177d053e010814e87f318441fc407589e601d2346c2f5124d19fe0788f908cef0f745ef4673878a292a0a7c02d029d19860e692168cb7085c1e743b3876609e232cc8bd2a5e1752329c395070e2a82323c387182d18fe83088bf110a22f43ce839515c624844918acb15da2b5c2a88d8e8c73137ca5b8fc101ee1baa2e6c88d0b9918be1ca92c28c1f0e1c46445d38e62174a306cb7d0c0f4cb46a645ef8baa4a0c3878b548bdb272c1c589ee8bab29c41c58b4e8ba71abc8f2448988022f1c41f44619b92156c9ae84d307fa16b4244925508c1173620087108a2f418445b8517181e49b436f45a9a59610a2012c2e92769006600c80248b3b21c45d645998eae4ae22cbd09127062dac20845818ada160220cc395152104de09b83508823106420889028b0313bc6de91a902c630b454c84110c5d158633e8e648a7f17e429085fc899f14fc01b87290866152a138c4ef0ada1d540b18f7a84a724ec4a684ef0ad252e4588813e8293086c2b88163033904de2678605026e4e0c2089091083236da09bc6ab2706181448e93731cd24244267813704a64fd419581490e9e261a0a4c3210d5618149fa8258826f1aac48e8e690c0a4e0c09b8b3728da461c0648d5a826f4e0c9b986050d5604dc0a442538eae094c26786ab27061814734891d08da3f3c9b984f727ee172c2e68dcb04e221c496f805502360a7a129c6ab04a61cbc8f242538d564e0c12983210aab0b7ca9883d684a71aac30293832122133c734891d04a60ec4aba813684a74dcc08d814904b2094c18e8055053d154e45f8885116e21742a887ad25c1147e1ca83871505145e36f8555181d13f607e82de89ab087436b44cf86a2103c35c92df131a529c1908516888f0134aa0441380aa10721fac3f50ab2303a1c4c38914e1103e0268a5487eb0fd41ca8c0c87eb278c1cb89ca87871b7c2ad83bf913e0ece1cb839516050e261cb8afe870b0e54568437ba01a44da1b5c2e7078e204a138c05b015e0c5c13842539f9e4dcc20e84fd04a50d460268b4a826f1aac9c1860526e63f3c17c86e9026e0ad471d41a38aa2068a1a6c64b1f1a46ba1a0c56118e6156451a433f8aaa18fa199ce350ab21c3441f431f8cc640aa181c1dd1df90be69ab91af056a036c94b4283a3b24a7c35142678ada46ea131c05918f109863548dbe84af0ecc376421193ae157c61141319822306460b813128e90346133835104ae147a032c6b5271501360268fef01a1013606888d700ca01348aa8065009a0984068874705060842130c76301a1019606887471bb213447cb8bc90ae6160403294bf067a098c130828f194e0502131d15500cb003c8fa80d11f2e15cc5e485811b8a3764209807109a2019417c86bb0c0e098c14e89490c490be60688f970ae62f242c08dc51bb2104c03880650d5a0f0c64880510c490a0e14792b084d313dc98d4263a9de1d3400782a3178a1e0c64883b905f6014414f425b899e01c2114c28d06dd0196007806514920132108c04d067a08a41ba414984b2036c6ad411b84fa0a0412c4065801e0c7ca5f91e900ca1734394874d060a1e148718149086e0842032c31f23d21c9c8ef825b297e1d3400786af0b2e4b1c7b882af0606046c03282690d16098a134ce950b5246c2131c31f23d20cfc8ef825b297e0a0c17c832309aa26dc0cb8b3b1591019635792c723d21c9c39491df0e9a098c134806508da0c8c59d854082370ccc5e4927502350cce302826321220fd2181c6d3081e5332043c087194104f62628780823704f419e833f0d16046a16ecdc11c0636aa151c2892a16365a141c2a329190346068800f070904de01180210dd21b9c15a847d0d49034618f94bf04b6013435792c701a21b84a399563055e04dc5e0846f01ba1b845e24137863e096ca5f86af009a03443a586e1258e0a0ca2b895106f64c8c191813721350a0e18f91df04b60d4400794bf0d5e013406895630c161b84963875705060a4c9848f8d071240d41a6890d148d0a0e18f825b297e1abc068891d258e01343ab833906a2477c37095630c161d2c16f89bf00ae21341f58661052a189209bc5d324fd034618f94bf0d5e4b1c026825b056e)) (q (ReplayFast.packedGroup 6 0x25fc09e41af93ee15642af8b88815301345a580a90cea185409740a9809a02a20a6c653026102a61978a55060a02a439d8310815308740a686150eb622dc42e80a9072a0e1c1998070815322dc44685a108ea02a42f883f70e361c6430e94f3235a2714a568247035e2f0438f421d843a194a182c33f060a18545aa92830aa24bbc1ff807081531aec23a85f1201e14c438b871901521a941578986867f0c1410e861516922e4c5cf875b0aa222dc936812e860b05344ab821d02620c14445432f884a053212bc82921a90876026821d04ae0cbc39b83c50c2a04bc19f839507162d4c5aa85ad103e2d6219fc615025e1cdc19f8a890b5a207caa0433f94ea0e1c54a421d94aa095c197814d0d5a0c9c8ae9061116a3ddc45b885d070a0e5419f860704390e1683088b51eee22dc42e8757173a0e143038b9516de0ffc5c4438596da49b45c3421d95aa087455c433f95c22adc569855b24d9095e12b814c865f0534356915d04ae18540978517187e0cba199ca95043a2a4a197d061116e0cbc1c392830d3a49b2197c737065e0e545a892830bda3fdc5a9432f8e6e29ac54a8a932622273a188c51f0709095e2f8871b0e3227148d686bd1955053630a804d029908761ff833e8407085426a41f9928e36b4a5b84df0daa087449e414d83f2053418841f98baa05360a68395169607e433a866725fe1a445b941f9829a0e54101814d0716019412381f90eb622dc446861d07fa366a0fcc73b167d053612b832f03f219c4333867507e60ccc0a68a9c86672bcc3488af683f30194123832f0a3e1cec0fc432f84ae2a041978671029a29f2197ca690e76019412381f983f21d6a12bcbf104070194123906103f322dc446861d07fa04ba032c04d169604dc03280ee829b198ca38406581a60134197820304ae0194a498a55064246441eb83b516521ba2032c0d307ea04dc0328a1300e10196069832f0406013452a80650666034c1978203009a295403282b707ea0f140268b552a8207e41c383950a3e2a4439d84d71fa616ac0a641f9809a07e47ba8385967e0e2c534432f809a51b449481a88407080c207949309fd080e02683f504062d542af82d98c5e17b2101c40f05b2034c1fa832f009a2d543a6838483f322fc44288bd0f3a22dc425804d0bda19642ea937b2326410ca3a82e903fe07e410188fd20150e16aa08389070e0e543af8a91117a0e1445f438994ca1d6445e88bf0baa0e163ce88851c7d0cbe207832104c2034a188c38708310b6633186af05b103be02687a281a7034c02681370f45034e06980ef0622156c979832e8623034c1fa8211809a4f5c57540d381de0e142ad82110642153406983f5026e0e2409788a306210e2607783850abe18bc1974385865e0fd41e2839515110cbe077804d065e156c92b432f809a0fd45aa4311872209c2108c0ef009a0fd41e140ef81de198c27486710cce19d422386a90d220b6436740ef81de194c077804d02632a041c58b5c81df0fd41e280ef070e0e5413c813115220e541c9838724e222fc44288b51eee22f43ce88b710961cdc1e28447232616bca3a90430e262414a3b82e9202504c61fa83c501de0e5413c839324e222d47bb80d3065a0cbc52e86b5212a181c56340ef809a17540989271117e221445a8f77117a1e7445b884b0e6e01341fa83c504220adc2238b3716aa196404e947522f2410c26b85af0d8a122c24780ef0b5a0c441ee846b108a203a108d271117e221445e8841116e212c4468210826349c445a8f7701a601341fa832d065e0e245bf86b502610cbe1969271117e221445e8841116e212c44680d307ea0f1419791a304221ad49f4855529aa099a108c04d04210cbe1fa832f0eea18e49f4432fa4e222fc44288bd108222dc425888d009a0fd41e282118766118436f4131a12a1832069c04d026e0844069866314c60c84357932281a70844069813102da01341fa83c5026e0cbc589863f162d0cbe10881370c1e084406983f5009a04dc5cc8ba717462e0453c8b8b24e236d42a9421181a60ccc10883f5078a0cbc10883f501a604c40b683c5070e0e5413c838515ee12245684385a4e22a4445f8885117a1e7445b85cd15b6244c4888d8e8423034c10883338ce2111a108c04d0eae0fd41088b9d0e6e01343514211973e2e4c3878b8481a704dc5a680d30422183a197c39504f24d142ad8ab484230fd45a680d3078a0e1c1ca827925461c3c54840d387ea01343ab8b9d026e0fec5cc8ba7170229e45b8927109a60e5c45f8b05110a034c26f413182620844274832e842301340a183f5026e1d5c108804d026213a419987370dcd084658992850af6388a098c137070a100409884470ce2183a098c401026e183c3ab83f5070a10041ca82110ebe22fc44283870262174a244c79515bd04c61fa8a910eae08443ca813088030fd41c2804d026e2d24244840117322c4c5d189fb170229e49428c75171510063388b91100e2e3c3768b8287f701341fa85ee870b01341fa813708020e1433186a9237a1b445f6881b05b20e541c98c0f1366279c971438588020cbe1fa83c5072a09e43ab8211009a04dc3af88b710ba0e149428ad715964b841fd832e870b1d5c1fa839504221d7c45b83c504f213c41c285cd15bd13c609b83950ebe22fc44288bd108222dc425888d09e2) (ReplayFast.packedGroup 6 0xba405f87bf0fce1ecc0d680a10afa11fc23e415987ba12148349389014105260cb81458a260512075c3fb1749034e5b189fd040a2e6a048c091226900d62138035053a0a4414b8c611d823b844138f40806b360c319863d1b020a4c6b640218c0a0084a8e825f212202ac026827104d604da010d5110d561814848872f015607e43aa8b6b09f6008420b815904ca13e40af89328043424402681f909f613c45b5862b0eaa544435586050e5e02ac010803504aa0d0c9f5827d26d61034481814902b20dc415985250c12155c1d8811b1dba1544075830b01a507e63558605212213eca6e83b5076613c412c415fa122105c3559511015613ec27891d902b209944a093070156544402684fb02b20a6c31286de82b3165c09b857b0aae154a0a4c0370fbe4eba08dc57b2945045e891842d1e4a18f476a40d389fe28044bb880709d248aa055c04d02920e641d883af02b2057c74a80ab065a0cac456824304a6050c10a8149075e057c02680ab065622b41218321065a0eb41d886ab048a1604279923501a502ae0ac815f02920eb41d8825303f208c430286ab022e02ac4ea811b24661062121c755048508c60af875502920ebc1d683a301ba08c4121c60b050a0e12118c14907320ec40ac804d04a607e474a8143042b0bfc29f8a0083f307e40af8149075e0eb41d1824282bf05640a4804d003a00ac09f8231012a025c1d8804d064240a43fe88fb1201056661f840e82934a1c3aa815902be05241e98215063a0dbc1b986490502130406e431d87a608540ac815f071605240268253028652ec3aa8e95078a45d418e86ab0d2a1a3c1e88519084a0eac345866f09fe3d0218ec3d3042a46440ac815f07160524a5d875507a20c7445684c108de13143cf851700ca0e6a28bc28b246a52ac4ea439b809a464412242ff8d1619bc713415982c6086c2b881590341057e026802d2322424400e826f00563a541298865027e255c70980650fdd052617f8fd502be0e6c0a442ffa2de1d5474a9191250e01341e2835904a60e2c0a182ff0e521c7439383432a7224cc35583d107a64fcc10a86a70dca1464345866f1dc2145c78b42ff809a094c0a19191071645bc3aa83c5237e0dc40dc82ff22360f4428cc2851d2a0134149866f1c4e53045a8851886c31cfc1b0881d1fc5199e9798b788347374403d4135834604d232dc85f02d508e6395823902322502139c0f104e509de17282768cb3042c836899c8c7f45540a2462f82da2ab433981ff188d187655781ff1a963122306cd791afe15fc6ae46078a663eca2f7c235009a09ba124c2490bdd160639785808bdf01345a345e58a7214cc11c45d5890e3e5487045d3818e03141dc40e581ca55fa2e6c4ad090222ea2d7ce47230d168e020807b0f3603a4746458983ca079c962446588ca146a2c0c6b71f05158617d8fde8abf19bc74e45519e7a0d64800829d053637ac7838ebf05ca15422acd4b9027e1f7c3ae455583b61ef22a9c2b11e6915463fb827687570d6470a8e1b1bfe0eac70c453fa50a25dc40384ff29a114c67e583d68a3f01941fc451986b23c5c77c8e27104639f225dced709763b7a28bce7d07563be2282c4e9077913fe40389770d7e270a245c089112e2c3216ec4f9227a152c26185d884ff0b74478843904fe39b413f8dc71c0d11d624583d288db28047bc8976815702ac23a426b84a21cbc30289ff04d61d02138c6b9294e1d540d4893f015613fc0b183b304e218145b589ff08da016c20e887109f20c442a544ff81560c8412f898d286e0ac412f8321131a50dc27f8557140215ec0a18e30815724fc39780ab0a2e0ecc2824517927e02ac12f86b90e5e123413e85058c0a1d044ff44ff84be165a253c99905ad11ae3aa846a88eb24fc1d1918713fd0e461a283908833181425393828737168c4cf42459d2a0fd208dc5a50e5e1adca5d87550c0a2dac20c811b0736105c23a82650686103412288ad053e0ddca72853e89f71ac4342932f1cd22dac9f18941228113ce30289d484e30ed475d85810b3e09c220bc39b006e099420b938289e319f43019363050a4af4264811708ea22b208bc2850c061d4c397867d022e4af42b0826507c6450226fc3990df513562f288d125ed129e9b98258891f1aa436b8702891742741e84489914243ca23ac3af02d20dba239c52506d90e2e354832d07164a1c36b870688d70d149ff40eb8d5a03ac08d9233053d1186a5c8d3484871aa406e86d725ca090a128c34304a11096305832b115a0e16372939084a70134129893b129a0e1409f44198d5a032423788d4881b0d0c13e823924b255ca200c3ff16f50e161a2810b07e50526026814882bf0a140af875302c615c4a6e838487f72ebc3328baa87f323ac5ad8395153d0fd6583839316290d8e308858885e731541c68bae85630d8c65e82f31925094612882b087e70a149a043859f020e121e1c75717390ed6a6e83b10fd25164456865b01b90ece1a194de872313ecaae402f82c64e3c3c68ac9214630b4218802e84e336f48d484c70ada09c45ab81e718860a34960438b842a223a1c4c2850eaa15c40b18c431f02151471785c528f6256a1c2cff50a8e10d406e433f8b4e0fe42068473059a129a199d08720fd0cbe02a84208623146434f430588e600da10ed06b1cdd068e0d1936e827b))) (q (q (ReplayFast.packedGroup 6 0x114e1838ed101fe3a2c0e98edb09620acc06f80c90d821b142ea8ed5084a214c43c84e10b6e11fc2be9296884b0acc41b8bee822f35b401d8e8b03a6023476d84b10566037c2dc904b0f4a213c41b944127a213840bd8edd08fe385408b805f0a264752183c08d00da3b6c25882b301be0ba4591884f108648f436181dd1da639cc7208113248500460018ed700da3b7c1598edb01f203dc7688e8b00223b6404983071dc60ba437b867e860f3b6407a8d6d1db63b7c1598425060e3b52212c4b100824eb2183ced9012603dc74581d301f23b4407a8d6d00da3b6c15983071d9e0b8c3cc867f0c621bc418b911b00e10c1e02d8ed901f203d476d8307063a0b341bdd0e70bdd0c766b685431d590c1e1ef8edb09620acc967401181ee3a2c0e980f91da201b476d84b10566037c18384e117ee2c8c23f8ee11dc61a6c76782e32afe004441b831c802303e4768806d01be00441ed87bf1daa413402d83b2863b0acc76d84b108510c1e07b8e8b00da3b6c25882b310a6213c41b837b20e616e2001cedf00060c1c76c831d1baa0dee07c837a863b3b7c00183071db20c746b680fd06f73b4417482e306f63b8a18ec3071db23b6c25884251da203fc18e4425856609a442984198f5239ba18ec3071db202e476d84b10566037c20c87a50f5e21dc42c84e108fe0c7220cce8b007601dc1598424860f3b6c25882b30832214c42887a9108a1ecc1838ed101f203fc07e8dd51d1635b401d8425a8824f44212430785663b6c68482e705d20b8c7698ee31d9e114c6ea84831efa3ab411a846f1daa01847378d6d01f6117c1838e8a88df25542be857f261639ca22fc0c901820f8c01b84371f7a19449e144539d9e3b6c07a8d6d08a63b846278ead059a3672229cee31db6523c6138ed488330acc76d80df09c2120c2408dd51daa03e476882e90831000e76d8edf09620acc03e8dd501ea03e407b8d6d1da2000c5918bf704d23b8c7708ed9291e173476a40039ada3a2c76d82b301be000c0c08425aa1e0ed62978edc84d30acc76d80df09c211fc134400380ce214c42787a90b72000c03d42699f1a0acc76d80df1a12139c5918bf70de23b8c770864b0d2e09a418b407d9db63b7c25882b301be023403e8e4100d207741da431da7ba3e3203ecedb1dbe12c415980df0192031c060831d1d1603ec3c98d6d1da200ec03e90ef0f5e121c42c8ed5164610665fb8ee3291e3b8220bc17f1c290e966b6803b1db612c415983a4863b3b7c0e9808d1db612c415980df063a0ed642189ab109e15f4270847f09060ed218ec1f70566262c29785fa85673b6c0648d0905663b7422d844d088211646b68ed51dae3b8407e80f501f60f8ca478ed11baa3a2c77186f70bc60ba420c8edf063a074c7d984170a6e01a472044199db60acc76e845b1ada03f476884411dae1164770844d1daa523c77182e9096603ec74585e301ea375404686f701be031429d8e4100d205dc0e78d47089243e4241837f9c2a0d4e0ab8ed8863b3b6c1598edd089a3b5422d8d6d00aa110476b83e301821f7c07d8e8b0bc6032422c8ee104da1934a4780fd0bf610941e78ed30f0e0dfa159cedb01920304684835305663b8422e844f1ada3b5407e80f501f601541f185271da2375474584370a5e148c76f86f90bc2074c7208069082e0ba47718651125a0c7220bcedb0962023406f8d47135611fc241857d076b3e3476c431d85ce3b4c370900285670d4c76d80c9063a523c3258ed50566476407e80f51db223e47688dd5075e1ec4414827a863b0d4c76d80df019203046848ee3076a3b7c20b8ed504da0f8c52286311aca19342978e4100d2077418e84191da203e407f8dd51d16543c2f084491c2a144c02f93c3148e3072224c1c3204e1332212c0c5018e03043ef89e0883301a476f8ee31db6037c06280c701820c2c37b84191baa016c07b87df1d1627841e78ed30f0e25ec34644199db63b8c37b82e91dbe12cc06f808d252621ec364431d9db612cc06f80fd01ea03ec7688dd51d160ba404690390639105e1da8edf1db612cc06f84511ada03f407a80fb1da2375474586f7090e0ebc2f093a4876b149c1a9cedb01be2cac76b80fd01ea03ec03684af0872110c7688dd51d163b54770808d063a1ec43d983ab1dc60ba43df85b906a50eae07e8ed11db612bc07d8e8b01ea375418e87b11052201402a83b507563b641ef846887f71bc47d143ab81fa3b4434d8ecf0756201490043b59db611fc2418ed907670f9434d841f1d9e189c9008eac863b01541d7847f09063b641f2831d083a144c70a43af9efa0eae14d8eac863b0c743c786271d590e8e171837a873b17bc767439b88aa117c2248ed51dc2523c76b438b8a763b5a0abc1bd1ce604340ab4385935a0af41bdc69b1d9d0dde295950e86e7149c76f41179ada5104a87852f022e3b5a1a9c1cf1dbe0cae2958e40863b107c966847f060f474c70a42b39ada3b6c595845104da3b5213ece8b1ada543c0bd90db1c2909c63a1933122661e0a135cced0edd099630e955284ab18bc1a942458c0a097c35c872f2962091412a425982e20dea12ac76f09360b7a129c7df06ed091619083508037169c00d424398520e1c0268baa846328cc054839c842b0c1c7b889d4816b02d422941f98b222cc20afc1bf00860414047806d097a) (ReplayFast.packedGroup 6 0x35b40728edd00063b6c0e08ed5020e05e4469838a820f070476a81570182032400180c7020e3a2c2df8ed1017e35b40728edd05663b6ca2089ad0f4a1ebc15e882910b23b3c8228ee30d3609ec76c41c182ae03040648003018e041c74585bf1da202fc6b680e51dba0acc76d81c1288226b43d782b7058a0af442c8ead1d9e411403085ef1dc6189c34d821d039b12b476c41c182ae03040648003018e041c74585bf017e35b40728edd1db634240bc817f1c2a042c29e853b0a6a41b44ce84f31dad055e06080c90006031c0838e8b0b7e3b4405f8d6d05663b6c23f8483090e3b6476a83e5289207e47398157058e07044574157817e35b40728edd018234240b6817902fe385402f815702161e2a0abc0c50182017c085865a820f02fc6b6803b01ca3b7400182b31db6178c9e881810f4e1eac3d787b30fe6216499a8e73020e3b540ab847f0906117a0abc2b31db6037c06291d30142138470a84ad06a5041e05f8d6d01ca3b7401d82b327a21ebc42c87a70f663b6c2f18003018a121c88685cd23a60dfa05fc0e51dba000c1598edb01be031407a80fb1baa3a2c2f181071daa121c05f81c3037a3854739815714163b642be84ad04ae255205fc0f51baa3b6c0838ed5090e02fc76b80e51dba03ec74585e300060acc06f910d0f6e1eec3f9885909c202ec8828177035b14ec7204107817e3b5c07e8ed100060acc76d80c91a120f8c61686070a663b8432a86f90e121e2205fc0f51baa023407d8e8b01fa3b440728edd00063b6c06f80c11a120ce476a8055084a11fc2418ed907ca1634a2481f90afa39cc0de81cd017e06b4080810711ca14f472040bf895e01b42f187eb0fce1f8442c80bf0fda455c187820a884b3b6c25780fb1d16039476e8003056632c44298851106e21143d990ff075f03d46ea80fb1d16474c70a80df018a028422981bd0afa0e8e5058e72867303ec74580f51baa3b6c2438cb102bf214c41b92a881cb000c0728ed7084a375426b815f1daa3b6c24380fd1da20acc19c8ee30dee50ac3c488510e121ecc1d7433980da3b6c257848707463b4c15980df06723db42ed84e11f264d4a1d1c0fb1d1603f4768808d05663b6c06f82e703a232ec84787b10df20ebc77043399db6121c1ed82b30afa0ce4739859121423b6219ccedb090e03ec74582b301be06f43308831020204142808e1500a2506a0afc4d701f63a2c07e8ed1084a37540468edb01ca3b5c257806d0006037c0648055067211fc2418ed907ca51240fc841d0afa39cc28981cd1c2a508c0af87e71dc60e8c05f433989ae03f476884251baa3b6c0728ed7095e0acc06f83391d5a3df43dd88592856138c77186f907563b8219cc4d700060acc68480550a5214ac290906d06ea1cac310911d083e4b342d391ed0671135e2128dd501ca3b5c0018d6d09ae13c406080c9018e3a2c2df8ed1056639bc3d387b3058e2272279ced11d5a0c748358f7c89e310946b68dd50566106423f8003084a375476d84831db2121c76a83e503f239cc2c680c10192031c0728ed709ae3a2c2df8ed1095e01b468485290a561cac720869703aa163c77144d79ada0ecc76d446f9ce6117ea258ed888a7037c06291d30142445c1bf44259db6000c0728ed701ea35b407b8e8b076714ac6a28e4086f70e641e38cbb079e25c2183c0f51ada3b5c15980df008201ec3d28edb10664d4a072c52700073b6c06480c5018e342476f84b1000617842ee8e8b1dba03ec2ba80ff1ada375476880111dae039410e852d0a461d9210ec2b31db6037c7708e6f0df24852072c00300223b5c06280c701923b6c76f85e11d1615d46ea85dd1dba34242418ed924264762008c0c5018e032476d8edf0bc23a2c2ba8dd501f635b401d80ff1da20acc0088ed9043a135c0728ee305d2498c76d84871daa3b4415b82c5057a3ab4767806106f508760088ed9018a031c0648edb0bc23a2c2ba8dd5011a03ec6b6806701fe3b4425882b3043a0af4767869b1dc60ba437b85bd118e16c43658856843b031406380c91db6178474585751baa03ec6b682b3043a2272008cedb0bc23a2c06280c7019215d46ea80fb1ada12c41ef8010845720dca1240119db6120c15984690832211a001cedf00063b5c0088dd5060e3a2c07d8117074a3b6208bc0fb1ada00ec08b8edb09620acc87780e581fe3b4407d8d6d011a01b476d84b10566037c06480c50182342423f84870d361a5c76a8ecf07ca4a5c17180e51012413440587a90f7e4a4ca20831d03b239040b680611ce6044c32d40e5857a0b8c03682ad240208ac7568941083203940ec81dd1ce6044c7204307822e02340368edb09620acc06f81d3084a19fc2dc904b0f7e213c183904d09c235b423f8483090e03f476c8ed51da2015437c83b31dc1109608b8edb09620acc0e38d6d01fa3b441718ecf084a214c41b869b284a3b62212c2b31db6037c270848305871a6c76c41c7822e3b6c25882b301be00ec18387b510a613842418ed90d363b3c16181c7013d0c1e01d807703ee0acc76d80c50182342441b87a928824f440b6950f02f609f476e8e1502161d5429293531c223b541ec8513133a18fa08bcedb09620acc06f81171db20bc61ef84831d1e138208bcee3060e3b4407e80ff1d1601b41598edb022e114c4598853109e109443b86c705e1)) (q (ReplayFast.packedGroup 6 0x385408780051352051a083c00500061ca42be80811352166c739807d018203dc74581bb1c2a043c02b911308f62132040c003018a45c203ecedb000a3b7c15980df020e375404681151d1603ec07f8d6d1da2019c01d807d0bba004476e8ed7038e14bc7208219289e39cc0408217013e3b4c43987b0843310643f24217aa92000a0e3c00500223b5c76f8edb0bba3b740ee81578a5e390203ec1151d1603ec0838dd5000a3b7c0ab80b900fa0e9476b8117822e3b620abcedb0566001476f84b1020e375408a8e8b01f635b42da841910f104560838dd51db6001476f84b100060acc06f80c503ee17840e981c71da60454720820b1daa16d443c8825207e1fd426682091c2a543c0bb81571db9082e243938d2219071e0028edf03a63b6c2f081f7020e375406f820b041232a41e38ed101fa35b4a8790c91dba14bc0e38ed68417001476f81d31db6178404684b10566037c3f687f510ee21642db84e10ee6120c7718ed90d360bb403e884300da3b5a083cedb000a3b7c25880030566037c06280f501f203dc6b68ed11d16019c2f08107022a3b4c1e38ca906f61fb208ac11503a60d9c0b585b502da20943fa8208820f3b6c0028edf01ee3a2c2f080f501be3904a8794ff0fe21ea4083411987ca3b62072c7e31ce502f676c80931975020600187230e52031c684820a800b000c76d80811daa02f40728d6d0f361e943d788330fa620a442c93531dae149c29d8edd1c82001486c8ed31ce6257c08c8e15042e3a2ca6b857d0b22255476c42178bc617349088ed881cb02f40408ed500063b6c06f80c501ea03ec0728dd51d163b5c293853b1dba39042f181cf0892385410b87b5207e43648b88e72842f3b6c88681bd0383269c73940bd817a03ec74580e51dae149c29d8edd02ee3902072c0811daa03d46ea80471db6121c9a98835108a1ecc1d740bd81023b5476d8d6d017a3b5c0208a42817b149c29d817881033b6c04080bd096612bc2568ee31dae3b64a4785270a763b8472080e506de085c6b681790381085e76983e305663b6c07e80fb1da20f3c7458c2d078e1be47fd890e83833b8400187230e520acc76d80c9018a031c0608d091ada070474585750b7e3754768803b0df2498c105c2b7057a513476741c19ada041c3d287d3114e436408092111ce5041e6b682b32101039676d8081095e3b5c29d8e410a4e3b742598ee3291e3b8415980df042e35b40bc80e5000a3a2c3ed903f0bc621bc3f8856511d213a4a44408180063b6c040820b1dba149c2958ed71c82070410c8d6d00123edc083421983823b5c00187230566037c06480c5018e03f407d8ed11d16073c25182e905c63b8c767877f0756090415a91a1224238120e0c003043203ec0e08e8a843305b40018d6d02e23854087805f0a260502105c0810006153410b8d6d041606040bc817f1d160d9c80e8e14842f153400187230e520acc76d80c101fa03ec02a8ed11d16178c10b854707c61f7c61690030c621dc43bf86cd1dc5085e07d8e8b01ea375407e8ed100aa000c391872905663b6c0608d0906ce045429d93bb1dae062470a81c300862bd476c83e510e250641208cc105ae296a105c08100060acc76d8d6d01ca3a2c2f1820b1c820d9c08a853b22da3b5c02f800910da158c2808147809a051a105c0e51d160acc0028fb7007f1eac840400581ca3a2c0e7800305663b6c06f9075114e43641ac80051ce648241e2803e81cb000c15980c9018a031c2ba8dd528821e943e980e51c82041e86c95491ce503960018367022a451c10c82172409020600187270e461ca41598edb0192031c0608d091da602046ea80e51d1603ec2df8d6d1da20b9c0838edd0416075c0ed8e731c8214ec76b821d28821e944198e11284a0f6476c81f9047211fc279421d82fe45ac70a420b9ada00ec04682b301be1ef2083ced30182032406380e51d1616fc76882e70102375407d8d6d0076023415980df0a56155472040e59da6000c15980df03ee07440728d6d01fa015476883cf05ce041c76e85270a563b5c72084a3038305bc70a8157809a043c0a4410781ca35b407e8ed1078e0b9c0e880811baa023400182b31db6031406085e3020e05b40be81771c2a390429d90db1dae1f7c03683d90b51041e046896d1bb503960e880811baa02341598edb01be019c01d80bf1dba178c0c0803f27a21e943d587d310861fcc1cf9335249239cc8ba8e4081033b6c07a80f901ee35b47688e8b078e074405f80811db902fe29383b31dad00fe2f18181212e4f42001c2b31db6037c00180e51dba02fc6b681071baa03e407b8ed11d16178c0c081c1007e055c9e88ed30f560f1c0e894428383342425984af095a3b8c76b8ed90a6614e49484157820e37540ab8ed500b6039476e80bf1ada03dc74581811db6178c07c8ed100060acc06f8d09007e4f4453d87af0de21bdc37c88591dc63b84270910f08fe494c322403f82ae3b540838dd501ee3a2c05f8d6d00063b6c0608d09000a00f401f8e151d5a070476b8d451c8214f429a86588383041c6ea80f71d1602fc6b680e51dba000c15980df0a7639040e788b882af039476e80bf1ada041c6ea80f71d16060476d85e301f23b4400182b3060e168c3d587af0fe6216459185cd1dc63b6413480bb13620f141e38ed30efe373c9d84107817e) (q (ReplayFast.packedGroup 6 0x176c0a2821f027a045459580b7000a05b400080111d16023c0a2821f022a02dc05c83c51a12000c09e81071dae0adc3b782d505a63b44a22831c828b000c0b6900100223a2c0f18e41000605b46b6817902e23854a6a9059157a15a40a14115811e176c0838ed7095e000c0088e8b1a1204f46b68b2b01da0454002d4e9251e11fc02d84e11daa001442941159a12000c09e8d6d01da0f140838ed7095e01b416a876f1d5a0b3c1698114827b26ec7cc87fa811f041c76b806d00060044745816d0002088411181cb03c2079c0f283c51ce63b7c769808f027a1fec89c82b718fa3b4209ec0111d1600040b6822103c639040018d091ada05c470a94d51f32416208aced105723b3a083c00302da400400180111d1605b40008d091ada041c08a8e1529aa416435d814502f24c7409e414580ae23d40078fc8827b416402b94d5217e14447e6904f2251045608a8d6c8233160c1534107800600447458d09020e385408ac17102fe0ed47204107a9aa011e24d849c802f000444b4003800639040088e8b008e00040b680171daa000c72088971ada05c470a85130089011e76e817902e635b47dd8e148007004474581e302da0004083816b21b6007c70a80030a5e3b740bf80891ad9000e6ea80111d16078c0b6810721b6385402193ef1ce606fc023816b005601f400f80e700023b5c03680031db22bd40448b2a8007004474581e302da436c70a804327de39cc0df816b020200c400081151da6075c8168ecf05ee000a08ac1e302d600ac17d83cd0b060eec3a6813c820f011c6ea81070229045e17e84c52165014e0f1916106da24ec30f805308fe106a08ace1508d60d640088e8b03c605b40008d09213a087c74a893b078a0f347f68a011da654948b484e9068639cc77081bf10463b3c14c93f300ca1abca16410788d6004474581e3008e005c76a816d0002017c10f813f079a0cf4a9240fb80be0f9c1f493e11f91011e00b8ed502da000444b80468183039c50380a0808f005c76a804d00223a2c6b6829f00c2011c76e817902fe3f2470a4047802e3b54153829f0c4e01846b68047009a37540088e8b02da000498a8e1502e239040f1852f1dae12bc029847f0906046420f4053807643bc2ed8220808f05b400093ab112e35b4595829f08b6422476e85131c2a05c40ab40179baa039c0b68001090e005c21c8451089e3b5c6b68ee10536022414e8ead00463b441628f7d12921ee4771881505d2477200bcdd5002e35b42438c270f4e1ecc88683971139005e6ea80c1003a008c02980511d5a385407d8ee10c2e121c02380111d1605b400093ab00fa041c3fc882f080e005c2054107890e039c0088e8b02da1ed4429910d09c206fc2ed8df91ce503ee243829d1da23df43da87bb106e2164a158ee3129203e69a98ed6818305b4000808880fb12cc2588ee310ea3b7a00bc017024e093a008c16d000200446b6807d1c8205bc06040c9890e20c203ec0111ada05b4000807d1dc23b6c06480a58002225c76a852f05360a7476b90011d5a3b446ea82c50fad01f60b6807d002235b407c80a51db503e60b680111ada0004064cedd02fa03064658e14814b03c40f480010a5e225c2958ed71daa3b7c25d843d26a6178441b885317ee22cc2708ed10de61204040cee329323b6203ec0111ada05b4000807d1c2a05f476e94350a563b7c70a8001112e3b540258e73037634248729001009a3ab46ea80e302b23b640408ee1053a3b4440090b71da61ec40f7816b0a5e11cc76b84bb0d2e01b436182e91dc50206756852b1daa185c025852f1dae12ec1ed843d22460fc4599407d802235b40b68001119500460fb80770302543c76e852f002101160268142802301dc0fb81811dba0ddc25d8ed702f63854a87810b01d205b402681451daa498402091812245001641b91228007023415a869b056e3b8c04f82f52071000606080c500061c8c0088e8b0002375407a8d6d000a05b40bd827d1c2a0cf402b8558800b00046ea80f51ada019c07c8ed1000a3b7c0088e8b03a63b6c2f0807d0962000c15980df018a42043d287ab0f5e1fcc42c9207041a22cc739830f0d8500060028edf00223a2c76d85e109620acc06f808d01021384428884f10aa1ecc3f980c9195202840008045007616e47568d6d052e3b4418680a48193032470a80111d1601f406281bd0745020676d848701023b52064cedb000a3b7c0088e8b0bc212c415980df0086070c1058ed501024e34050408180fa3b6c064847f09064a5c76c40118006032406280c70aea03fc6ea8ed100220adc15e8ecf04820ad2008c0110f6a031406380c90aea375407d8d6d007601f476d80df22ce0afc0518ed51db211fc94b40118102385406280c7019215d46ea80fb1ada001476f82b3106e1ea4a20817102fe390476e852f1dae0044a128116810301f40028edf29ae39cc0ec8003010208dc06280c7019215d46ea808d01f635b401d80ff1da23b6c0028edf09620acc73785c90f4e0ba417187b31dc63b3c15a869b056e0afc76c4081818a031c06485751baa023407d8d6d007603fc7688edb000a3b7c25882b31d5a39bc2e482c50f4e0ba417187b31dc63b3c15f82c280fb15f403e80811ce6041c6ea81bd037e3a2c70a80fb01fe045402e829e822b000c2be807d010239cc0838dd5037e) (ReplayFast.packedGroup 6 0x3b5c76d8b2b095e03b40e68ed50a26081c23f84e1017e214a103c1cd1daa03b401f85db000600048c394131baa0f94a208ed90f5e120c9b841cd807e176c00180730f36421c45d419788fe12540e684e080770384001944100761eac76f87f31bad065676d8d6d08b60ed4595418b839e53fc08a87ec82ff039c76d41798a763b7a0abd44101c245220a7c10b009a444a03fcd6d000601fa097c4cb01b9045641987d3085200540a9403b81e2000c01d94410f4e1eac3d987f30142486c99a847f08dd04268bf90d8817f35b40019098816f56049a94073800211fc05b403f800600040bf8ed500e654d46b6803f1d16065476d879b0f4a20cc3e993531dae14bc72090d9235639ca01fc11500e6000c01f800f021215cc05f4109869e274a01fc073017e00fc2b98142817f01cc0bf8ed5007e15ec7ce81971d1635b408486f1022a0104074800300f61ebc42c8edb017e22cc76f410982fe3b54039803f0af6065c6b680411f3a3a2c074818b1c82153408f8003022a01ec3d287a70fa620b483a88a7002a0424097861506b6102423f850710c63b6c45f8f75056104be026812e822b01cc0bf8ed5022a3b6a097c359025e2ddc1c68395040d01ce0bf8ed5007e000c76e91d10aae01cc6b6804108aa053c026807f173a1e943e9839502ae04bc560415780064b040b1916b02ad053e01f91d100e63b740268b9d071a0e4c620857906424102039cedb1f763a2c76e803f23a2155c0c4817f1daa11342f18c8504162b249c7814f015201ca0a7cedd007e47440bf8557031239040348fbb1d16073c76a844d0bc626444c7820b27ca3e9c5648179192a4e3c5e58edf190a053c3a88c8123b23b64240869318ba0ea436386290cc60ef20a7cac91f4e3eec74580f11dba178c76a844d1c82073c03480511a1215149e183ed029e25d20bccfbb1d1603c476e85e31daa11340288d090e9a01c49bf93c30b86053e0bc814e84173b747dd8e8b0bc605fc76a803f23a2155c0c48e41039e000c1058ed7255220e43f9827284173b740bf8ed5089a3eec74585e3131e26448e88c8501e200fc2ab81891c82073c0348051009a082c219817912b24504097420baabe30b20e3c5df24464f420e0d1871ba906f68828eda82ff05fc02f803f028d05fe0bf8ed7007e000c085810d1f9e3904739847f21b21f6c7db8859037a3b740e08d6d1f763a2c6588eda8383000c0048eda837b042c720803f216a05fc76b81bd0af63e740cb8e8b1ada351476d41bd800234242b9874711964f0c30f8621054905fe02f803f1a124214061810f027605ce301889882770f8c6af40fb821639040ea8111021e0f8c0018d090c3e3ecc46193c30956131c76c8edb1dbe14b42bf90d91dba1f6c2ee86408187013460e403f80063b6c0618edd01f63b5c01f8e4102b205cc516813b16de0e5455c417381f63b5c0b983e30a2a3b6c0bf8d6d01da030c76e803f1c82056400180011a12178c2ee8e8b1dbe079c4d38e7321b23edc3d5944128a6375475680950bca1b64110417382fe35b476d80c31dba03ec76b803f1c82056428080031daa1d243cd87a50fa6061c2f18172830f000c3cd87ab10da158a0bfcedb01863b7407d8ed7007e39040ac80691f763a2c07885e3039e263c0bf8ed5030e05e41f580751b263b620c3cedd1db63a2c2f18ee10ece321427480a9228231fa0bfcedb01863b7407d8ed7007e39040ac8fbb1d16178c4c78991039e03c40288001011204cc034850d07c605e4770817f052e1d9c64284e901520c7c63f417f9dc23b6c6848ed105421be4a0c87891f7a13243844179853a25247688ee3164612cc174879682b301a4000844d08b2116c76a8ee11ada0a6c14e948f1f763ab47688ee31d1603cc25982e90dee178c0e788f71baa461c23f84951a8e024c76c403f81863b7476d8001007e113422d8ed51ada143428a8189091500fe0618edd1db603ec76b853b1dbe17740018a2d031235b40618edd1db6116c07d8ed70a02000c29d8edf0bba28b42b1818710da00fc74540fb81863b7476d800101f605642f185dd1d163b7c0f38187044103ee07d84ef01863b7476d8441084e000472085490a8e16ac3aa874d02f235b47dd805101123a2c09d85e3232a2dbc6438bcf07520cd41b04179800600246a28fb702e73a2c86c94d71ce503ee0618edd1db612bc213800300020cdc07d8e410a92173c2e580dd05c246547458fbb1ada03b481081c081f7030c3a4805f066e3b7476d800102b2178c2ee8e8b1dbe079c0c3901d0b96089c07d80dd075a094a0acc0c31dba3b6c2208501000628b42b1818910da00246b64157802239020a2d0d91c81041e2f18e8a81873b6c061847f020d030e2b68edb0a263b5408a85010006000451688cb1ada01043cd87a50f4e1f4c41680c3080a102c76b80150c2a01c42938a350a5e3b7c2d881531c81045600084512a6a35b2083c5131daa000405bc487298a3752047c6f10f423b5c00080dd0dae0b847718c61097a2042008d0d91ce5000e0018eda800b34243b7400380223a2c0b68001000600140478d6d13761fec2d28fcd0642088a047c00500060044745816d0002023c11085f30b4a3b74a628416811f000c0088e8b02da07940f181451c82088c0b883d122be3852002c1071dae12bc00180111d1605b40008d09011e))))) (q (q (q (ReplayFast.packedGroup 6 0x30c2b688968013039c05f8ed7095e004470a804307ca000c004807b0f9e1f9c3d287a70f5e20cc3d98859085200540858e410a563b7c0868e8b00a639cc0ec81bf2262419405088af0a0215f423f82b726e6106c9be82f8821b004470a81c30bc200ea029c3e51dae02fc073800300223854021807b0f5e216425787a5106610a400a810b1c8207a42958edf0a4a01b4046809b0002063c9f78053098a037449e82e1247a3b4a029ced7095e000c0088e150086039c03d87a5106610b4036808d1dc6318477080531da60bd491e40538006004470a804301ce01ec3d788590f520004684805306da3b4430f8b230b1e01c42d88a348217000c0048fb7095e026c0088e150002351486c895f05d63a2c7398ed31dbe25fc0fc84ed05f611fc77190a71da1042624a91868187475c6ea80e7017e0f9476b84af0022385400080550112107423f80c31dba04240c68e8b23a6419c65841099dae026c0088003000239042a48ee9033a130c4bf82e1094640840ed8e731da61644375893d2031030e0088e15000643340c88e8b1c82474c0e781150f6102fe1f28ed700223854000844116563b7402a8eeb219a225c2b6841d1baa3a2c0c8847f23a639043da903f099902f61f2801123b202fc2938587017a3b748db8d6d00aa108476d867d08b23b8205fd1d907ca026c0088e150006000476f81091ce602fc061847f0926124424a80551db637540448043037e039ca5980a108421ed46b7903f02ba0512084c3e5098204247c6857d0b163b6c0088e1500060004258810b1c820c0c26d84d301a20702085c0110a5e06548db84128213476426083e50136004423f84930922125476d8dd501ce12c40688e410a5e065408991b700aa35bc21040d1811a004470a80030002040c0ee901f07960b843ea8a970f66474c74540c39ada02f40088e15007a000c73980bf08fe125476d81951baa039c72081bf0212028205fd1d907ca182c7c68eb51352478420e841b0eda3b6c030867b24ce04dc33c82b0817b149c07d8edc80ff1e9c3e58393025501d6a138e4080e7004470a80030002454c1e3836b1baa083415b949d017a1fb2022ced11db63b8c37b87890d0a1c1c359841a80833b8402a8421083a01043c483d5052e0c7a020c05508423b8476d86f91da20a5c815403f88fe120c20e805b1ba900ce3d0800109ce2fdc3798ed121ae3b8a018c0111c2a000c0f881e703da39047458e73037653fa015c79b210e1732008c03f00223b540398ed70056390476d837d136e35b40e684b102f100ae0088ed5000601d40868e73018600ac6b68041220e01fa015c07500e63b5c01f80bf002204448f18045032617ec0878033003e00ac0188d091a9e30b2061c0111daa02fc76e844d1db501d60088ed5017e3b7401f807508aa030a03ac14b002200fc0858e73027601d4061c0c31ad901d674580111daa02fc76e803f0bb6000c0008077016e06843d587f3266a375404a8057206e53140a0813f00ea1704068413b821639cc05f8edd007e176c00190d90fb63edc43787ab0ac6140409d8d6d0326011209dc03f00060004a208dd5206e531455e9112821745ac4d38edf017e3b740a580111daa00fc2ed80031d16030c6b681a1008202dc0e387ab10da158c2808141036e349c02e8064818701441be8146816f01049e84073807e01cc008837c80e701cc6ea80b7029e390205bc0bf0296109c0088ed5007e000c2a485bb0b8e282c73980b71db501ce76d80bf1dba004476a843b007e176c257807301ce057c2704011807e00442d28515009a5552008cedb00223b5c05f8edd000600042578441018604ec429884f0f52042c76c81531baa51046b689b7008a064c7208e8b039e04520a9c495298904ee0088ed7018604ec05f8edd088212bc01f85db02b235b4076815309c105660088ed7018604ec05f8edd008a064c7458cb102a711fca09413b809a557a085c0bf1dba110411540c39dae02fc76e8441095e00fc2ed800101860f9403a8ed9230e375407382f0818714342808ed7017e3b7422084af007e176c001856310ce21ac4198853284a3b6408585bb0185042e87585fa8187130c598929908fe375407384e08023017c05f8edd007e176c0018001021604ec6b680891f76030c0c485011c823b6c2fd81590ac6219c14385bb0fa6282c008413b9db604ec6ea810b07c602fc01f815308fe120c76c84f51f19054e00180bf1dba116ca2087af10b21eac3f980e1007e176c27084b1096612b476f8ee31db2484404d83851ce63b4499a807d1d1504ee05f8edd00063b6c09d8d6d01da116c1998172827702fc01f8fbb0bf9042e1f1805f017e00fc0018001006200ac080810b021a390473981d50276375481b94c502a61f6c42c81731ada02247dd84150bf61084a538c2c82e73b6c00094c5017e3b7401f85db01da116c0cb413b821639040868e7303aa040405f8edd007e176c0018153207e3edc3f887ab266a3a2c7dd8d6d288203ee22d8eda817f00fc68480bf01f604ec76a805f0a260f8c06190852826043c2d286b702e6472209dcedb017e0004a9a813b1ad903ee76d803f0ad2000405f95351ada03ec76a813b839a12c41b940fb840e015c05f83e3018610840868e73027603ec65a4207807e0004a6285a5206e342416a40bf800200fca9a8d6d0bb6) (ReplayFast.packedGroup 6 0x214c87a953309c206ec72080f31d163ebc7684017800a3b7c23180171db5001602c80791baa126424b800480b301e46ea80010166004470a808f1daa130c0408e7300f2375476e800300020adc0488023009e016423e8d6d1d5a15f422a87e31d1625fc17082af1d9e08bc15688090f521e6c76d409180f2375400080ae811f01e46ea80011a12496c2c391a48103020476f85912ad9020676d80791baa118c00b89bb092e1fec35d8004802f35b4076801680ff3b740088e15000600040c6808900aa3b548dd896480f3004470a81c9002500ee0088e150386004a00bcedd1db2004470a8d6d007a019c0018edb08b61774258807b14f61e943d5886d0076005c76a8503030d00ee43b88330962177476c80030982131476b8ee30de62fbc31d86bf1c221594360875b0b660f843618584802f3b7476d85dd1ada116c25880030022385401e807b0f5e2164270847f0f4a1f4ca998e410f5621b404d806700024a5c2be91cd002e037417086c31ce6044c20d93731282030a00bc0111c2a078c0f480e51d150056211807a8027005400b82a7002e3b4400a8d6d0076004c03080111c2a01fc0818e410006189c0ca88af056e0af41ce4017802a35b40098edb002e117414c8ee0802f005403c82b71ada00ec00980610022385403f81051ce6025c0818e410016040400b8edb01ce010c001800102ae510423f84830f523b641f2887103f208d476f8ecf09620434745811714fe3b8c76981df0121005600980111c2a01fc0818e41002e3b6c14d8ee100020a5c76886f921ca1e240c884591db9004e0088e1500fe040c72081051ce607a401d80171db602740008ead002a023c00982b705820b1476882f706620f1477080111c2a000c57d8191031a3b7474584590bc61e2410786f309060202009c08f1dc2005475680111c2a01fc0818e41002600ec00b8edb01ce010c001809f0f6a1fe4435824b049a048457d81911dba11643c48671031a041c2b3408f802a3ab40088e1500fe041473980970206390401d8edb01ce010c0018001053a225c7688191031a0b1485b8edd1d161ee42f1917322a6205405c81d31da60c4c76f84ed01f1005600a80799ada000c4924015817e35b40088e1500fe040c72081051ce607a400a803b1db6039c021809d0006000416085e700f21e943d388330f66486c76c81090982384476b407f80763b6c0088e150086000c0478edd018202f40508d6d00fe5102061c1370ac9028676d803b011e3b7406080bd002e004402a80a123b21e2406184931c8e421433e891d1dc20a5c37c8ed081870f9495d8f8c81433b6c01d808f1dba030405e80111c2a010c00180a108fe030c09687c90fa21f8443780c91dbe17742b140c987ca004470a81f9289239cc2be942320ca3a2c0eb811d1da5030e060803b07ca028423f80551c3d028676d803b0182039c0088e150086000c05087b50f9a04b428080c2817b110405e8ed68183023c76e803b1db6039c0088e150086000c76c848301421ed43dd87cd10b204b40608d6d0192110422c854f1dae3b847d1829d291e3b4407cc6f71dc5032601d80111c2a010c76d8edd1db2120c07380a10f76216425684e10bba3b7c57a8ed707c630b49af92d08183116c0ab408f9db6039c0088e150086000c0478d6d01823b64849921a8183002401d407f80fe22ba047c03b1db6004470a8001219a225c74581911c82043c0738043027500ee76d80111c2a010c0018ed5229644346b687b5106e1f3401d844d089e3b74770808f053604ac1a58eac80773b6c76a8003229635b40088e1500763b7406081151dad030688687b5106e4d4a047c0111c2a040c720852f01f100ee88687b50f9a039c28190f5002a032200bcedb01ce004470a80430006042c76e80171daa1134281910d01921ed400a94ae802f042c76e86f11db6039c0088e150086005c1f1803b1db2120c25680a101821eec22c88591dc2139434085dd185a3b7a01dc01707c6042c76e86f11db6004470a8043000602f401d8edf0bba12c40608a7b08fe35b47c68055257500ee00b80bd02163b7476d80110002023c74585e3007635b402a8089022314ec0ce408f802e00044bf86db23b1005e76d86f102163b7476b84af0022385402184410182120c76c83e502223a2c001808f1dbe15242ee8a7b1ada063400b408f8de23b7476b84af0022385402184410182120c76c83e502223a2c23f80e70002130c2c3897f03ce46dc04782e11dc242f475690791d9e179c06180be822312bc0088e150086110406084831db211fc07380030bc6455c42a87f304124cd40e98e7303f23b7a085c6f11db6039c0088e150086000408581151dae044476a90cd112e002474581911db2390409dc483099a45fc0504111895e044208ac0e70022385402180030a4e14bc76f8e4100ea040c3ea87b30f964434050812d1daa11fc28080552201044624384390181042e76d80111c2a010c0018d6d22963b5408581570906043e0048ed882173b6c0018d6d22963b540738b2b017a149c76c8edf24361ed481f807580223854001852f00e9042605e8b2a817f35b47568003276e3b42029c001021100261f280111c2a000c0008009017a149c2978edf1c8207741e587d51f6e1ecc3d594411ada015486688971d1615b488591d280133b6c00080091ada)) (q (ReplayFast.packedGroup 6 0x2c01783df096a10bc01280111c2a040c03680091d16024c00180010796055417590d912be072c1ac8edf1ce63b4c04b84ed18c23b8414d8ead009211a44238791045e3b3c375905d0ba206d2017c0051db20f7c25a8c45106900967208ed7000a3b640088e15000635b401e8b2b004a5092005c00b1db5009641c883d1f6e1ebc6f283ca801711fc0028ed900123a2c24184811baa54c476a4009800200ec6ea80251daa002423f9186801300ec6ea80251daa002476d85e10b5607dc000800b00d2019c0368e411ada3b5c80083e303223b742fd898b08b23b8414e948f1da23b8c37b89b523f21a24340868501b603644dc802f015226ba005c0091db6178407880051db212dc0e9809300223854001800b038a43e2005c03b1baa009476a805b012a00242d580110002342417080351c82011c005804f1dc60ba40188ed0801700ec6ea8edb1dae014c595844100164002029c0051db20f7c41b8e111db5013e1f190ed291e13243a8865101ba14bc29b89530e562c040b28db9046e0d1a023c03b1baa009476a805b012a002476d85e101e2074c2d580051db2004470a800300021fc44298209041a3e8c0dd830f015a285c7398ed105960b4408981b90b3a4aac2c9403580123b6c2f080f103a6004470a8003006a40fc3f8835e806b00442668e14806300ec6ea80251daa016c68482ef1d9e011c9224025807637540048edb0bc203c40028ed9096e074c04980111c2a000c1ee8481005635b48008031089a113c21c8edd1dc23b5c0c8829d053639047688069004a3b8c03a85730fb621641fd8cfc8063013402583f701e213844298855105e1fcc2028209025208fc5b7400b83223b72004c0051db200242568eda8013014c76e8edf03ee0024771800b073635b476d803b00f23752005c0091dc600d476981d100a63b7476f80051db2024c0088e150002002c6b6803d01d24f4403e87ab05da1fcc38f80310bc63b6a005c0111c2a3b7c0048ee3000200d4769808d009e002c176871f03da39cc0dd81f11c82014c76e81f700063b6c01d85e31baa062c039404f9dbe01b476b80690359002e76f80091dc6132c01a8ed303a2014c76e80051db2024c0088e1500021f1440a803b1baa0254027800b037602b473982b703da037417e90c11da1002e0e880051db2024c42187ed000606f2004c00b001101f6033807c8017014c76e8edf03ee002c07d8d6d00f23b6a005c0351da60bd40e880531dba001476c8093002238540058d6d00ce00f4074807da00e4f42005c00b1daa00d476982f500a63b7476f81f70022023c76b806d1db6001476c8093000203c42f187c710b2065c8c3400b806a3b4c17a81d100a63b740028ed90126004470a80030a0601f46b68081001601b476b809d0122375204ec48511e502060028ed90126014c76e80351da6074417a807d1ada004470a808108763b5c0488dd501c6121466e87be8123014c76f81f70022023e08890008103014c76e80351da60204046c0f11db502060028ed90126074417a807d1ada0f740088e150a06012c825882f080a11fc24289bb1ba901f6033845501d2401c05b403580a63b7476f80051db2004470a800300023b6c01d80f10bc6375404a84ed1dc600d46b6803d0056116c9e88a7b1daa1e943d786f700b6201442c8ed1032e02c49228263056e3b3c756822f277d00d60028ed91dbe3b6c07880531dba178c01d8dd503ee01e403e8ed707be01dc000809509da3b8c040829d006a3b8421586f3106e214c8ab408183ee014c01d8dd51dbe3b6c0788edd0bc601e403e8ed700da013c000809509da3b8c0028ed901263b4411581fa80fb000404a84ed1dc607cc0028ed9098e037417082fb1da22c8c37b88570cee21ec76a86c907c6447a03ccedd00221104039d00102223b5a029cedf000a3b6404980111c2a000c2938ed700da12d40298edb00762cac21c84431baa01e476a8ee120020a7414d81911da23ab4720810300e63b4c4de8ee305d200a2039c0f1000a3b64049807309b222c465d880c80a7014c76f4079839e0caa029c5271dae001476c80111c2a14aca1280791c81005e3d080010df21bcc7688a731dc5002601d8dd4800b3b6c00b8e8b00123b5400280111c2a014c293852b1dae39042578439224601e67dc84cc80a7005c7458edb01e2004470a80031dbe074c2f0835f00a61fb200bc0171db5016606b8edb1ada03b4033800102323b4c0ed82a700fa179c71c8ece802f002476a80050006014c3d2879b1ada066400b405380123b5400288330fa64d4c76b852700ea3b7a00bc0172002375200bc0091daa00140088e15002e06640298ed71db6004c073848726a612bc21c81bf106e39cc429948b1bf1014e0bf80050a5e39042938edf0982002476a80111c2a004c0df8e731db6121c25880d0802f027404680091daa00140088e15000600046b680e1002606fc739801709820fac293852f152e3b7c72082e100ea040c0ee8fb7203e1eac25f907b1dc6252477040179ada002476a8005002238540018ed724c2068c3d288330fa6448c05d84bb07960caa004c00500a600246ea400580f2375400b804f000a3b7c0408e731dba004470a8003000202bc24a8edb1daa11342ee85030ac61774258844d009e0004057847f00223854082800310d2219c43587cb0fa6) (q (ReplayFast.packedGroup 6 0x203c3d980a31bc637746a0402780a626a46de800506860d1401b803d12761c9c02686af09de1cc4062816916024f14044932700b215342b583e307d61a9416483b70d3e1af406c8dcb218a198c027805b00f2009c109405b96aa053496c875f117e2214282839903ea07dc2d6855d16fa0e1c609404f941e1424013804f18ce035462e4053800a0d141a187270eaa13bc3988097006e014c0f68169278a01641f1806880a700141a281b0809f4b64333400580b600142b580a5011648bc1c1804d0eaa018c2cf80530722097430886050c261abc950803705b6508412d804e80c71cc48d2405b800a022c1c186af0eaa13bc3988bb700c623941c8805b00d3385c0294063800a15ac05280a1011624ec917860507061abc277877d00d2088c032808300c6400416f829d064a157a031c0650a12020c357861100c6025414181a6812b019404186050d5e1a641658707012901a6398805b8a1e4692002c0a50142022c49d922f0c22184c1c186af0eaa13bc39891bb221201a40b38005176e019401b805b299e088c3028feb01060256a5a866f013d00164a18099012a1e843ff828b052e0a64002406980d248ba052d22f02c615b403440a1811624ec3aa84ef0142058c31691b30ada51b45eb40a1870648bc302808b164e0284052893b06422cdc86e9001055218e434540a582ce1d545ea846b051e448433782ff1ca236040b88078814348bc30880a106421ffc4cc40a181161abc3aa84ef0e622edc4728321166e029c02d85310a39027e1588ea8811701345a58755009a48bc3098611013e0c8427787310ffe265c045409fa45e059c03487310a224692045c6af0ffe52e44ce88e1027d020e0458082813b3c0c78883c71d25004600883d081270f4400883d68123339c3b7408f83ce04ba012c9ed004a2a1c0938a68811b0bf42b040818b1250e203fc07f1392279410089e880ff07f458c8a5880fb38f46b181711c1900be04a9113005e531203dc4e90eb501e602682d880eb003c2f64073827204cc1ab87df08e101a63058362807b1aec19f403b807a00ea033c6e3294101663a884ce80a755b4ab8404f8c160692025c6a90555011e12f8245026d011614286af0919010e8c48380808301345aa403f8d7e19ac915403b8086012c6a14035940202a4942403180622c2a019d279169500161ac8f391b023cf46f68ef90002116c002403184922fa2017cb3d08c100ae1ca8278804b04940918b40802f1ce443e8642802b00b404c801d013609bc35786a480273964075401183ca5182005c04d0c8e2e22004c5a500c900168788e6e8007031c17e8cd8800300546b680011daa000c2288eda8007002476f80111c2a00546b6803d0016000c002948100e900160008ed5000a3b6400984811db5004e0018011000246ec70a8ed51dba140c5158015033e057471580051db2002476f84b707ba35b401e8405105620a423390690afa3ff4739400980023b5400a8d6d0016004470a80030a76149c299819f1dba146c2818455145500060088e15002a35b401e800b00063b6c076802b1db6001476c800b002e523c77184b9002a35b476e845b00023b7c2ee802480030054009800b00123a2c008800103ce14ec0cf82208057149c76f901b00e9004e015801700123a2c00280111c2a45bc49d802f1baa3ea40098623037e42d462b8e72805f004449d802b0b4a002c02d908500123a2c857928e805700ac005801107c624ec21a8d5f083500ae0058017000a0044136916f12760d3420d40179db63b840088e15002a35b401e800b00123a2c0028ed9000612b4076845d00f61ebc42c80171c82078c29d852f00663b7c2ee8edc802f000c00a8d6d1dc211740088e15007a03b403d87a50fa61ea43d0800b00123a2c00083cb21b207747398edf098e016454b40158016001476c801100023b6c00a8edd00560f8c0178ee108b2005c241803f0b5e3752017c00b00560024745800100aa02240c68e410022385408180051db23b6c25680930006523c14d829d1dc63ab476882e901e61bdc80f916303ba076c7678edf1da6131c3754017801600ac1f18011002e24ec020948f053a011200bc00b005600541f180091d1601540028011005e3b7c6168017239a107484285a10d6e529c94784a4805f00ac00a8edd00123a2c000805501120634720804d1db6004470a80030bba54cc5b78c5d0fb6391c4378c6b0aca04a49a24017801600ac1f18edb00123a2c0f384c7185a1764038945f0cfa1e2400b8ee08057004470a8ed50096001476c83dd1db6120400a8edd0a061134202882b0fa649342be800b00123a2c0018001005628ac62c8985031a128472095331dbe079c263823f044a2eec2ec402b802a00448dd401580123a2c00280111c2a000c0008199219a3e7c800801f1baa2ce4250804d002627d40df81291ce628dc0f081b311ce122a005c00b1dae002474580051db2004470a80031db600ac7d08d6d165600f4076801480573b6c0048e8b00163b5c0028ed91a12176c015818d005e3754073848317ba110c03f80a51dc100be4dd813d093608fa015cedb000a3b6476b84b51ada2cac012c0091d16001476c80111c2a000c01e80ed005601ec76a87af10b2138423f84832a623752005ced7000a3b641ef84b50016009462287d4804b001476c8ed71c82) (ReplayFast.packedGroup 6 0x4c5c571408b808a00c4035929d008e07cc0f781e5053a022c3998cef19a633fc0ba89f08117009c397873102c2066c0a88d1d0866334c22880839aa6345a023c31b16d22ca41e0404586360c8c018804529c62cec3d080470532348a022c06b0e5e1cb4022406b80d605a406c80cb00621dac38b871d0e5a1cc438d8285271e0de42c181f30a8a17e42bd406b80621c7403580ff050a4e3c10f406b8e3a00c4142938f0ed61cb4398806b0af617e429583f280d71dac2fe872d008500c6397872d00621a2c03540738cde348a035cd2300621cbc396866e80631c644e0803100d6020c07e848e80d70a74041403181060a74192872f0e660cb40188bff1a4500d601a8090806301c4041808b052e0cb406c872d04860c94378876b0e5e1cb468180011a4601ac31b86351a32349468e803104ea013c677835d1a2a43442c18d2119fe17e403985e10cd232e2027c731136e14bc027408b8e2e1c749f340838ed61cbc398876919a634740138451088a345c68c841b23b22814252407b9a3a111468c4071852201a61498051804e012e6698d2308ba3472023c769176e3632022c2311a2900de0e7804a805f0d4400ec01d005b011c2074029820600a200ec02f009a00740548a62803b06a4a5d9279076213a401b8071009a00b404c801d01360114137855b00ca3cf429593fb228900de0289463006d01463ab868b065a271c01b402f809a51b4017403f845a018a01cc3290071005e35f86650c020d640048017260a00fc7c38505117a09dc44a879d20a613749b084af01e601a2019c5d7164a5162004c00900664a242749061009a0014584403380120014019804d077d00ce274875f0ab6002400286fc801313a43af8033001201342cc403380a21714026803280a3002403d873909d241840418c53071a0142041c00909d21d7c830808b07120d02028c4e9009a49a2004c07b0e7200240288163011e025402683b12a5206a4041839312690256004808a811f0024274875f20c21d5ca368c9480a30024274875f20c21d5c09a804d035e0e4ca3689ea801313a483094bb0ebe0d04274875f0a9a01ec39a821b02c6382c96080510012530c0ad4009a58217f41468008811713a43af906117e9020e27483c30ebd0116022893080fb1c643978faa8097012c8814075809632ea039c04b0cfd00a6025802880d3012c923406380963ed2027c04f1a3d01769b493c080b7235c03a405987fa100202bc1eb03da4b12029c56f1f2d013e0038ce68097013447f403d928e00f2022c2b7081d008619680211cbe1aa4383820307ad0086022816d009e539c0108dbb0d221aa4196809307ae0f447e0839903ca1c2c38386630d7a012c0a1855708da046a025c7550ed6167c00284ef0bb2012c2069265238206ac2a6850f06da0a7c31285ff048e54f47b38508808b05b46dd832d163e1a14022804f07a214c41309002809f05b46dd804323b501160a180350235010e398857b0aae347a01ec099013603340678e44807701340214037815203ba017c0a90f45009e0268bbc802b3abc03c4005804e00141a2804d002a0d0c017809b006e0fac8d4813e805f0054398802f0a2a4692017c027000a0d0c1a286af0e4e1a9404c8037055e1a7c00a875506fa44f4219803d0ada36f40398f6d005e0b244ff81630452310c0d0828f011e1c2c05a8071062d00be01e86af000a1c9c3528099004e0d0c1a2803711ae1d5400a80731b7a44f4219837d0d3e013401d859700ca01141888b1b005e4c3a022c6d319fa19bc1588f38807b009c0028345009a04fc00a403b8d5e00ec3528099006e2cf4a5c403b81360c12013c0150d5e017c02b80270b4e12a2013cb27009a005402e851e802b005412e801509de01343be80650ec60fe200ac00506860d143578015176e00dc01383e30ec646a469a893b00ca00ec1118509010600f201dc00506860d143578015176e00dc01383e323521c9c43886a50d3e34d449d803a807b1abc46e900109fa022201dc0450d5e2edc59b81a9230e18e418b4027800a0d0c1a286af002a2edc01b8d350b2e24ec2778e1708ca099c2b580270d5e0194284854d06860d145db80370e4e00ec1f584330a5e10c434f803d0da649e467e82b11992088c0418ea8807b1abc34f86bd00ca090c2848dcb064a0b7c80080af01ee47ac04183ef00fa00f41fe8212807b331c65c8889196d00ee3578bb70e4e44f49e2836908ee2da4573402780ca14241d38345036e0d0c5db80370e4e1d54293852b227a130c34d803b16360224013403b976e2f14a368b690446020c16f9001034d009e16e8b1b03ce0cec057827f13bd00560028727009a009c8488014804f00141a183451276013401b802706ae00ec23282670e4e0d0c1a280370a4e44f4261803d0446079c0d485d8807b47ac5a5403b800a0d0c1a2803712761c9c1ab80270d5e1d54277841110e20f8c34f91a91eda018c28791911fd6151c111816920ae1b4c370847905fe19bc345807902fa3a72013c00500760d9c013893b1b7a013423a8b4a8077009c02989a91b7a00141a18345006e00f449d8727009a1abc3aa84ef0e62297c2a580590ad60f8c1f5843113261a7c35280df0d7a0b2416680331b9600ec862828f06dd00ee37882b706ca46840498001078a2aac0278b39231e35c401d82e5062a)))) (q (q (ReplayFast.packedGroup 6 0x18e200bc40f006e02a400b80050045005e207832121860abc35d80a91782007401e88a301ba019c05480470692550460580170ca500d638388a30dad008e0238349004600be1c380348047011c0118395005e0e3413c4023808e0e1c94a80a9001222dc42e840f0d76008a01ac03500f1011e0268b4b009a103c05484e9003a46441cc80ab008e010400392eb02610156020805189b2009a01bc6bb0b4a00da027c5ed071a286a001c0032a2900ee001803a8093000c8d24047800617c2021c00315c900fe001823c806f000c3b7403596a22a4c0938a6a805316840034023aaca001c00192dc8033189401340138cda009a006c3ff004d001e0268007070e4c32003ca95072a2d4a001cd1d004e000c220844d1a32008c68b40038026001c0018769001a0064382829b1a3e064414a8d25000214bc01a863d1a31006600680070e5e1cb400c868b052a0a6c31880350322347a00cc00d00261cbc3968d1f0a5e4d44039400d9a3e003400c801326a2000c3b48705000e1dac397872d0e621ccc013866f1a7e33dc6898d391a660ba425984391a5e42d486681491a0209ac0b780288033003400980030ed21c1c0098018801b149c009800700061cbc39687690e0e00343458295053618c400980031a0634946778d211a3a343400082e9097e0774079803e806b001c00190011a0634340008c2519c1003600980070e321c5c0a880350866197411d8285001900d601180270026000c3b487070ed61cbc39687310cde476469f8d131a7234bc24f86f700dd006600387170e5a0a5403e40138026001c3b5872f0e5a1cc43b48027008600d46918d1d006e3464a47864b008e345c8ec8d1f0a4e127c0cc8d210032178467f40379a3a1cb4021816d004e001c03684411a3e064467780370872345a01bc0070ed61cbc398876900aa106c21083d907ca129407a953505360a5486680911a06000467f8049045a040c01b4035804e00d468c84431a3900d601380350047001c39787312909004e003872f0e6234740138013089e110c68b94851a31004e01380031a1a34740798013000e1cbc3968d230d160a5414d86310c9600046818d1905ca309411684af088210e467080631a3e345c80090cd032233fc0e78cee8027001c001876b1232004c0278d191292149c0118f9f0bf1013e00180070026009c6868d1d01e61bc42ed876b0e5e1cc43b4806d095e10e468b841b219a0154210847f0bf233fc1f284e5094a213c4de80751a29004e68e80031232347c02380131a31011ea478d17089a009a009c441004d001e0288007004e011c00980030ed22464383948f1ddd011e00380270026000c3b489190e0e336c220844d19ae523c66a400799a6001c001872f0e62013c034806b1a2234b420d8a0507c614ec23f8ce51aa64ba467a8ceb008e341a035c527000d01a6027802708a2001c2938d36808f0b1412c4007800e334a018c439004d001e001801312321da4383803100d2001c0238d370a5e013a023c0270006004c48c87690e0e00c4034800708a2011ca47807a808f34b4297804680d333cc0a88027291e114467840479a5234ac2228cd4806300c40138cd308a23472018c00300261da4383891902960544a478d16800f00c40098cdb008e001c67440478ed615342fa80030ed21c1c48c87170e5a1cc438d80270aae3bbca4785408063334c22d80268027009c6698d1d088a11440098a091a2e1cc48448d188027004c001829e80273474009800300621cbc39688cc8027334c018800300d234341478d23008e0a0450482330006346c37c8071002651b40354013856e1ccc397872d00261c643b489d5059a33841c683191cdd01c6396872f198a1dac39887690e6640449078d170952021a035c7330e5a0bca034c0310e321da47b8925f0d4100c601880510c9e348a028ccd3009f01ec013404b888a009a018c00300623344687845d004d00c602880310dea1be469d8657009634c2018c0510e5e1cc40138031089611746988d2b210a195c20d8a0500c234ec23f8ce3009e3412028c72f0e62336c37c80270062110c66a8cd708362814842865708fe332c0308cdf199a013e1748802808f1c643b4802f09d208543ec4045887e009a018c457089e336a001c7170e3a01140388371008e01c401887190e2e000c669804f053a197a001c04500060f34023816300a233fc68f818100f1014600183cd008a011c297852b17c1011e03880450e2e1c741ba4045808e01a4022404b8896009a022c031004e011c006816d1a3a0114025404780621c6438b8291053a197c691800d004e1cbc3988085210a00d668e844f1a2d00363b5872f0e5a1cc43b48733028600d2001c7330e423474006816d0062000c013829d0526011614c863119a6000468180ed088a41f468c87a50c9640c49538d24801b00c40018027053a0a4c022806b0c621dac3968d1d0086334c00080ed088a116c0238d191a3e3454325852f1a4a33bc259800c800701140188d8d06aa000c19880fd00a1000e38c871701b6000a023c35505f629fc5d983c0808b01ac018876b0e5a011494e804703ca07cc04185f90085020e018804500d64a7402381f303de0544013843301161dac39787310ed217dc691808f1a3a02442278082811f07cc0f581e50e5e1cb46908cff19f234742f081bb15d2) (ReplayFast.packedGroup 6 0x19c000807d011e01640018127001202142a6804d013601d40a1806900163822004c04d0b5601d40a18e24800702142a6804d00d60174029800900d1000600e80850106019c00d802900f60164042804d000200d4ab08fc10116427400185210076009c01092e9053d00060428011005e006c014804d010e01ec02c800f053a010c01d801f002a00040499534803f34f421b40018076021c14a80012842400414d829d0052019c00a80930112008c1848301003e012c15d84a70c7a01fc7494023805a01dc02b809b0ffa01441c7948d14c1005604e80310131003e00d802900f601640268023012e003c013805f0029008e03d804d01b601946cc8003053e009c0308022803700441c6802f0022019c042804d174e006c04185ec8037006c3008211010a1534026816d003a100c5c98bb1001a014430c8887233900be008805900ce00bc01b802d010e198c1c680850a9a01340208ba9174217b40468033171a00348e58881007e17aa01bc01100b2011a017c01100b2013449b801d009a004402c80671536013446780870cc600b4026816d010a1534006838d0082025404685eb23962202008c05900ce01f40478011006e00a2008c08501060284026801d010a020c008804f070e00ba008c04d0022010404f80528023005c02680850a9a049c0368010814301bc038809f80a200a204dc085009a0074041801080bb013402e8028807f00fc00691cb079249aa04ccf0f1e020f1c7484079803a42d41f28941065e0a7a01bc03700a201e2046c04100a22ea202fc05f0045019604680648017002c12a405780ae019201ac00b006a019203fc00b00fd025e005827100c9025600580d28127002c2e9409180160d52047cfe900c9022e00590e2810f13440324085a3a20192041c57300c902062b7806480fb1d1c032407b8e86019203cc00b188d01de00583b880eb002c11140738016287a038c00b144501be0058a1c80d7002c5b1405380162d92027c00b16c101160058a20806f002c62840338aee0192017c00b17f100ae006951a8053019446b800b00563884026801d0052013a015c04d003a050a014c0651d2a0074005804d005235ec0b6822302863a5c0bd8e208053019401580291d2e05b43a3856f008240040ff82051bd21d8414a829b053a01ac000402b809a00a474b816d1e6a05dc0be8e4b1f8e3882014c0651d2a002c0b682228027004c37d40118016201c022400b80ca00bc00e806700b2014c00891d10a9a013401b814308064acc343800b100e01bc56d8aed15e22a2c57b8393001a1cf4300833514ce387438a841b09d600a2005c06500ce4acc331805300220f14005803300e2019c0298011078a0144015407180ca00dc00e92b30d0e013494281431c41002e00e805300224bd40328067003a002c02892b30cc60164008804d072a303c56c84df232100ce019802a80df0e54008404380860cba017c03700ca4ccc00e804d028600bc710806f00a2111a014c02910b501be03392b7002100be00e8011009a00ba029c02d00de111c032805309a2198c00e8011009a183c01992a480df44ec032405380ca014c020406d801a30aa031c68700c9016e9598064806f235c032403380ca01448e8854d001a472c44084888023019402691d10ade01040088051003a235c3a393790ec23fa47f78ba30cc62e3c5d4800d0c0236c403291d10a9a013400e88070a150046032804d11ae1d1c00e801126f201b40198143006e078c031403780ca235c026801d23a215bc02d80110e8e4de40368143008200cc01b909d00c73884032801d1fde235c031403780ca1d1c9bc803323a214ac297814b0a9a0f5c0fb85eb11061f740c1806511ae013400e80371e6e106c0048976806701948e888d70a5614bc292801d24f200cc0b590b5006d01b603287470ec200440a5805b23a215bc020854d00ee0a741eb81f7030901ae75e8fbf1e090046032805b00ca235c026801d028647442b787470ec20044757829d0125004603288d7009a00740a1940900ca235c8e8856f0e8e1d8414e801080d3014426a40599fde0192025cf251e7600c47984045809a088c13281431c1100f63418064800f00a4003403980b218340258f2d1cee15fc7934027804e35d40258f1a804f00c40138d76803b01343b1801c806f3c7c6bd80451e51001e01b8007007200f4462405980b23cca033ce9500cb013400e4063809a25dc4e1873d23460f5c1e984ff100e0c2c1cc87770026229202ccf370afe39e2023c04d126d009e2288026807f153c01340078b2a001a01ec5cb000d00e62e78006806f13dc00340338e9a00ca01ac053010100262d585ad001100169998004804701340114003800610da016d52d0009008e0218420804300fc151400f80064a7a002c04d000a008c0078021128e0c9c35a919123d6524c0f2802d0dba1c1a016c6b5128e524c19380348043008403c4005800a2d9a011c00507e9007600283f8803719a40134005805a013400287a280133264003400581520024002840e801300240544017809a4a92004c027001222dc2748017009a01941238ccf00b20e1c5da4017802e103c12e80a904a2091c01380a909d2002445b8047199e0ffc1fb861b023e0e1c1ca92a31212006a00bc047151a103c35d80a9003a00dc01e8017064e4fa43ba8039006a)) (q (ReplayFast.packedGroup 3 0x1f400e800901ae031461e80191256106c14480070072124403c804901210026000808503224fbc0268fc7200202047d0809b005201443fe804d255d0006000800380c6016a000c0850106007400b800300fa023c000805900ce0024022806f00e601c4028802a801301344fc800380ce0104005800300ce000403e808f003a0164042854d009a081400780090bd2220442e801100d22f645f2800d16850046042854d009a2f6c5a28be7001b00347b5400f8016007402680248017000c03e808f00ce00740008059010a1534026873f0742002c10287790012026c4e180510025002e03380408007019c020801d002e) (q (ReplayFast.packedGroup 1 0x4002802900aa026a000c00100fa023a000c08500060004041852f003a0024003816b216a0062003c05b007a0214001800101064fbc295852f0102) (ReplayFast.packedGroup 0 0xce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32469 : (runProg 6 (evenMask 217) (s32469,get4 s32469 0) p32469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z4797,Z774,Z774⟩,⟨Z1729,(R (R Z5522 u93 93) u100 100),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z7059,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z166 u20 20),Z3759,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z948 84),(R Z4951 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,(R Z5688 u100 100),Z1925,Z1925⟩,⟨(R u84 Z2699 84),Z7375,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z387,(R Z4060 u78 78),Z387,Z387⟩,⟨(R u71 Z1169 71),Z5198,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨Z2905,(R (R Z7689 u28 28) u92 92),Z2905,Z2905⟩⟩,⟨⟨Z564,(R Z4472 u100 100),Z564,Z564⟩,⟨Z1461,Z5367,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6846 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u78 78),Z4833,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1762 u100 100),(R Z5571 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2596,(R (R (R Z7132 u28 28) u92 92) u104 104),Z2596,Z2596⟩⟩,⟨⟨Z269,Z3827,Z269,Z269⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4978 u78 78) u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1972 u104 104),Z5750,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7458,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z450,(R Z4097 u78 78),Z450,Z450⟩,⟨(R u84 Z1219 84),(R Z5250 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2216 107),(R (R Z6558 u28 28) u92 92),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2956 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4510 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1560,Z5403,Z1560,Z1560⟩,⟨(R u126 Z2382 126),(R Z6874 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4863,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨Z2634,(R (R Z7217 u28 28) u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z5000 u78 78) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5854,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,(R (R Z7529 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R Z488 u78 78),(R Z4266 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1271 121),Z5317,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2236 107),(R (R Z6721 u28 28) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 Z3033 57),(R (R Z7768 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4684,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1604,Z5433,Z1604,Z1604⟩,⟨Z2431,Z6924,Z2431,Z2431⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4930 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1839,(R Z5658 u100 100),Z1839,Z1839⟩,⟨Z2665,(R Z7278 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3988,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5029 u78 78),Z1129,Z1129⟩,⟨Z2052,(R (R Z6062 u28 28) u92 92),Z2052,Z2052⟩,⟨(R u117 Z2862 117),(R (R Z7595 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4392 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1363 u28 28),Z5346,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,(R (R Z6783 u28 28) u92 92),Z2262,Z2262⟩,⟨(R (R Z3119 u92 92) u128 128),Z7813,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4750 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,(R (R Z6992 u28 28) u92 92),Z2463,Z2463⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z4803,Z780,Z780⟩,⟨Z1736,(R (R Z5527 u93 93) u100 100),Z1736,Z1736⟩,⟨(R u121 Z2542 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3764,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z969,(R Z4959 u78 78),Z969,Z969⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5693 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2710 84),Z7409,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4068 u78 78) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),Z5207,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6410 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2929 u104 104) u128 128),(R (R Z7695 u28 28) u92 92),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z574,(R Z4484 u100 100),Z574,Z574⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5375,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2326,(R Z6851 u104 104),Z2326,Z2326⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u78 78),(R Z4838 u100 100),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1787 u43 43),(R Z5579 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2607,Z7146,Z2607,Z2607⟩⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4984 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1976 u104 104),Z5772,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7481 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨Z1224,(R Z5255 u100 100),Z1224,Z1224⟩,⟨(R u107 Z2221 107),Z6602,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2963 121),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,Z4578,Z609,Z609⟩,⟨Z1571,Z5409,Z1571,Z1571⟩,⟨(R Z2396 u78 78),Z6881,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z4883,Z882,Z882⟩,⟨Z1827,Z5635,Z1827,Z1827⟩,⟨Z2644,(R (R Z7250 u28 28) u92 92),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5005 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2848 u53 53),Z7562,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4286,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1288,Z5326,Z1288,Z1288⟩,⟨(R u107 Z2240 107),(R (R Z6738 u28 28) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z3048 121),Z7774,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4734 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1620 30),(R Z5443 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2435,(R (R Z6936 u28 28) u92 92),Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3726,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R Z4937 u78 78),Z908,Z908⟩,⟨(R Z1894 u53 53),(R Z5664 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2669,Z7299,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5040 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z6150 u104 104),Z2083,Z2083⟩,⟨(R u117 Z2866 117),Z7614,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4416 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1381,(R Z5352 u100 100),Z1381,Z1381⟩,⟨(R u107 Z2269 107),Z6791,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3204 126),(R Z7825 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5497,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z6996 u28 28) u92 92) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z790,(R Z4816 u93 93),Z790,Z790⟩,⟨Z1746,(R Z5532 u93 93),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7077 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4968 u78 78) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1955,(R Z5700 u100 100),Z1955,Z1955⟩,⟨(R u117 Z2749 117),(R (R Z7445 u28 28) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4081 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5229 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2175,Z6518,Z2175,Z2175⟩,⟨(R u57 Z2945 57),(R (R Z7734 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z581,(R Z4488 u100 100),Z581,Z581⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5380,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2336,(R Z6858 u104 104),Z2336,Z2336⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4846 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),(R Z5588 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,(R Z7163 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z296,Z3840,Z296,Z296⟩,⟨(R u117 Z1056 117),(R Z4989 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z7508,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z469,Z4228,Z469,Z469⟩,⟨Z1232,Z5275,Z1232,Z1232⟩,⟨(R u107 Z2225 107),(R Z6634 u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7753 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4650,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1586,Z5416,Z1586,Z1586⟩,⟨Z2411,Z6894,Z2411,Z2411⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z4888,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨Z2651,(R (R Z7255 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R Z5011 u78 78),Z1114,Z1114⟩,⟨Z2038,Z5986,Z2038,Z2038⟩,⟨(R u117 Z2852 117),(R (R Z7578 u28 28) u92 92),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z514,Z4320,Z514,Z514⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5330 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2254,Z6746,Z2254,Z2254⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7787 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4738 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5451 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2441,(R Z6941 u104 104),Z2441,Z2441⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4941 u78 78),Z917,Z917⟩,⟨Z1902,(R Z5670 u100 100),Z1902,Z1902⟩,⟨Z2677,Z7318,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z343 7),Z4026,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5048 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z7639,Z2878,Z2878⟩⟩,⟨⟨Z548,(R Z4423 u100 100),Z548,Z548⟩,⟨(R Z1389 u92 92),(R Z5357 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2275 107),(R (R Z6829 u28 28) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3211⟩,⟨⟨(R u71 Z749 71),Z4786,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z7011 u104 104),Z2487,Z2487⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,(R Z4826 u100 100),Z802,Z802⟩,⟨Z1758,(R Z5548 u93 93),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7108 u28 28) u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z4973 u78 78) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1960,Z5714,Z1960,Z1960⟩,⟨(R u117 Z2758 117),(R (R Z7449 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4093 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5240,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2185,(R (R Z6542 u28 28) u92 92),Z2185,Z2185⟩,⟨(R u121 Z2951 121),(R (R Z7740 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z590,(R Z4502 u100 100),Z590,Z590⟩,⟨Z1553,Z5397,Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z6865,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u65 Z847 65),Z4852,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5593 u100 100),Z1819,Z1819⟩,⟨Z2629,(R (R Z7192 u28 28) u92 92),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R Z4995 u78 78) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),(R (R Z7522 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z481,Z4248,Z481,Z481⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2232 107),(R Z6682 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3020 57),(R (R (R Z7761 u28 28) u92 92) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4665,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5425 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2426 u43 43),Z6911,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z4924 u78 78),Z899,Z899⟩,⟨Z1835,(R Z5653 u100 100),Z1835,Z1835⟩,⟨Z2659,(R Z7267 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R Z3927 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z5016 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨Z2856,(R (R Z7591 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z519 u43 43),(R Z4372 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,(R Z5337 u93 93),Z1341,Z1341⟩,⟨Z2258,(R Z6759 u104 104),Z2258,Z2258⟩,⟨(R (R Z3092 u58 58) u64 64),Z7806,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨Z2451,(R (R Z6972 u28 28) u92 92),Z2451,Z2451⟩,Z3427⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3753,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4946 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1911 117),(R Z5682 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2693,(R (R (R Z7357 u28 28) u92 92) u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z363 71),Z4046,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5194 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6254 u28 28) u92 92),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2897,(R (R Z7650 u28 28) u92 92),Z2897,Z2897⟩⟩,⟨⟨Z555,Z4464,Z555,Z555⟩,⟨Z1393,(R Z5362 u100 100),Z1393,Z1393⟩,⟨Z2287,(R (R Z6842 u28 28) u92 92),Z2287,Z2287⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z765,Z4792,Z765,Z765⟩,⟨Z1720,(R Z5515 u93 93),Z1720,Z1720⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7043 u28 28) u92 92),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z4798,Z776,Z776⟩,⟨Z1732,(R (R Z5524 u93 93) u100 100),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z7060,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u84 Z179 84),Z3760,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),(R (R Z4952 u78 78) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z5690 u100 100),Z1928,Z1928⟩,⟨(R u84 Z2701 84),(R Z7390 u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4064 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5201,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z6362 u28 28) u92 92),Z2151,Z2151⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R Z7690 u28 28) u92 92),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4474 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1464,Z5370,Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6847 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z807 u78 78),Z4835,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1763,(R Z5574 u93 93),Z1763,Z1763⟩,⟨Z2598,(R (R Z7133 u28 28) u92 92),Z2598,Z2598⟩⟩,⟨⟨Z270,Z3828,Z270,Z270⟩,⟨(R u84 Z1019 84),(R (R Z4979 u78 78) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1973 u104 104),Z5768,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7459,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z452,(R Z4099 u78 78),Z452,Z452⟩,⟨(R u84 Z1220 84),(R Z5251 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2217 107),(R (R Z6562 u28 28) u92 92),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2957 121),(R (R Z7746 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4530,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1566,Z5405,Z1566,Z1566⟩,⟨(R u126 Z2386 126),(R Z6876 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4865,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨Z2635,Z7225,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1084 30),(R (R Z5001 u78 78) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2833,Z7537,Z2833,Z2833⟩⟩,⟨⟨(R Z489 u78 78),(R Z4268 u100 100),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2237 107),Z6723,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3045 121),Z7769,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨(R Z1605 u93 93),Z5436,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2432 107),Z6925,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3386⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨(R u84 Z905 84),(R Z4931 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R Z5660 u100 100),Z1871,Z1871⟩,⟨Z2666,Z7288,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),(R Z3996 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5036 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,(R Z6082 u104 104),Z2053,Z2053⟩,⟨(R u117 Z2863 117),(R (R Z7596 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4396 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1364 u28 28),Z5347,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u43 43),Z6785,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7815,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4768,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5493,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z6993 u28 28) u92 92),Z2472,Z2472⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z782,Z4812,Z782,Z782⟩,⟨Z1738,(R (R Z5529 u93 93) u100 100),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7073,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z194,Z3775,Z194,Z194⟩,⟨(R u84 Z997 84),(R Z4963 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5695 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2713 u100 100),(R (R Z7413 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4072 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z6486,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7701,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z576,(R Z4485 u100 100),Z576,Z576⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5376,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2330,Z6852,Z2330,Z2330⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z4839 u100 100),Z811,Z811⟩,⟨Z1788,(R Z5584 u93 93),Z1788,Z1788⟩,⟨Z2608,(R Z7147 u104 104),Z2608,Z2608⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z1044,(R Z4985 u78 78),Z1044,Z1044⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7484,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z461,(R Z4200 u93 93),Z461,Z461⟩,⟨(R u84 Z1225 84),(R Z5256 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2222 107),(R Z6610 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7750 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z620,Z4622,Z620,Z620⟩,⟨Z1574,Z5410,Z1574,Z1574⟩,⟨Z2401,(R (R Z6891 u28 28) u92 92),Z2401,Z2401⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z4884,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,Z5636,Z1828,Z1828⟩,⟨Z2645,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5006 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5954,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u53 53),Z7564,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z493,Z4292,Z493,Z493⟩,⟨(R u30 Z1305 30),(R Z5327 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2241 107),Z6740,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z3055 121),(R Z7777 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z705,(R Z4735 u78 78),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5444 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),Z6937,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z4938 u78 78) u93 93),Z909,Z909⟩,⟨(R Z1897 u53 53),(R Z5665 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2671,Z7300,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5041 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6154,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2868,(R Z7623 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z540,(R Z4420 u93 93),Z540,Z540⟩,⟨Z1384,(R Z5353 u100 100),Z1384,Z1384⟩,⟨(R u107 Z2271 107),(R (R Z6796 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3205 126),Z7827,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4782,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5498,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6997 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,(R Z4819 u93 93),Z791,Z791⟩,⟨Z1755,(R Z5534 u93 93),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7085 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4969 u78 78) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1956,(R Z5705 u100 100),Z1956,Z1956⟩,⟨(R u117 Z2751 117),(R (R Z7446 u28 28) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4083 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z5230 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z6526,Z2177,Z2177⟩,⟨(R u57 Z2946 57),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z583,(R Z4490 u100 100),Z583,Z583⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5381,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),Z6859,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4847 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R Z5590 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,(R Z7165 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u117 Z1062 117),(R (R Z4991 u78 78) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),(R (R Z7512 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z6646,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4654,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1588,(R (R Z5419 u93 93) u100 100),Z1588,Z1588⟩,⟨(R Z2422 u43 43),Z6895,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z4903,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1832,Z5646,Z1832,Z1832⟩,⟨Z2655,Z7261,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R Z5013 u78 78),Z1118,Z1118⟩,⟨Z2041,(R (R Z5990 u28 28) u92 92),Z2041,Z2041⟩,⟨(R u117 Z2853 117),(R (R Z7588 u28 28) u92 92),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4322 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5332 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2255,(R (R Z6754 u28 28) u92 92),Z2255,Z2255⟩,⟨(R u121 Z3059 121),(R Z7798 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4739 u78 78) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5452 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2443,Z6955,Z2443,Z2443⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z4942 u78 78),Z932,Z932⟩,⟨(R u117 Z1903 117),(R Z5671 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,(R (R Z7322 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z344 7),Z4030,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5050 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6214 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2884,(R (R Z7645 u28 28) u92 92),Z2884,Z2884⟩⟩,⟨⟨Z550,(R Z4424 u100 100),Z550,Z550⟩,⟨(R Z1390 u92 92),(R Z5358 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u107 Z2278 107),(R (R Z6839 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3231⟩,⟨⟨(R u71 Z751 71),(R Z4787 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5510 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,Z7014,Z2493,Z2493⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z803,Z4828,Z803,Z803⟩,⟨(R Z1759 u100 100),(R Z5549 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7128 u28 28) u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z4974 u78 78) u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1968,Z5732,Z1968,Z1968⟩,⟨(R u117 Z2761 117),(R (R Z7450 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4094 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5241,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2186,(R (R Z6546 u28 28) u92 92),Z2186,Z2186⟩,⟨(R u121 Z2952 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4504 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1554,Z5398,Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6867,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4856,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5595 u100 100),Z1820,Z1820⟩,⟨Z2630,Z7193,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1078 30),(R (R Z4996 u78 78) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),(R (R Z7524 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z482,Z4256,Z482,Z482⟩,⟨(R u57 Z1251 57),Z5310,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2233 107),(R Z6686 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3022 57),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨(R Z1601 u93 93),(R Z5428 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2428 107),(R Z6912 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R (R Z4925 u78 78) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,(R Z5655 u100 100),Z1836,Z1836⟩,⟨Z2660,Z7270,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),(R Z5018 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,(R Z6010 u104 104),Z2048,Z2048⟩,⟨Z2858,(R (R (R Z7592 u28 28) u92 92) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z522,(R (R Z4374 u93 93) u100 100),Z522,Z522⟩,⟨Z1355,(R Z5338 u93 93),Z1355,Z1355⟩,⟨Z2259,Z6762,Z2259,Z2259⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7808 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6978,Z2454,Z2454⟩,Z3430⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z943,(R Z4947 u78 78),Z943,Z943⟩,⟨(R u117 Z1914 117),(R Z5684 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,(R (R Z7358 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z365 71),(R Z4056 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5195,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6262,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7665,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z557,Z4467,Z557,Z557⟩,⟨(R u30 Z1450 30),Z5363,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2294 u100 100),(R (R (R Z6843 u28 28) u92 92) u104 104),(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z768,Z4793,Z768,Z768⟩,⟨Z1723,(R Z5518 u93 93),Z1723,Z1723⟩,⟨(R (R Z2505 u104 104) u128 128),Z7045,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z4799 u93 93),Z777,Z777⟩,⟨Z1734,(R (R Z5525 u93 93) u100 100),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7061,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u84 Z181 84),Z3762,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),(R (R Z4954 u78 78) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R Z5691 u100 100),Z1931,Z1931⟩,⟨(R u84 Z2705 84),Z7393,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4065 u78 78) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5202,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6382 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),(R (R (R Z7692 u28 28) u92 92) u104 104),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4476 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5372,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6848,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z808 u78 78),Z4836,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1764 u100 100),(R Z5575 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2599,(R (R Z7134 u28 28) u92 92),Z2599,Z2599⟩⟩,⟨⟨Z271,Z3829,Z271,Z271⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4980 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1974 u104 104),Z5769,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7463 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z453,(R Z4116 u78 78),Z453,Z453⟩,⟨(R u84 Z1221 84),(R Z5252 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2219 107),(R (R Z6566 u28 28) u92 92),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2961 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨Z1568,Z5406,Z1568,Z1568⟩,⟨(R u126 Z2388 126),Z6878,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z4866,Z859,Z859⟩,⟨Z1825,Z5616,Z1825,Z1825⟩,⟨Z2640,(R (R Z7248 u28 28) u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5002 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2834,Z7548,Z2834,Z2834⟩⟩,⟨⟨Z490,Z4276,Z490,Z490⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2238 107),Z6725,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3046 121),(R Z7771 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4722,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u107 Z2433 107),Z6926,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R u84 Z906 84),(R Z4932 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R Z5661 u100 100),Z1873,Z1873⟩,⟨Z2667,(R (R Z7297 u28 28) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5037 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,Z6086,Z2054,Z2054⟩,⟨(R u117 Z2864 117),Z7601,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4400 u93 93),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1378,Z5349,Z1378,Z1378⟩,⟨(R Z2267 u43 43),Z6786,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3121 u92 92),Z7817,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z739 71),Z4771,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6994 u28 28) u92 92),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R Z4813 u93 93),Z783,Z783⟩,⟨Z1743,(R (R Z5530 u93 93) u100 100),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7074,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4966 u78 78) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5696 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2746 117),(R Z7418 u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u78 78) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5222 u93 93),Z1184,Z1184⟩,⟨Z2171,(R (R Z6494 u28 28) u92 92),Z2171,Z2171⟩,⟨(R u57 Z2939 57),(R Z7725 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z577,(R Z4486 u100 100),Z577,Z577⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5377,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2332,Z6856,Z2332,Z2332⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4842 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5586 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2610,Z7150,Z2610,Z2610⟩⟩,⟨⟨(R Z294 u78 78),Z3835,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1046 u53 53),(R Z4986 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z5776,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7491 u28 28) u92 92),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z462,(R Z4206 u100 100),Z462,Z462⟩,⟨(R u84 Z1226 84),(R Z5257 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2223 107),Z6614,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7751 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨Z1584,Z5411,Z1584,Z1584⟩,⟨Z2404,Z6892,Z2404,Z2404⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4886,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,Z5637,Z1829,Z1829⟩,⟨Z2647,(R (R Z7253 u28 28) u92 92),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R Z5009 u78 78),Z1108,Z1108⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨Z2850,Z7566,Z2850,Z2850⟩⟩,⟨⟨Z496,Z4308,Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5328 u93 93) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z6741,Z2242,Z2242⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7778,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4736 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5446 u100 100),Z1640,Z1640⟩,⟨(R u107 Z2439 107),Z6938,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z4939 u78 78),Z910,Z910⟩,⟨Z1899,(R Z5666 u100 100),Z1899,Z1899⟩,⟨Z2672,(R Z7302 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z341 7),Z4020,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5044 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z6162,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2869,Z7628,Z2869,Z2869⟩⟩,⟨⟨Z546,(R Z4421 u100 100),Z546,Z546⟩,⟨Z1386,(R Z5355 u100 100),Z1386,Z1386⟩,⟨(R u107 Z2272 107),(R (R Z6808 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3207 126),Z7828,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4784,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,(R (R Z6999 u28 28) u92 92),Z2481,Z2481⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,(R Z4824 u93 93),Z794,Z794⟩,⟨Z1756,(R Z5540 u93 93),Z1756,Z1756⟩,⟨Z2560,(R (R Z7097 u28 28) u92 92),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z4971 u78 78) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,(R Z5707 u100 100),Z1957,Z1957⟩,⟨(R u117 Z2755 117),(R (R Z7447 u28 28) u92 92),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4084 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R Z5233 u93 93),Z1206,Z1206⟩,⟨Z2180,(R (R Z6534 u28 28) u92 92),Z2180,Z2180⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7737 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z585,(R Z4492 u100 100),Z585,Z585⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5390,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),Z6861,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4848 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z5591 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,Z7173,Z2620,Z2620⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1070 u93 93),(R (R Z4992 u78 78) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z7518,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z476,Z4236,Z476,Z476⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2228 107),Z6666,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3018,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4661,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1589,(R Z5421 u93 93),Z1589,Z1589⟩,⟨(R Z2423 u43 43),(R Z6896 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z4921 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,Z5650,Z1833,Z1833⟩,⟨Z2656,Z7265,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3915,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5014 u78 78),Z1121,Z1121⟩,⟨Z2042,Z5998,Z2042,Z2042⟩,⟨(R u117 Z2854 117),(R (R Z7589 u28 28) u92 92),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z517 u43 43),Z4342,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1339 u94 94),(R Z5333 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2256,Z6756,Z2256,Z2256⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7799,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4741 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5453 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u107 Z2444 107),(R (R Z6961 u28 28) u92 92),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z4944 u78 78),Z935,Z935⟩,⟨(R u117 Z1905 117),(R Z5680 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,(R (R Z7353 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5054 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2885,(R (R (R Z7647 u28 28) u92 92) u104 104),Z2885,Z2885⟩⟩,⟨⟨Z551,Z4442,Z551,Z551⟩,⟨(R Z1391 u92 92),(R Z5360 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2281,(R (R Z6840 u28 28) u92 92),Z2281,Z2281⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z754,Z4788,Z754,Z754⟩,⟨Z1706,(R Z5511 u93 93),Z1706,Z1706⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7029 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,Z4831,Z804,Z804⟩,⟨(R Z1760 u100 100),(R Z5550 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7129 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u84 Z1015 84),(R (R Z4976 u78 78) u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u117 Z2764 117),(R (R Z7451 u28 28) u92 92),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,(R Z4095 u78 78),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5247 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2187,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2187,Z2187⟩,⟨(R u121 Z2953 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4506 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1557,Z5401,Z1557,Z1557⟩,⟨(R u126 Z2377 126),(R Z6869 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4861,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5596 u100 100),Z1821,Z1821⟩,⟨Z2632,Z7194,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z4997 u78 78) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5850,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R (R (R Z7526 u28 28) u92 92) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z486,(R Z4259 u93 93),Z486,Z486⟩,⟨(R u121 Z1265 121),Z5312,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2234 107),Z6702,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z3029 57),(R (R Z7764 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,Z4670,Z654,Z654⟩,⟨(R Z1602 u93 93),(R Z5429 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2429,(R (R Z6922 u28 28) u92 92),Z2429,Z2429⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z4926 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R Z5656 u100 100),Z1837,Z1837⟩,⟨Z2661,(R Z7273 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z3947,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),(R Z5019 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2049,Z6022,Z2049,Z2049⟩,⟨Z2859,(R (R Z7593 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4376 u93 93) u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R Z5339 u93 93),Z1358,Z1358⟩,⟨Z2260,(R (R Z6769 u28 28) u92 92),Z2260,Z2260⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7809 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4748 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R (R Z6982 u28 28) u92 92),Z2459,Z2459⟩,Z3434⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),(R Z4949 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,(R Z5685 u100 100),Z1919,Z1919⟩,⟨(R u84 Z2696 84),(R (R Z7360 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4057 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5196 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6286,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7669,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4468,Z559,Z559⟩,⟨(R u30 Z1453 30),Z5365,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2295,(R (R Z6844 u28 28) u92 92),Z2295,Z2295⟩,Z3256⟩,⟨⟨Z770,Z4794,Z770,Z770⟩,⟨Z1724,(R Z5519 u93 93),Z1724,Z1724⟩,⟨(R (R Z2506 u104 104) u128 128),Z7046,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,Z4800,Z779,Z779⟩,⟨Z1735,(R (R Z5526 u93 93) u100 100),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z7063 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z958,(R Z4956 u78 78),Z958,Z958⟩,⟨Z1937,(R Z5692 u100 100),Z1937,Z1937⟩,⟨(R u84 Z2707 84),(R (R Z7401 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4067 u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6386,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7693 u28 28) u92 92),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z573,(R Z4482 u100 100),Z573,Z573⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5374,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2323,Z6849,Z2323,Z2323⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,Z4837,Z809,Z809⟩,⟨Z1765,(R Z5576 u93 93),Z1765,Z1765⟩,⟨Z2602,(R (R Z7135 u28 28) u92 92),Z2602,Z2602⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4981 u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨(R (R u117 Z2771 117) u125 125),Z7466,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z456,(R Z4120 u78 78),Z456,Z456⟩,⟨Z1223,(R Z5253 u100 100),Z1223,Z1223⟩,⟨(R u107 Z2220 107),Z6594,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2962 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z603,Z4562,Z603,Z603⟩,⟨Z1569,Z5407,Z1569,Z1569⟩,⟨(R u126 Z2391 126),Z6879,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z4867,Z864,Z864⟩,⟨Z1826,Z5633,Z1826,Z1826⟩,⟨Z2642,(R (R Z7249 u28 28) u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1090 30),(R Z5004 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2021 71),Z5862,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2843,(R Z7559 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z491 u78 78),Z4284,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1282 u93 93),Z5325,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u107 Z2239 107),(R Z6726 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7772,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4724,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R u107 Z2434 107),(R Z6927 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z4934 u78 78),Z907,Z907⟩,⟨Z1893,(R Z5662 u100 100),Z1893,Z1893⟩,⟨Z2668,Z7298,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z4006,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5039 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R (R Z6130 u28 28) u92 92),Z2055,Z2055⟩,⟨(R u117 Z2865 117),Z7608,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4412 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1379,Z5350,Z1379,Z1379⟩,⟨Z2268,(R Z6788 u104 104),Z2268,Z2268⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7823 u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4774,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5496,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2476 u46 46),(R (R Z6995 u28 28) u92 92),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z784,(R (R Z4814 u93 93) u100 100),Z784,Z784⟩,⟨Z1744,(R (R Z5531 u93 93) u100 100),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7075,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5699 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2748 117),(R (R Z7444 u28 28) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,(R (R Z5223 u93 93) u100 100),Z1191,Z1191⟩,⟨Z2173,(R Z6514 u104 104),Z2173,Z2173⟩,⟨(R u57 Z2940 57),(R (R Z7733 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z579,(R Z4487 u100 100),Z579,Z579⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5379,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2334,Z6857,Z2334,Z2334⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4843 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5587 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2611,(R Z7158 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u117 Z1053 117),(R Z4988 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7502 u28 28) u92 92),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z464,(R Z4208 u100 100),Z464,Z464⟩,⟨Z1228,Z5270,Z1228,Z1228⟩,⟨(R u107 Z2224 107),Z6622,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7752 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z638,Z4649,Z638,Z638⟩,⟨Z1585,Z5415,Z1585,Z1585⟩,⟨Z2409,Z6893,Z2409,Z2409⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z4887,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1830,Z5642,Z1830,Z1830⟩,⟨Z2649,(R (R Z7254 u28 28) u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,(R Z5010 u78 78),Z1112,Z1112⟩,⟨Z2036,Z5978,Z2036,Z2036⟩,⟨(R Z2851 u53 53),(R (R Z7568 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z499,(R Z4316 u93 93),Z499,Z499⟩,⟨Z1322,(R Z5329 u93 93),Z1322,Z1322⟩,⟨Z2253,(R Z6743 u104 104),Z2253,Z2253⟩,⟨(R u121 Z3057 121),Z7783,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4737 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5447 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u107 Z2440 107),Z6939,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3732,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R (R Z4940 u78 78) u100 100),Z915,Z915⟩,⟨(R u117 Z1900 117),(R Z5669 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2674,Z7305,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z342 7),Z4022,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5045 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6194 u28 28) u92 92),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2876,(R (R Z7633 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z547,(R Z4422 u100 100),Z547,Z547⟩,⟨(R Z1388 u92 92),(R Z5356 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2274 107),Z6814,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7844 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4785 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5508,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z7007,Z2484,Z2484⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z801,(R Z4825 u93 93),Z801,Z801⟩,⟨Z1757,(R Z5544 u93 93),Z1757,Z1757⟩,⟨Z2576,Z7103,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4972 u78 78) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1959,Z5710,Z1959,Z1959⟩,⟨(R u117 Z2757 117),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4092 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5234 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2183,(R (R Z6538 u28 28) u92 92),Z2183,Z2183⟩,⟨(R u121 Z2949 121),(R (R Z7739 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z587,(R Z4494 u100 100),Z587,Z587⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5391,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),(R Z6864 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4849,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R Z5592 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2623,Z7179,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z4994 u78 78) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z7520,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z480,Z4244,Z480,Z480⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2230 107),(R Z6674 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3019 57),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4662,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1598,(R Z5424 u93 93),Z1598,Z1598⟩,⟨Z2425,Z6909,Z2425,Z2425⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R (R Z4923 u78 78) u93 93),Z895,Z895⟩,⟨Z1834,Z5652,Z1834,Z1834⟩,⟨Z2658,Z7266,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R Z3918 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R Z5015 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨(R u117 Z2855 117),(R (R Z7590 u28 28) u92 92),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z518 u43 43),Z4368,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5334 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2257,Z6757,Z2257,Z2257⟩,⟨Z3071,Z7801,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z719 7),(R Z4744 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5466,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u107 Z2446 107),Z6967,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3425⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R Z938 u20 20),(R Z4945 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1909 117),(R Z5681 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2683,(R (R Z7355 u28 28) u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z362 71),Z4042,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5055 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6226,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2888,(R (R Z7648 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z553,Z4448,Z553,Z553⟩,⟨(R Z1392 u92 92),(R Z5361 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2284,(R (R Z6841 u28 28) u92 92),Z2284,Z2284⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z758,Z4789,Z758,Z758⟩,⟨Z1712,(R Z5514 u93 93),Z1712,Z1712⟩,⟨(R Z2503 u128 128),Z7032,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u78 78),Z4832,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1761 u100 100),(R Z5570 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2589,(R (R Z7130 u28 28) u92 92),Z2589,Z2589⟩⟩,⟨⟨Z268,Z3826,Z268,Z268⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4977 u78 78) u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1971 u104 104),Z5740,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7457,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z440,(R Z4096 u78 78),Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5248 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2188,(R (R Z6554 u28 28) u92 92),Z2188,Z2188⟩,⟨(R u121 Z2955 121),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4508 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1558,Z5402,Z1558,Z1558⟩,⟨(R u126 Z2380 126),Z6872,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4862,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5597 u100 100),Z1822,Z1822⟩,⟨Z2633,Z7213,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1081 30),(R (R Z4999 u78 78) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1997 7),Z5852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,(R (R Z7527 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z487 u78 78),(R Z4260 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5313 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2235 107),Z6710,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z3031 57),(R (R Z7765 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨(R Z1603 u93 93),(R Z5431 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2430,Z6923,Z2430,Z2430⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z4927 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R Z5657 u100 100),Z1838,Z1838⟩,⟨Z2663,Z7274,Z2663,Z2663⟩⟩,⟨⟨Z334,(R Z3976 u78 78),Z334,Z334⟩,⟨(R Z1128 u94 94),(R Z5020 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z6026,Z2050,Z2050⟩,⟨Z2860,(R (R Z7594 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨Z525,(R Z4384 u93 93),Z525,Z525⟩,⟨Z1361,(R Z5340 u100 100),Z1361,Z1361⟩,⟨Z2261,Z6777,Z2261,Z2261⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7810 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4749 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5472,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6988,Z2461,Z2461⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z947 84),(R Z4950 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,(R Z5687 u100 100),Z1924,Z1924⟩,⟨Z2697,Z7368,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z368 71),(R Z4059 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5197,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R (R Z6310 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7680 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z561,(R Z4470 u100 100),Z561,Z561⟩,⟨(R u30 Z1455 30),Z5366,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2310,(R (R Z6845 u28 28) u92 92),Z2310,Z2310⟩,Z3257⟩,⟨⟨Z771,Z4796,Z771,Z771⟩,⟨Z1726,(R (R Z5521 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2507,(R (R Z7058 u28 28) u92 92),Z2507,Z2507⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32469 ok32469)
