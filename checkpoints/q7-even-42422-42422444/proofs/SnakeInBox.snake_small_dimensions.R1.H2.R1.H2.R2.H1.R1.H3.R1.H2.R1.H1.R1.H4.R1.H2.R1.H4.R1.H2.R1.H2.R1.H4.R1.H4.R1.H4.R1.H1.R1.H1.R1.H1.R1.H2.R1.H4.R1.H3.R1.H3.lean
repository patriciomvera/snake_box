import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s40791 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 8781397866791225835556) (lf 90117)) (node (lf 123705863954585) (lf 119856096297036) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 954863182198439990) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 7305577260705321746440) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 684626317392527492) (lf 3539301) (lf 7305703380186586021930) (lf 684626317392527492)) (node (lf 7046832165) (lf 126450951569419) (lf 7046832165) (lf 7046832165)) (node (lf 128106595131529) (lf 9371927876426256826426) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 7453277314084833198088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 981868290979348504) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 9150485864056349065240) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 954873078876897352) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 7453223273088327909388) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 1144014369970962486) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 981894675969933356) (lf 1564735) (lf 1564735)) (node (lf 51133398278219) (lf 1035944469373681748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 7010510428015306260502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3293511) (lf 8781442902787499622436) (lf 1204359)) (node (lf 3422871587) (lf 116554944118795) (lf 3422871587) (lf 3422871587)) (node (lf 954873085387358340) (lf 981884781036519478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 8559964864919107715080) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 101166881636400) (lf 9887797105876965343236)) (node (lf 102266058326154) (lf 900803493190008856) (lf 102266058326154) (lf 102266058326154)) (node (lf 113263322349706) (lf 8265042170506912530496) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176132714901618730) (lf 882780299661443080) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5704425491) (lf 105557411594251) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 981868288362102808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 1035937872303915080) (lf 14698569875) (lf 14698569875)) (node (lf 66528440295513) (lf 101164465717260) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698111123) (lf 1035930178205564986) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405471) (lf 116554944118828) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410617757850) (lf 119853881786458) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 368677) (lf 119853479051275) (lf 368677) (lf 368677)) (node (lf 15503843527) (lf 9371981917422762115126) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798918) (lf 828752500516749320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3375485) (lf 108863999901766) (lf 1302667)) (node (lf 4228243499) (lf 819738701776470040) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 8486457142587358347328) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 5682263784414951669772) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256524826167014998022) (lf 126453166161964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 9371981900930087698456) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295908500) (lf 1008926169741606988) (lf 14295908500) (lf 14295908500)) (node (lf 14093884496544902529118) (lf 6125057704176870785044) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846487) (lf 105562445217856) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 126450683117612) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12913288357382577569822) (lf 1117015860944126048) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3490139) (lf 855785095410728998) (lf 188423)) (node (lf 88859811120685952352403462) (lf 123154631311456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 900822187169611834) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941351) (lf 7453232278088559411208) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 139647037456395) (lf 8560181070686570725444) (lf 3288473609)) (node (lf 1450033) (lf 864774696439644184) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1035933474525855808) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 5903651734897633214476) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768329) (lf 954863185621057590) (lf 18143619768329) (lf 18143619768329)) (node (lf 1116998273120780440) (lf 1008908577555300396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 1117019159478976588) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 981894678989979720) (lf 12819095703) (lf 12819095703)) (node (lf 106115221553312) (lf 9150422830154240180278) (lf 106115221553312) (lf 106115221553312)) (node (lf 17114587295) (lf 5460866824533992112136) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 747685504979615776) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 7453250307880231714852) (lf 155659)) (node (lf 15100813465) (lf 126452897726540) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 1035927976699068470) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 5903633718300100444168) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 900803498022609030) (lf 3359083) (lf 101166478983210) (lf 900803498022609030)) (node (lf 1333122667527847972) (lf 1144040758250029158) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8560226109437932765320) (lf 102261695742010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016103) (lf 891813890416492552) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 83572212662296) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 83569595219992) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9371900862525073948744) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 8781388846397831544844) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635278484) (lf 900822189384204346) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823350956091) (lf 1117002666804314156) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 1035944469642133588) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3162443) (lf 101166076330020) (lf 1335435)) (node (lf 11476967587) (lf 116557561544788) (lf 11476967587) (lf 11476967587)) (node (lf 116561655931012) (lf 9371927874227233570870) (lf 116561655931012) (lf 116561655931012)) (node (lf 57731139018789) (lf 6493947543058389352456) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3506547) (lf 882802289893998640) (lf 647185)) (node (lf 26941055082509) (lf 1008889885857513496) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 9371846814931498893376) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324271) (lf 7674737322161552801800) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981044251920580612) (lf 116557292929068) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 9371927857734559154200) (lf 105015777091763) (lf 105015777091763)) (node (lf 46734814781461) (lf 1035937872572366920) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307046488) (lf 882782498684698636) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8043618172539877081226) (lf 1116994970222805003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 1144030862041055276) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241869901) (lf 9150621008329054142554) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 6272640667264605274138) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 999889283538681892) (lf 9463472261)) (node (lf 6778363941) (lf 119853881704459) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 7379562422871689527354) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 7453223270889304653832) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433735) (lf 3473789) (lf 114361558040656) (lf 1433735)) (node (lf 7449600047) (lf 7084387477402337886232) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 981890278594658368) (lf 6375989323) (lf 6375989323)) (node (lf 16040927441) (lf 6272559594774731063308) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615582834835) (lf 136348502523948) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 900819985864507436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005383) (lf 1117012562409111628) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388959) (lf 8560027921910960783380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112411) (lf 105560230330379) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 126450951569452) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 1117019159478976612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 6125057710773940551712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1044936279760633894) (lf 1237127)) (node (lf 819750800901554310) (lf 1144037459110920203) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 981886979388571706) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394278) (lf 8560036922513145774088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 819738704125280280) (lf 8781587035567761784900) (lf 5436219409)) (node (lf 35737416605713) (lf 864774698050256920) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 1144019866924957760) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059))) (node (node (lf 48930482233365) (lf 981884783653765174) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 1116994970222805036) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 1144050653250650188) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 109957874253831) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 8043645207327418089526) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051153) (lf 6124949611188743929864) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522869) (lf 101165807894560) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 828759099465662500) (lf 548883)) (node (lf 106113677861009) (lf 981901276059746388) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 8043735279319965663286) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 3506539) (lf 7674701312056231444522) (lf 352267)) (node (lf 1400875) (lf 136348770959466) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 136355080093896) (lf 1044936277747367944) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10403111059) (lf 83572212711448) (lf 10403111059) (lf 10403111059)) (node (lf 169328146415636) (lf 1143997876692156440) (lf 169328146415636) (lf 169328146415636)) (node (lf 12470404363979179180050) (lf 981894677043822664) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 981886982408585274) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 123151745384492) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584816600607743361050) (lf 1144030862041235540) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 8781505945485701529622) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3342667) (lf 7305793448880598712356) (lf 1597603)) (node (lf 12013854883) (lf 1117009265149542484) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 3408249) (lf 8191264192615101841456) (lf 647199)) (node (lf 1351104630041640972) (lf 1116976278525018136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132727140421) (lf 105559827775552) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503584176538181550126) (lf 8781541966586139164680) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268876933) (lf 119852807585803) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 9150593950447406153752) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 9372062992111659581512) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708339384) (lf 8560199054298754662412) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10805747853) (lf 900825487650652224) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309471) (lf 119853881704492) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7010528444612839030810) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 8781650068370359042084) (lf 10000375941)) (node (lf 11074289796) (lf 1144034160575987723) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874311) (lf 8486367067296275890234) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 8560027915313891016712) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695919) (lf 3383707) (lf 7674728344649111994430) (lf 1695919)) (node (lf 16040468655) (lf 8043618169236979400728) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9371927879724791709760) (lf 7449862223) (lf 7449862223)) (node (lf 1908913) (lf 7231790286609372577804) (lf 1908913) (lf 1908913))) (node (node (lf 12282175639) (lf 139646432804875) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 1008906378532012076) (lf 106115288719513) (lf 106115288719513)) (node (lf 14966907031) (lf 123152416637004) (lf 14966907031) (lf 14966907031)) (node (lf 140204243271870) (lf 7305658332095684329492) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375858207) (lf 1144019866924613643) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 139646433312812) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 1144050653250650212) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 7010501426313609642016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1140924421) (lf 3440993) (lf 7453376409769309945894) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 7114358795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 8043735281518988918842) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 864774700399067160) (lf 8781695121958818873412) (lf 14026940557)) (node (lf 105564995960976) (lf 9371810764144247308312) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396576851988690042896) (lf 1008916274136842312) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 6272613637970259607564) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421454856) (lf 100064618643510) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11585104749883086422042) (lf 981890277923356716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287234073) (lf 981901274113589332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 720658409657204758) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808763408) (lf 1035937874518523976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 900819986133090358) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 7305541231908302716936) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7674638258362913259556) (lf 1204357)) (node (lf 8265006124671624741008) (lf 1008922871206674443) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681079912863791333380) (lf 954863183674900534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7453160220494521352200) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3285391) (lf 7674755355251759988778) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 1144050654123114616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 9372062984415078187066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000575549514) (lf 855758701897170952) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 14161240211) (lf 100064618266668) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 954846691000483864) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 8486511190180933402696) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7453277316283856453644) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897410068490) (lf 1008908580441292858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 136347495530540) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 1008926170412744794) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 891795195497594902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1008926169741606919) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 1116992771199893558) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616135) (lf 720650713075810312) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 3506553) (lf 936853188446388286) (lf 1187975)) (node (lf 3288719399) (lf 819738700165857304) (lf 3288719399) (lf 3288719399)) (node (lf 12249052440094493458444) (lf 1144019866924712000) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114718415) (lf 999873890375893000) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 123154631229484) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669463) (lf 1116976278525476888) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200348022960848916) (lf 1035944469373550668) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007675) (lf 6124994653782087483412) (lf 1007675) (lf 1007675))) (node (node (lf 10335977612) (lf 981890277923356683) (lf 10335977612) (lf 10335977612)) (node (lf 140200551833759) (lf 1035951066443415596) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701903) (lf 1144037459110953056) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 7674611231267590848538) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7453277330577507614758) (lf 13221666949)) (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 7822320309438543102010) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 3506559) (lf 8191264200311683235902) (lf 2214731789)) (node (lf 12819226791) (lf 837753100688637976) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1035933474257403968) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 666609716570521612) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 864791193073483830) (lf 1253401) (lf 1253401)) (node (lf 105565532897432) (lf 1144014369366392876) (lf 105565532897432) (lf 105565532897432)) (node (lf 122059885166742) (lf 7114358860) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 954873077803057159) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272048) (lf 7822257256844736544822) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967070879) (lf 1144050653250650218) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 8191093047033168429088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 8781559997477323096102) (lf 79791760533807327459983364)) (node (lf 3288653833) (lf 136348770959460) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 9150539925943575281722) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274597) (lf 828759097586614280) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879587985) (lf 83571944030232) (lf 1044943972181147718) (lf 11879587985)) (node (lf 417811) (lf 8265042148516679974936) (lf 417811) (lf 417811)) (node (lf 123709085573321) (lf 1117002666804346952) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 828752500785184780) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 100064618692662) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454618) (lf 105560230330412) (lf 104466155454618) (lf 104466155454618)) (node (lf 12691792317210304249880) (lf 8486511196778003169364) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 828752501456273430) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 1144024264971190283) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 900819987743703094) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 6124985639985762959368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 7674593222366639472676) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 6494019616045590200356) (lf 155653)) (node (lf 123708011454623) (lf 123154631229516) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336097181763) (lf 981884780365316150) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 7674512142180183867400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7379382255801213173892) (lf 3359079) (lf 7453277332776530870314) (lf 7379382255801213173892)) (node (lf 7046733833) (lf 126453166194790) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035209) (lf 1008908577824047162) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032805) (lf 792708307113869320) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 1008889888475185176) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9371846792941266337816) (lf 12282388643) (lf 12282388643)) (node (lf 14027399313) (lf 8486457146985404858440) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 7674584201973245181964) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 1144014369366392843) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 1008916274136809516) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398278171) (lf 116555346903124) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3342663) (lf 882806693040783396) (lf 1335431)) (node (lf 6644097059) (lf 116557561495636) (lf 6644097059) (lf 6644097059)) (node (lf 109964384813188) (lf 8486484158687564480566) (lf 109964384813188) (lf 109964384813188)) (node (lf 15504007331) (lf 6051225685288554807304) (lf 15504007331) (lf 15504007331))) (node (node (lf 79174300680324) (lf 3391859) (lf 999900284157935664) (lf 79174300680324)) (node (lf 26941055131685) (lf 83567984345112) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593516682) (lf 900825485301841984) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 109960223064108) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512780695877238806) (lf 8486484142194890063896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 109958277136456) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484952) (lf 999900281742016524) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14698373275) (lf 102261695397899) (lf 14698373275) (lf 14698373275)) (node (lf 140200686117051) (lf 1035944469373550636) (lf 140200686117051) (lf 140200686117051)) (node (lf 999919527894007962) (lf 1117012562409193562) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 7453205266386399789082) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 7674755351953225105444) (lf 2483200005)) (node (lf 6778363941) (lf 119856096378970) (lf 6778363941) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 1116992771199942710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 7010501413119470108680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 3391869) (lf 111063023157322) (lf 1433739)) (node (lf 7449468971) (lf 8486322012608304431128) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 954868681233039424) (lf 6376005711) (lf 6376005711)) (node (lf 1958121) (lf 5903624713299868942348) (lf 1958121) (lf 1958121))) (node (node (lf 10256632912558071889926) (lf 7113900039) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 1116976278525526040) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112082825364) (lf 119853479051340) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544902529086) (lf 6493992585651732906004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128799) (lf 1035933476472012864) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 7114358828) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321435) (lf 1144037459111002208) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 101165405241370) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3162463) (lf 891813892429758502) (lf 319495)) (node (lf 127005338427555) (lf 1117015861950873696) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166948361) (lf 9150485882748046737466) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 7674593206973476683784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 83571943768088) (lf 909834882774548548) (lf 5435957257)) (node (lf 35737416622125) (lf 7822284261949826400280) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 9150620994035402981440) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 6051225687487578062860) (lf 1007699) (lf 1007699))) (node (node (lf 48930482233367) (lf 954863185889493046) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261784) (lf 102261292744748) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 1144040757645852748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 882786896731209748) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 981894679258415176) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 5534653800828964536328) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 7453250305681208459296) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7674611236765148987428) (lf 286731)) (node (lf 12953329809) (lf 7114162187) (lf 12953329809) (lf 12953329809)) (node (lf 55530505183301) (lf 100062672289846) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 6051207670890045292552) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1138699) (lf 3391851) (lf 999900283755282474) (lf 1138699)) (node (lf 1333122666856742920) (lf 1144040758518464614) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1044945627757707400) (lf 1116994970223149114) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 909828288926007304) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570224147) (lf 1035911486239457304) (lf 5570224147) (lf 5570224147)) (node (lf 837769598262853778) (lf 1035911484024651800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107603027) (lf 8265123239698251857992) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 7453232280287582666764) (lf 17114800375) (lf 17114800375))) (node (node (lf 828746454143238280) (lf 102259682131979) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356211759) (lf 1144024264971190316) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961290) (lf 9150621005030519259220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 909828289865531414) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1044936279626416164) (lf 1597579)) (node (lf 12013838499) (lf 1117009263874179079) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1008906378800791606) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 7305604282303086018568) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 253963) (lf 3539315) (lf 7674737344151785357360) (lf 253963)) (node (lf 11068262641749675245580) (lf 83569594957848) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 954868679756578880) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 891787498916200456) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876947) (lf 116553870049291) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 1008889886126374936) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 9150620998433449492552) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712122600) (lf 7674737324360576057356) (lf 16712122600) (lf 16712122600))) (node (node (lf 10805797013) (lf 1116994971498381370) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117039) (lf 1008926169741606956) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 9371981937213971415130) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 7453232287984164061210) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 1044925280483475492) (lf 10000343173)) (node (lf 6778298373) (lf 1117012563415990362) (lf 6778298373) (lf 6778298373)) (node (lf 57729259987013) (lf 864793388137316410) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 7674584199774221926408) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695879) (lf 3506557) (lf 127555697705048) (lf 1695879)) (node (lf 11879702699) (lf 7379535382582227583000) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 8486484164185122619456) (lf 7449731147) (lf 7449731147)) (node (lf 16040927409) (lf 6493920523659648335884) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268893331) (lf 136347495268363) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 100060658843692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005335) (lf 1144034160575987788) (lf 14967005335) (lf 14967005335)) (node (lf 140204310257855) (lf 6494001592850987663380) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1117019159478976556) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1144040757645852772) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 6272631663363885400096) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1368199) (lf 3342687) (lf 7305793449980110340134) (lf 1368199)) (node (lf 1035923583015338118) (lf 126452897726564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 1008908577555447866) (lf 57729796874249) (lf 57729796874249)) (node (lf 8781695141208057757862) (lf 8781397851398063046664) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 819738704393715736) (lf 999906875724726340) (lf 9731940489)) (node (lf 4362477585) (lf 8486367048604578218008) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 9372062987713613070400) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 7305604284502109274124) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 1008906381149601846) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909034) (lf 900825483422728236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 8265123246295321624660) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 936830092259754004) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293663) (lf 109960223293512) (lf 53330676293663) (lf 53330676293663)) (node (lf 6644342851) (lf 864791190724673590) (lf 6644342851) (lf 6644342851)) (node (lf 53332690051105) (lf 6272523563778688778248) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 7453340377673756033056) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7231916400593078714404) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 981901273039798283) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505150469) (lf 8265096208204882935862) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 3539307) (lf 8191210146121038413866) (lf 614411)) (node (lf 58827831877675) (lf 139646433312779) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 9371981919621785370682) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 1071957875511640072) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013723795) (lf 1116976279532273688) (lf 12013723795) (lf 12013723795)) (node (lf 20669825044) (lf 8043735262827291246616) (lf 20669825044) (lf 20669825044)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 7453250294686092181516) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738740763) (lf 981886979388424203) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 6711509036) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1144030862041055239) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 9371954895824997842998) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603338648727093284) (lf 828750301493461000) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647215) (lf 3424633) (lf 936845485422542896) (lf 647215)) (node (lf 1351106279510409228) (lf 1143997876691894296) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 1035933474257207360) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 909801897425715208) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295441557) (lf 119856096297004) (lf 14295441557) (lf 14295441557)) (node (lf 135802505339063) (lf 9371954879332323426328) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200349672429731908) (lf 981901273039798348) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1040507) (lf 8781559983183671934988) (lf 1040507) (lf 1040507))) (node (node (lf 87971266199692) (lf 105562176585792) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866551) (lf 1117012562409111596) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034767) (lf 1035951066443448416) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326235) (lf 7231889373497756303386) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 6494019617145101828134) (lf 11074117765)) (node (lf 11074289796) (lf 123154362826848) (lf 11074289796) (lf 11074289796)) (node (lf 44535120453641) (lf 864793390150582330) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 8781388844198808289288) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842271574581133446) (lf 3408255) (lf 882809986475393086) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8264979098121896673304) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1008911876358930496) (lf 14027448523) (lf 14027448523)) (node (lf 1712305) (lf 7305577262904345001996) (lf 1712305) (lf 1712305))) (node (node (lf 12282159251) (lf 837769595309211702) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 100062269456428) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577716375) (lf 1117015860944044108) (lf 16577716375) (lf 16577716375)) (node (lf 140204243140798) (lf 747678907909849108) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829787) (lf 109956263641095) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 1144050653250650156) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 1117019159479009382) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375405) (lf 7231862355198526914592) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677860873) (lf 3490145) (lf 7674737338654227218470) (lf 1677860873)) (node (lf 3288653861) (lf 9329000548) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 8265096210403906191418) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7305676339897124077576) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 864774695634010123) (lf 8781560015069509140550) (lf 10805715081)) (node (lf 1466419) (lf 900803493458673688) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 109957874286664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 6125057699778824273932) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929301) (lf 100064887078966) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 1008911876090232876) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 9150566961834990714964) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884619280) (lf 1117002667811340360) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 630578720528236552) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 7231871364596804927524) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 792723700276658212) (lf 1335429)) (node (lf 2617548835) (lf 1008922874092453972) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 9150539923744552026166) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024035) (lf 7674521149379438624776) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 3309935) (lf 8191264189316566958122) (lf 1663115)) (node (lf 837765199679471754) (lf 819738698689380376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 900825483691229248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 8781505937789120135176) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7748434236364146507923) (lf 100059182366731) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 9150539907251877609496) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794259) (lf 1008916274808094792) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 8560081960708442816524) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 102261292744715) (lf 12550660251) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 139646433067052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244874) (lf 9150593986731289870426) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211543) (lf 8560181045397803286550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 8781532974780047196196) (lf 4630585349)) (node (lf 1351717) (lf 1008926172627337306) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1144014369366769718) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 3539321) (lf 104465953390654) (lf 1302673)) (node (lf 4228259887) (lf 7822239225953552613400) (lf 4228259887) (lf 4228259887)) (node (lf 12249052438445024641036) (lf 8043735284817523802176) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718383) (lf 1044909887320686600) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 6711246859) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1143997876692353048) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544200349672429617172) (lf 116555346772044) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 25502367836) (lf 828744804740546580) (lf 25502367836) (lf 25502367836))) (node (node (lf 10738630796) (lf 1008911876090232843) (lf 10738630796) (lf 10738630796)) (node (lf 7084410014100092207262) (lf 123152416636972) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451359) (lf 1035951066711900256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 8191120065332397817882) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7674638259462424887334) (lf 13221798021)) (node (lf 3691372583) (lf 1035951068926492768) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 8043681238323460374586) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 7010510420318724866056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 3539327) (lf 936853182003937342) (lf 3288473613)) (node (lf 16040452263) (lf 9150422813661565763608) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 105560230625344) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 864791188308672523) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 900822184887795756) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830104726) (lf 136347495727180) (lf 135254830104726) (lf 135254830104726)) (node (lf 3187075) (lf 101165002588180) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 954873081225707592) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272032) (lf 8264979114614571089974) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612367) (lf 101166076616740) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506477) (lf 8781388857392947822624) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499205) (lf 3424613) (lf 936839987864404006) (lf 110510650499205)) (node (lf 7046832167) (lf 139647037456484) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 8265123232001670463546) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 7010555456314998652936) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 954846692946640920) (lf 936859779073704010) (lf 14027071633)) (node (lf 3959873587) (lf 900803495069286424) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 1144024264971223112) (lf 14027448521) (lf 14027448521)) (node (lf 135255098540210) (lf 7010501415318493364236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349911) (lf 100064887128118) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155389082) (lf 1116998268757737516) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691900403601361141784) (lf 1008922871877861460) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178765) (lf 7231862349700968775702) (lf 3178765) (lf 3178765))) (node (node (lf 12953329823) (lf 116557292929100) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 900819988146356278) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 6493920521460625080328) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 747687704002871332) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 828755800930730020) (lf 286725)) (node (lf 10805780625) (lf 9060515916) (lf 10805780625) (lf 10805780625)) (node (lf 55530505150531) (lf 1008906378532192310) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101313232) (lf 666607517547266056) (lf 15101313232) (lf 15101313232))) (node (node (lf 900799099506311300) (lf 3408231) (lf 8560081977201117233194) (lf 900799099506311300)) (node (lf 7046832137) (lf 1117019160485757030) (lf 7046832137) (lf 7046832137)) (node (lf 1044949476249747652) (lf 9150593969139103825978) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258185) (lf 8560081958509419560968) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812111379) (lf 83571944226840) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 954846689524023320) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 954873079279550536) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 8191093036038052151308) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715631349897) (lf 864793392096739386) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244527) (lf 109957874253868) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398212635) (lf 1117009263874310228) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 747680007421476886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3408201) (lf 891813892295540772) (lf 1597575)) (node (lf 6644129827) (lf 1035944471588290644) (lf 6644129827) (lf 6644129827)) (node (lf 954873085387358340) (lf 981884781439172662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 126459072495778) (lf 6125012661583527231496) (lf 126459072495778) (lf 126459072495778))) (node (node (lf 139275) (lf 3424627) (lf 1044936280431722544) (lf 139275)) (node (lf 26941055131661) (lf 954846689523761176) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860392116362) (lf 900825485704495168) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826438324327) (lf 8781532959386884407304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5704458261) (lf 109960491499564) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503480342) (lf 981868288764755992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48933972369429) (lf 1117002666804543560) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161192) (lf 7453340366678639755276) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073901723) (lf 102263910383674) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372719) (lf 116555346772012) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321755) (lf 1144034160576069722) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 6272631660065350516762) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 936838888352776228) (lf 4630683653)) (node (lf 827429) (lf 1035947770123173978) (lf 827429) (lf 827429)) (node (lf 1646665) (lf 1144014369366818870) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 7231862342004387381256) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695883) (lf 3416479) (lf 999910180299456586) (lf 1695883)) (node (lf 4228243495) (lf 819738702179123224) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 1958097) (lf 6051198665889813790732) (lf 1958097) (lf 1958097))) (node (node (lf 10256632915856673923078) (lf 7113900043) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 1143997876692402200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 1035947767908483148) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544902398014) (lf 7231862348601457147924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612447) (lf 1035933476740448320) (lf 6375612447) (lf 6375612447)) (node (lf 9371806279240076607646) (lf 136347495727148) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195727) (lf 9372063005305799114848) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 999900282681540634) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3244383) (lf 909828290939273254) (lf 581639)) (node (lf 127005875298467) (lf 1117015862219309152) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 9371846811632964010042) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 747672310840082440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 83565836697611) (lf 8560199085085080240196) (lf 3288604689)) (node (lf 4362477615) (lf 8043645190834743672856) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 9371981922920320254016) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 6125012663782550487052) (lf 1007667) (lf 1007667))) (node (node (lf 48929945346057) (lf 981884783385329718) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 1035930175722176556) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 136347495776332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1008916276754251848) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 864791189114060854) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 8191120068630932701216) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 8191120070829955956772) (lf 548875)) (node (lf 15100813457) (lf 136348502523980) (lf 15100813457) (lf 15100813457)) (node (lf 42336097181701) (lf 1116992771199696950) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101198496) (lf 6124994647185017716744) (lf 15101198496) (lf 15101198496))) (node (node (lf 106507) (lf 3441003) (lf 1044936280029069354) (lf 106507)) (node (lf 1333122667527847944) (lf 136348502524010) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1044949476249747592) (lf 1144016568390025274) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 101164197281800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 83569997447175) (lf 10134659219) (lf 10134659219)) (node (lf 20669939748) (lf 83569997873176) (lf 20669939748) (lf 20669939748)) (node (lf 5704933443) (lf 981894676641169480) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 6494019602851450667020) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278472) (lf 954865384644313146) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823350956087) (lf 116553870311468) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961242) (lf 9371981933915436531796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 101165136805910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1071957877390688292) (lf 1335443)) (node (lf 15235063971) (lf 1117009264881107028) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603338648727339044) (lf 6051252706886319079432) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385035) (lf 3252619) (lf 891809489148756016) (lf 385035)) (node (lf 1351106279510458404) (lf 1035911484024389656) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 51132458688581) (lf 981890277923455040) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438291503) (lf 8191246156226359771144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235091) (lf 116557561364524) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 8486511163792654336024) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 1117002666804592712) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905708339384) (lf 7674755338759085572108) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10805797005) (lf 1144016568994218042) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117023) (lf 119853479051308) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1117012562409242714) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 6494019610548032061466) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 1071946878650351652) (lf 11074084997)) (node (lf 11074289796) (lf 1117012563684425818) (lf 11074289796) (lf 11074289796)) (node (lf 40136939708425) (lf 8265006138411358617658) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726957799) (lf 738665111585325064) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433759) (lf 3539325) (lf 1071984267011932264) (lf 1433759)) (node (lf 11879702695) (lf 837753098675372056) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 981890278997311552) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 828743704692031500) (lf 16040730801) (lf 16040730801))) (node (node (lf 100615985504407) (lf 136348770959404) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 954863182198259756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161600663) (lf 123152013983820) (lf 14161600663) (lf 14161600663)) (node (lf 140203773386943) (lf 828753600833699860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1144040757645852716) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 136347495776356) (lf 17114603743) (lf 17114603743)) (node (lf 3195179) (lf 6493992592248802672672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3375457) (lf 7674728331454972461094) (lf 1630343)) (node (lf 1035927981061849222) (lf 126450683117579) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 102261292892218) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076843046387410583718) (lf 6494019600652427411464) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 837753097467133963) (lf 1044942872669519940) (lf 10805715085)) (node (lf 12953460911) (lf 864774698452910104) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395921) (lf 954873077803089992) (lf 53331750395921) (lf 53331750395921)) (node (lf 13651140118577370775602) (lf 7453178237092054122508) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 48930482233353) (lf 1008906378532012043) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957909018) (lf 105558217064492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 981901273710936148) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 6272586621870053474326) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 109957874253835) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 8486367065097252634678) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 6493884492663606050824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 7674755349754201849888) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7305703376888051138596) (lf 1106053)) (node (lf 123708011454617) (lf 981901276328181844) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042021381) (lf 954863183272247350) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806339) (lf 7231799291609604079624) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 3211631) (lf 882798991359115306) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 139647305891946) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 1116994970223198266) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1116976279800709144) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 954846690597830680) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 9371927884122838220872) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 8191120057635816423436) (lf 2089207) (lf 2089207))) (node (node (lf 10404224882845061103626) (lf 981886982677020730) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216705591) (lf 126450682921004) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 1008926170010091610) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 8560172038198548529174) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3391821) (lf 882795692824231972) (lf 1089541)) (node (lf 12013887651) (lf 1144030862645379156) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 1035927976699265078) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 891817192172601406) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 105560230428736) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 936823495189987336) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235077) (lf 123154362794028) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 1035911484024848408) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 1008922871206674508) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007723) (lf 5903633724897170210836) (lf 1007723) (lf 1007723))) (node (node (lf 10738679956) (lf 954868683179196480) (lf 10738679956) (lf 10738679956)) (node (lf 140200551866527) (lf 1144034160575987756) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 123152416669792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 7305676349792728727578) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 828759099599880230) (lf 13221601413)) (node (lf 11074289796) (lf 123152013983755) (lf 11074289796) (lf 11074289796)) (node (lf 57730333745223) (lf 9150449853951027707962) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288167) (lf 6272640657369000624136) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3441023) (lf 7674737351848366751806) (lf 1187857)) (node (lf 12819226795) (lf 837753100285984792) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8486511185782886891584) (lf 14027448519) (lf 14027448519)) (node (lf 15638077617) (lf 7453151215494289850380) (lf 15638077617) (lf 15638077617))) (node (node (lf 12282224791) (lf 837769590141796363) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297241) (lf 100062672109612) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577519767) (lf 1144037459110920268) (lf 16577519767) (lf 16577519767)) (node (lf 140203706269886) (lf 8191120062033862934548) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829783) (lf 109956263641099) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 7379535399074901999670) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 1144040757645885542) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 7305649331493499338784) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 891803991590617126) (lf 4899086345)) (node (lf 2617548809) (lf 136348502524004) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 954865382295502906) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755045) (lf 7453250292487068925960) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 864774700667502616) (lf 936857580050448454) (lf 11879456905)) (node (lf 450611) (lf 7822320290746845429784) (lf 450611) (lf 450611)) (node (lf 12396644407632502259728) (lf 1035937872303718472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 6272631652368769122316) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 1035927978913873974) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 105559827677228) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 9371927890719907987540) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 6272631657866327261206) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 1117002668079775816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 53332555735073) (lf 5903624711100845686792) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8191147092427720228900) (lf 1597573)) (node (lf 2885984291) (lf 116554944118791) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 9371900852629469298742) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181459523) (lf 675614716802023432) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 3342703) (lf 8560199070791429079082) (lf 1155085)) (node (lf 95668988559498) (lf 837753097467297816) (lf 95668988559498) (lf 95668988559498)) (node (lf 120410416439491) (lf 7822320312737077985344) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355992209000575352874) (lf 7305793433487435923464) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1220629) (lf 100064886702124) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 9371900836136794882072) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 855785093665898508) (lf 2023607) (lf 2023607))) (node (node (lf 14698143899) (lf 102263910334522) (lf 14698143899) (lf 14698143899)) (node (lf 106115691405495) (lf 981901273039798316) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489244826) (lf 9371954915616207143002) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 909809594007109654) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 3020202019) (lf 119853479051271) (lf 3020202019) (lf 3020202019)) (node (lf 15503794375) (lf 1035927976967716918) (lf 15503794375) (lf 15503794375)) (node (lf 57731273252903) (lf 6272631650169745866760) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 3187075) (lf 1044939579503476798) (lf 1433745)) (node (lf 7449485359) (lf 8043600154838469885976) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 1071931485487562760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 30238650343447) (lf 9328951340) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1035911484293300248) (lf 105015642841239) (lf 105015642841239)) (node (lf 117112149942421) (lf 1117009263874179148) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 675621313871790100) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 105562176782400) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548590) (lf 1117015860944044076) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12913153249393756454942) (lf 9150621011627589025888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 7453277323980437848090) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3440987) (lf 792724799788285990) (lf 1105927)) (node (lf 6912598055) (lf 123154362876000) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 7231871349203642138632) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 83571943604235) (lf 7674737355146901635140) (lf 5435957261)) (node (lf 16040583343) (lf 9371783742546483036184) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1116998268758032448) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 900819985864507399) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 954865381221548076) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254024700054) (lf 139646433263692) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195139) (lf 7305766418486741418004) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 954873077803057163) (lf 12819095707) (lf 12819095707)) (node (lf 106115624206496) (lf 837769592960401462) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612319) (lf 882795695173042212) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522861) (lf 6494001599448057430048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 110511187370117) (lf 3457381) (lf 828759099868315690) (lf 110511187370117)) (node (lf 7046750217) (lf 139646433263627) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035269) (lf 981886980059775034) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032807) (lf 7231916385199915925512) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 954846693215076376) (lf 1044949469739286608) (lf 14027202705)) (node (lf 3959840803) (lf 8486403077401597247512) (lf 3959840803) (lf 3959840803)) (node (lf 15101206735) (lf 8043735289215570313288) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 1116992772206690358) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816283967642) (lf 109956263641132) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 738672808166719510) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 116553870311435) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600452128) (lf 828743704423596040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 8191102056431446442020) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7231889378995314442276) (lf 548869)) (node (lf 12953329817) (lf 6711509003) (lf 12953329817) (lf 12953329817)) (node (lf 55531042021443) (lf 100062269636662) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101313184) (lf 5682272789415183171592) (lf 15101313184) (lf 15101313184))) (node (node (lf 900803497552822404) (lf 3424615) (lf 909828291207708714) (lf 900803497552822404)) (node (lf 1333091880531165192) (lf 1117019160754192486) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 936859236700815496) (lf 1035930175722520634) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032777) (lf 855785093397463048) (lf 8121032777) (lf 8121032777))) (node (node (lf 5570207763) (lf 83569594793995) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 981868287690899480) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 9150539933640156676168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 8560027917512914272268) (lf 8523800631) (lf 8523800631))) (node (node (lf 720660063086346376) (lf 864793387331960843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244511) (lf 109958276907052) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 1144030862041186388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3490121) (lf 936849888569327652) (lf 1204363)) (node (lf 11208532131) (lf 116555346771979) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 9150566945342316298294) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139264549) (lf 6272586614173472079880) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 253969) (lf 3473779) (lf 7305793455477668479024) (lf 253969)) (node (lf 24741897609229) (lf 981868287690637336) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 9150485886046581620800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 7453376393276635529224) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704425477) (lf 5100634123) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730988573316399126) (lf 9150566928849641881624) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995625029) (lf 1144024264971419720) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161176) (lf 7453367388276404027404) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120409073868947) (lf 1116994971229945914) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372703) (lf 1117009263874179116) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869909) (lf 1035947768177016922) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 7453223280784909303834) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 8191291207615796346916) (lf 4630814725)) (node (lf 3020201989) (lf 1035947770391609434) (lf 3020201989) (lf 3020201989)) (node (lf 44535120453701) (lf 9372062982216054931510) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 7305649318299359805448) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302663) (lf 3441021) (lf 1044946176573243466) (lf 1302663)) (node (lf 7449468967) (lf 9371765728147973521432) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 9371900858127027437632) (lf 5302214727) (lf 5302214727)) (node (lf 1958065) (lf 6124985642184786214924) (lf 1958065) (lf 1958065))) (node (node (lf 10256632915856606773254) (lf 9329000492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 9372062965723380514840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295793812) (lf 119853881704524) (lf 14295793812) (lf 14295793812)) (node (lf 14093884496544365527102) (lf 738671708655091732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595991) (lf 105562176831552) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 139646433263660) (lf 1581121) (lf 1581121)) (node (lf 140202833862875) (lf 126450951569508) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424553) (lf 7453340374375221149722) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122439) (lf 3277151) (lf 101166210547750) (lf 1122439)) (node (lf 127005875364007) (lf 1144037459715145824) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 954865381221695546) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266394310) (lf 8191102041038283653128) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 83572212203544) (lf 936856480538820676) (lf 5436088337)) (node (lf 4362477613) (lf 8265006119719660945432) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 1116998268758081600) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 981884780365135883) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 102261695397932) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 139646433312844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 891794095985967124) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 1008916274136809483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 6051162634893771505672) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506485) (lf 909828290536620064) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 8560054952304818077732) (lf 286739)) (node (lf 15101075617) (lf 136348770959436) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 1144014369366573110) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3457387) (lf 7453340383171314171946) (lf 221195)) (node (lf 1333122667527831560) (lf 136347495776267) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044949476249731208) (lf 1035930175990972474) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016073) (lf 999900281473581064) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 83571944275992) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 1116976278525280280) (lf 20669939732) (lf 20669939732)) (node (lf 6107586579) (lf 8486484168583169130568) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 828755799320117260) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635262088) (lf 954865384912748602) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823350956079) (lf 119852807847980) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608357357895706) (lf 1117009263874359380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3293515) (lf 855774095059959844) (lf 1597587)) (node (lf 11476983971) (lf 1117009263874179083) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 1008906379203444790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134550210374361710628) (lf 6125039683181291503624) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647179) (lf 3375481) (lf 909823887658270768) (lf 647179)) (node (lf 1351106279510458380) (lf 83569997611032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 8560181037701221892104) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 119855827861548) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1008889886529028120) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1144024264971468872) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122552) (lf 909804096448970764) (lf 16712122552) (lf 16712122552))) (node (node (lf 10403094669) (lf 1144016568389681163) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 1035947767908483116) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 1144034160576118874) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 828755800259641370) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 8560289139485441769508) (lf 13221568645)) (node (lf 1351842) (lf 1144034161180262490) (lf 1351842) (lf 1351842)) (node (lf 48933703852103) (lf 864793389747929146) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777095) (lf 8191093033839028895752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695903) (lf 3359103) (lf 7305793463174249873470) (lf 1695903)) (node (lf 12819243183) (lf 7822257240352062128152) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 1908945) (lf 7010429357724455305228) (lf 1908945) (lf 1908945))) (node (node (lf 10671562903) (lf 139647037456428) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 981884780365135916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 1035951066443415628) (lf 16577716423) (lf 16577716423)) (node (lf 140204243271902) (lf 7010510426915794632724) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596055) (lf 1144019867529101376) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 136347495776300) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 139646433312868) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 828752502127362080) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3408225) (lf 882796792335859750) (lf 1122313)) (node (lf 1035927981531652230) (lf 126453166162020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754491495030974873608) (lf 1116994970222952506) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9076870068535266164902) (lf 828755799051681800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 837753102903230488) (lf 1071964470836396100) (lf 11879456909)) (node (lf 12953460881) (lf 9150449835259330035736) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 981894675969966152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454868) (lf 1008906381418037302) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11585104751532957843482) (lf 954868679756480556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769417) (lf 8486484175180238897236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 109960491728968) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 864791191127326774) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7231754255613330292744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 6494001601647080685604) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7453277329477995986980) (lf 1138821)) (node (lf 123708011454609) (lf 1008922873824018516) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926090784102505085681668) (lf 8486457137089800208438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806307) (lf 7305586267904576503816) (lf 6778806307) (lf 6778806307))) (node (node (lf 1269899) (lf 3244399) (lf 8560172049193664806954) (lf 1269899)) (node (lf 90068884532266470469812234) (lf 1144050653854679160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99739700883462732043010058) (lf 1144016568390074426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 7453340364479616499720) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013756563) (lf 1143997877296545816) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 8486457120597125791768) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916739) (lf 1008916274405441608) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 8560054939110678544396) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404368998033136959498) (lf 1008908580172857402) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705583) (lf 7114162220) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 8191237164420267802660) (lf 1409359877)) (node (lf 15235113123) (lf 1144030862041055243) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 100062672486454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65428391796839) (lf 7305631303900850290696) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1187979) (lf 3473785) (lf 909831590682116158) (lf 1187979)) (node (lf 3288719403) (lf 7379517368183718068248) (lf 3288719403) (lf 3288719403)) (node (lf 12249052440094493458500) (lf 1116998268757835840) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 123151745122315) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 83569998069784) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544182333624451366932) (lf 116554944118860) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007707) (lf 6051207677487115059220) (lf 1007707) (lf 1007707))) (node (node (lf 10738679948) (lf 954868679756480523) (lf 10738679948) (lf 10738679948)) (node (lf 140200551833775) (lf 123152013983788) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034719) (lf 1117015860944076896) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3211609) (lf 7305703377987562766374) (lf 11074183301)) (node (lf 1351812) (lf 123154631262304) (lf 1351812) (lf 1351812)) (node (lf 48933166964745) (lf 900822185156345914) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 6494001586253917896712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140957193) (lf 3473791) (lf 891817185730150462) (lf 1140957193)) (node (lf 16040452267) (lf 8486340027006813945880) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 130857454665904) (lf 7674512144379207122956) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 6715326495144419672198) (lf 837769595577647158) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184537) (lf 1116992771199516716) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 126450683117644) (lf 135254830104774) (lf 135254830104774)) (node (lf 1148553160883421374) (lf 855785094202769428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 109960491532360) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 837769591349788726) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587355) (lf 9372063008604333998182) (lf 17114587355) (lf 17114587355)) (node (lf 3440941) (lf 738678305724858400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899151881) (lf 3375461) (lf 8560181054193896308774) (lf 4899151881)) (node (lf 7046750245) (lf 136347495727115) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 8486457139288823463994) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 8191120055436793167880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 900803497418096664) (lf 8560226107782356140102) (lf 14026940553)) (node (lf 483379) (lf 8043681219631762702360) (lf 483379) (lf 483379)) (node (lf 12396644407632368042000) (lf 109958276939848) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 6493992581253686394892) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 1035927979182309430) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454634) (lf 1035933474257109036) (lf 104466155454634) (lf 104466155454634)) (node (lf 12691900407449987481672) (lf 1008922871475208276) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260681) (lf 6493992586751244533782) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972919787536) (lf 1144024265575612488) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 8265042165009354391606) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 6051198663690790535176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 7453232293481722200100) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8560081973902582349860) (lf 1138823)) (node (lf 2886000675) (lf 116557293060180) (lf 2886000675) (lf 2886000675)) (node (lf 116561655931074) (lf 8265123229802647207990) (lf 116561655931074) (lf 116561655931074)) (node (lf 7181459491) (lf 8191029983444245594120) (lf 7181459491) (lf 7181459491))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 909828291610361904) (lf 9887652990688889487364)) (node (lf 102266259726474) (lf 864774695634173976) (lf 102266259726474) (lf 102266259726474)) (node (lf 981897982089117834) (lf 8043681241621995257920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355992207350703931434) (lf 7674728314962298044424) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 46730922074131) (lf 102258474057739) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578662) (lf 8265123213309972791320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 9371954905720602493000) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 909828289194442764) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 1008922871206674476) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060489179290) (lf 1035947767908565082) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277079) (lf 936831191771381782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 891802892078989348) (lf 2483134469)) (node (lf 6778298403) (lf 119855827943514) (lf 6778298403) (lf 6778298403)) (node (lf 15503777987) (lf 9150620988537844842550) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3219847) (lf 936857586492899398) (lf 1695889)) (node (lf 3154468903) (lf 8264961083723387158552) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 954868680830386240) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84022336846697872777953286) (lf 126450682658827) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 9150620972045170425880) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295908548) (lf 1144030862041055308) (lf 14295908548) (lf 14295908548)) (node (lf 69826438225983) (lf 720657310145576980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 105559827677195) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548574) (lf 1144037459110920236) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12913288357932668928030) (lf 9371981940512506298464) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260711) (lf 855785094605422618) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3473755) (lf 8560081975002093977638) (lf 73735)) (node (lf 6912663591) (lf 123152416636939) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 900822186766958650) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 7305658325498614562824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 136348770959367) (lf 891820484265033796) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 7379562404179991855128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1144019866924908608) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 900819990092513334) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475160) (lf 981886979388424236) (lf 136351858475160) (lf 136351858475160)) (node (lf 135254830006422) (lf 126450951569484) (lf 135254830006422) (lf 135254830006422)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 954873081494143048) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 8486340043499488362550) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114587343) (lf 936856482887630916) (lf 17114587343) (lf 17114587343)) (node (lf 3375413) (lf 7305658338692754096160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110511187435657) (lf 3506533) (lf 7010555475006696325162) (lf 110511187435657)) (node (lf 3288637449) (lf 139647305891940) (lf 3288637449) (lf 3288637449)) (node (lf 114912455598217) (lf 981886980462428218) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274569) (lf 7305703361494888349704) (lf 7047274569) (lf 7047274569))) (node (node (lf 7674638256168252833928) (lf 981868290710913048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840787) (lf 900803495471939608) (lf 3959840787) (lf 3959840787)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 7305649320498383061004) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954912905) (lf 1116992772475125814) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 954873077803057196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52233044189267) (lf 9371954912317672259668) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244301) (lf 6494001593950499291158) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910169) (lf 116557561364556) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 9371846809433940754486) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738332016672) (lf 7231790284410349322248) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 8560036937906308562980) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p40791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e3499128a50b4a14253478d816a1e34434889b0d614a2e25f805f07da4a2a946c05f2517114c2185289917a20f4278528780be114c21a5285804a034a941c6c90cd91e3e3c780b4a5031cfc2e0414180be05840a0527f8d2a126a93ec31504d149ee2f89266a4f3484c21a5277813a06da93ac7850169228e46288a30dd949ce02f803b08ca01e2938c5f109e949be02f81610289200e44c8802a4db48043d651ed802602d48f6875c8fa321a43e84817915a205a935c10d2451208e4038822a4d308a412647878f0e02d28f7c0b523de06522afc0b50abe13ba933c0b509ea157e2af8784a3f7089c8fd525d82c2497214ac3670529475e03591d6a4cb077416783c0a4c7024414a51a785ce0f3a3e3d1a70f8d49861c483caa4bf234c3fac8c50fe9497602f80df038207c409f925ba4021ee23e7c8990f9d496642288070f051e063e888690f01495e08e81b4a4ab22cc40647698ed22112929c2cd04d14946392924f8e7622c446288c2a49b1f943e4c89f0f91492e1ec818107b9481605d80c72409492610383daa387142c2b685a72385475e16691d6a2f345e42fd52478dfe1c9242dc8c510b549163518668a4871c0c392831f04f60f2a459c8b5116549063c680b4a47f13fc306484b918a212a91ec2f7061d48ee33a8c88a473083c1ee523785ee0c3291ac1dd078948ce33a9120a4630bec1ca836c919f234446791be810303cc0bc8080a45f1364069522d89ca178a915c227049948a603481e10662055a90fc2f7243d489e10f863f04c11ef645687bc8eeb22b43ba522580c20502911c16103e11d7e030875ea44303a405a521f861a468c1b647f391a21fca90ec0cf0789486e18691cda37a1c928b2c04b22c91df645f877ca2531bb439d912911411d168e68744a43347348df47718ee2233c8d447cd917e1f3290bc20f07c14856024804b0371484e4118769816a1da43c752118f1202d2907c3e5241b02d42188789241722b440e47c18f8221a4410520987da10da903c04d229148160258080a407026c26980d2a3ff47fc05a51fda3fa02d2900c8ad0f3947fe3ce88ad0f1147f63c59161027d1d7e05a87890ebe1e740a34799917a1e628f3c06123cd476e05a91db0ee547ee16c91f980d60cbc13451f791321eba8fac1c7027d47ce03380808f5722fc3d551f1917a20628f7c7ab23db22fc3c351eb87aa0f023adc75b23d31ed40f951e78212479605a87890ebe1e740a051e3821a055a3cfc79f11321efa8f0c799117a1dca8efc7b70f2722fc3c942578132095a8aac09b22a91d963b287c0a3bb234c445c8c51115095e16a829e849f093c00d82568353025c08881a8a3b722f43c251d980d60b648ebc22704d1021e0338086a3ab444439151d3803a00c4126513d809e44f28e8c705239f1d0c8e6c8cf0ee22306460873aa227025c0d443bf8dfe444a1dec3bf019a0ef28e5c6b30ea11fc638e835102a20c0c1a4476f8ede1fc28e4c11d0a81468e8d187f2a38f08c411986faa38b1a3439551c38a6a1db642887270eda22e28e0c151069546fe37f91a8a327464c3f951bd91621f8646287e08ed722cc3b5880d079546ee17083caa35f1cec2fe91af118546e638883530e5d46de114805304a146d63838744a36707b41e64809879a0c8440487eb91a21faa8d8c5f9109646be462886ea35b144c8d5c1330a8146a639987448fc71f8c1e691a78ed620328d2c8cf234723443ef51a1861e08b639d822d0fc5467e17a825f063d229645286ec909b22d4426519d8e161d428cdc5d123051e9e3b687a6a333015c12851978d121c3439683d10dad4656424885991a221628c9c8d1115d4646344872aa31f03e4178518d8d1e1caa8c5c20f0c1946263b587ef0641461e1bc837b060e0a728c2c8b50fc5460e17782ed01a54606016802f0c4945fe11b82d7053945f6169829ca2f717e48bcc8b3116a21c28bbc707071a0c7a8bacf29055242a28b9c5510a92046a8b8c06701ea02028b7c09b09b60fdc253516d9a7a1a0c69b5169a2d23ad42288eaaa2d345a475b84551d5145ae3878730a2d3119c2278eaea2cf01b438c8442a2cb019c079817f0105458e40f916191321e7a8afc06d09b6457622186538c92194c37d515b818a032c01951598c66455e39d887b045b22d4463422b845608b437d515589ba129a8a9c70f0e55454627280d2a29f1bbc37a855aa29b16d42fe514b81e6019c0c2808090c722f4431514980ce120c04251478e161cba8a2c06701ea02128a1c067090202122afc8bd107915662af86f10ab145062ad85590e3244fa24fc09b07e2127a89fc4d500da11c41f78442a27b019c07b847f010944ee0ec86032273135c2f1513780ce135423c8442a26b019c07b847f0105127e269849ea2671cec1e588c3118a202a898c7030ae61c9a897c54b031144b62d487370926162c895c73b10b244a646888c0a24f0b5c14f5125845e0a6a891c73709261a72890c7250c5a447e4588879918a21e288ec7370b52446e156873b0fb2227c46451198e6e16a42498590a22f16942c644f989f2140406951158dfe1ccc33686710ce61a8c889c7250e864446457910f91a2233a886c6f122170d5439751098dea1bc4336866705b609a2883c6870ade1ca2882c7030e4d440e28b85190065440636f830ca1ff1ce417d838306d5) (ReplayFast.packedGroup 6 0x450e0279142a6ab05dc0ab5353839a0c6409f53518a36170c2cd534f83aa0f5410c465f8cb2197c37d534d8c4a1bea9a5c5cd0c094d261fd83f90df53e2e7c590b6a68f10f458b534589aa110a9a1c5130a7d4d0644c885d0b154cfe8c68362a67b1ae43a7533b88e6110a99cc22d06214cde03481e101a54cd638a85cd0ea54cce234807926631de4997c84509e94cb60f18156a6570f441dd532982fa48a400c91f2a64f078416783d106620eea978c04b25e14c561e0931507854c962d288a6a64705f43d452bf80d24afa990c6110c614c7e07c930ea63b0344283531b8afa066298cc3d105e14c5e0f283baa62b0c041be5313809a09321d0c3a101a54c4616781e5254d45460f29150a61f0b3c17852cd83c201a496647b783e602843bec77d0f6d4c369548424a61716bc39d515185ba4542984c7950efd4c1e17b836aa60b093c7805303a46e468c1b5514981ee4522980c1e903654bfe18687e125fb202c1e552fb89aa141a97cc05325a94bde3a686c0a5eb00c4211525ba4b64892979c52f025147a641491e8a5e3060c8f9526da44a49b40cb528da51a1e42973d2e707751e5e3cb87608f031e0404f52ef80460932976c36507754bae1b49128a5d31d9c3ef52e785ba1d3a972c3e508614b8e1e98358a5c31c543a752df87de11cc21252dd8e9a0b741e152dba2ae18c296cc8590b154b5e18f876f0dd94b5607880a2a5a7480491252b38e7620441e652ab88464aa61fa83f30df54a861dd83bd05ba4a4638a85cd0e9d4a363cc9224a5031fac3ef527f8b5221d20bfc0f302fe012c8f95275918621cc2fc527181f6141a918c4b71072230a3dfc7bf22c2051a913c16123e9487e38e834e8fff1f343ff521980a6028a1a6d201028d0d161a286f306991f063e08430a41304240a3478980d61e228dac1cb23cd1d163998744a2bb01b48ae5169898e4a828afc3f722bd0a560488294a22f130c93848d1812649fa466c4d12501232e16292909193019491348c789924822462c73324310efe39983be917f19cc8b448bd80ce4aca45ac06d255522b603692a8828307040a048ab89824a32452c739243d227e39c9230913b1ccc8da407980be01e2350c7350d411a7639a869c8d3f1cd434f469b8e6a1a6a34cc7350d31163e39b858e8b171cdc2c54195811e065214bc091052d065e04781968333023c0cc443380ca10ca218c0650861027e046809e8933024c24c442f80ca10ba21bc065086d10d6032843484c3018c130414780c2051a0a1c061028505160308144827f018409f44978126125a050c08d01410a6604882988937024c24d47418e661d021b5c73906d5164639b85908b1b1cdc2c6489b8e6e445a1b8c73906e10dbe39c836e86db1ce41b647438e661d0a3a3c7330e8d226645a88a4910f22d444347ef916a1fba43dc8b510f521d646288aa906b231441a47d5918a1f523cac8ad0f2920a645e92748eb322f43ac4813917a20a2408c81310211ff640987fc8fd3204c3f447dd90261f723e5c8130f9521ce43a887290c321d4430485190ea214241cc8751071209e43a8826911f227c4474837913e20da43ec89f10f91d9e468876691132344444488391a2220a403c807113921ae403886a908b201c422486990d2226a288c8990a21219e44c88668f7722643dd475d917e1d7239dc8cd0e75230e465873a9157230c39d48a991921cea453c8c70e751bb645586ec914322a43764847914e1bb23b3c8a10dd91446423851080271d9c00947638ec6004a3b0c76100251d763ae80128eb31d6400952d186ce07241608398a3eb042403091f4a55b06fc956525380d6494a040c0670101471638691c4a59f1c3c397517f813245fa8bec09922f909a603582688943026c25044a581361292138c06b04e109b6035826c84d701ac135426f80d609ba14dc09905350a7604c829c853f026414f512581324492150c0990541110e036844282af01a40ab408380ce020a044c067011102160338084a4d705dc93551918e1a46428a2c04d2289481e07b9206a59b0b7491752cb80d207540bd8156a3c70754034817323c54ab604792ac8fb3227c3ec52c980a2028a963c0ed01451e7603481d502f21e72910c04901d6028a8b8c3ef0845028e04a80a28f5f023c3d74801a40220023d7c1990f5e0a62832c5e30f9f146c2d047af8f9e1eba402c86910093e2e83283191f1520c640388308f5301348b84785917a1ea201fc08d01b60aa401f809e8eb7039404992210bee1d6c3c252c5805e109a961c09703be4a9a960c24522414afe0ea80d2a57b00c421352bb829e15723c5c43d0ab902d605a878b1132219c2de51278132449a89ac04f22694ae63839128a56f019c0268084a56b16242c29128a5671a2c04252b18f1602d2910c4bf24414abe026914aa55b04140ca52ab88f60212954c0fd09aa034a953c0fd24fb135c069479d82ae0064040479791321e5a3c4c05f016a017c3c488ad0f3a49f409f52a581221d7a951d1f10ee54a2605a92890f094a8602f809324264a2a94fc7ab10354a7640d882b917e20aa94dc0990596034a251c09b0945207605a87850f1222f44568773103a01e4003842ea5330d041e2529781de4a52253c09b094d206640c88bd107a13d294ac06b059a034a948c1c9011e4a42949c0f90c194a4608483190ebd)) (q (ReplayFast.packedGroup 6 0x263ca4c899491fb23f4a42809b013253144a694c7293229345078fc51521533e3848619225153361c091cb8e26472aa65c3810ea15326120894ca98f521447e94c5141e28c44a6802b002e00a453c842704a210441219022a98b521496754c38c2244a248ec02904d12406a0d85fa91fb521448e88fd120152fe28985cd0e2a156aa52c21507c13f161498493210d2286450896390a214ca480d107002e02640148a5704aa0924802829314c123f604a809712c623f4a6194990e72025404b81b9023a24042d2873b0fd248f2480d4c5120123f64b188fd0b561694a368a1491fb17947e2873911fa159439c942c9f8b025404b94a492c717944b149898b6a3f1248ec91d298e24b43819107127252fc2b285ab012a025c39388b110962622a63c91d012a025ca6188e7012a025c88381b912720474a62d13111621f8491e54c3826606e2a60c381266952fe04d80970a12142c2d08932a97b0c3ca5dc7e911761c9aa5cc62d294f21f43f2549d85ea0c3a883c095012e529a4c4d49b0a6925be3819105220e1c942b289890cfa263c4d0851312d31c643c549638e7225bca4e923d27461fa44b48962a927132c3c65485a9265212a5bc395077d52d633e868314dd52ce1169236a96322c43f09236a95f090ca56c6130c5952ae04d80970b8e167aa53c20f036d4e8e2d585651186229c42893a291fb23f44b18a1b249e44c2a52c207036d524e1ab9465041e524c1ab9465041e025404b949f293206e408e82f5061e1fa48c294a50e6e529c39d54a989261a62a53c5a90b4a280aa52c99514761ce445385ad1401527e04a8027002e025ca4f54a38ace52862858534a92702540138017012e255c4b782f7293a0c3c3f49493293f04e40dc54938e7225a6a4c949312d1527604a8097293704740dc54998136025ca43549789264022a4ac7392927169439d54918c260a4ca47c4930d3d523629a948b861e52263f48852a90f14542d05485812a025c0db9483840e0d7a323c6470df5520644787f8a8ff0d5c967547d915221f4315547b911e1a6aa3cc0170052094aa3bc09b012e146c2eb85a2a8a31ce4a2854758e0651d28c4d18911a951d6190872728e71dbc45d54718b9a181aa37c5b50b1951b604d80970f9d51ae38182fb061e4a041905469812a025c10481b690131c0c17d83831011519ea3091e328cb0254a31c097036d518604a80970371517e44c88d4a8bb4f7c299545b90f221d4370862ca8b30b4c117826aa8af49cc8f0813ea8ab0b34a23545382a2144c29f855b0aba138499d51d18e661a948e85451852623043f9836aa89f08d411b86faa89b1bec11b837ca897216c43785faa893024415b9240a88f089c135533b87de4ceaa22c0f907ae0bc2a21c4cb07da18fc21b54418c7e10d2a1fc093099220a26f2c0db01ca3792a1ec7050e8550ee07c943983ae034aa1bc0f903b2034aa1ac2cb04520a6a467c8cf115d50ce88f8724a84701a4a1154318c2618c2a17c4ab09523b42a16d24f220950ae951842ea8533b640b28ebea84f1c3ca12c3590e5d508e0368558a843138c3a7432581f603b476b431d863a1b7c192405780ae04e2a0fc66304e150760e381090329506e43988c2a5e7038c25f91e4808b0114979541981320b540695417893e3b52a0ac11706e6444c2eb83bca827040c0848ec0a823015405151e580c24792a07c05b04a54b4e3d581948f5b071c96987ad0329503602d8032a81708741539262a813188438d86faa80f133c31c8430a80b034405f826b003602129f5c4db27d547fe0e091ff0289500e0ee837505aa0eeaa00c69b27ff0e041488376a7fb1b6c3a053fb81de028a9fcd18510194fde1ce830106ed4fd61ca9105222246a29f9c2cf07894fc612f9060a7df184431653ed910621da540c2d5078529b62e284a0927f145429f4429950224fc53688930fba10a29f5c3f708854fa643d888ca7cf0c449f2c6e90c6110a6046809126f1107e20f801d08514f8e17a93e18fd20c329efc85111854f760f48606a7b716d49ecc5a50bf54f5e28a8540a7ab1ba431553d3909621e431586e70a654f4628a8544a79f0e241b753cd8e3a15829e5c71d06914f262898542a78f0bd41c68320a78b22a49e1c88f0d3d4f062898540a77f22243e953bd8b6246fa9ddc7f72773461491e53b7841e0f6a9dac38106f14ece200853ea7631c740a8855aa75f068c2ce53ad8b6a163a9d5c6ff0e4d4ea616a83c0a74f22c439353a590de21c442593a3916614d49d0c6dd0e4d4e769ce830ea73f1004315539d8dbe1c9a9cdc5150b354e660d193978a3616729b6c5a726d94e5635d86b901a64e3c2828608a7271aec0695391a4aa0f329c7c20d03fa034a9c6c8b322094e2e3ee82b0a7130e041e653878e761b64393538591820bdc3f98370a707175c3a95381a49e1c8a9bfc2f706e14df6114829ca6f7024c048936ea6f3090c1585377a49e1c9a3a5c74b06f14dd642e937391661c9a9b8c4d70a0a034a540c093012229b4540936f8c261a7a9b6c50b0b2148d616a837524694dae38a875687370d9c1cd536983b203ec93e536780c2231c8b1814687330aec1e48398a6cb00ec226843125474a8c03c5363a6c242b423190a6a6c3113422b90a8a6bf17549aec51b0b354d6e31c86aea6b31c543a8477d813e1df40f9535781ea) (q (ReplayFast.packedGroup 6 0x555c222806d00ce009400a8eab088e55bc750505783023e7c38792cf06aa01b403580150046415c97f955788a641d413a8253207d4bfe0358067002a008c73282531c9a4644abd505780d6005401182532afa3fec8c6824513d506060c0947f0e1e46e439595632ad6555a0c0cf9f09ce01b403381810e22442c82b9560a2171c4488541819f3e139c036806720ae06027a8c2f525fd06060c08f9f00da019c01280151ea2113c234845b25af108c74e4f5192be097c4f0d19113e106067cf806d00d6009400a905b25ae148cabf89e120c60d64387872b0d1e27942fb8fdf03023d44297842520d52786273806d00ce415c26080e30a46416c036806912be5564387855d0a3614240358025002a008c12989eb084a27841228ff326cb0f949b2557f9f3e416c0358067002a008c387918d04a627ac1228e3aaacf09144de52d79f3e139c036806725ae415e347848c9feb3fd413f9056a5af3e7c82d956b13b5416e036806b00ce113c2348e5e9f3f01b40358067259e508c3878f9f06aa559cabf958120b64b5c731907308ae4634aae89daa5af1c3caa7872b23221424364919d070255742eb8961144a287c50887090c220bd439b92d6a0b71c3c03680690ab93fe603580671cc63fe413f905aab031c3c03680690aba1c3caa7957f2322560c4b5958114b1560e387954f2aa64644abf856312be27c4ac0c5d70a1200540118253231a148c0358025002a10944f0856314a609142078ff293c31c244f589e105ea0914308873725d34ba4186557faafa55fc8c895510ac65574512557f8c6a097caa885632aba2582abed191231a54aaabdc24512e2097c535557984e609d47415577a94e0c32ab3c70f0e5601ac03380150046094cab38e6520f63fec36a957384fe4172ab3c01500461c3c395825300ce559c13a95731d69559e0338e4d208a09e4ab3557580da019c75e863f1d5555beaae8424aac355bcaae95589f3f3e7cab0556f920623dcaae856311f55586ab7870f2ad65582aa7c0cb018e01b4034954f0bc555be38780672ade3ad4395957380d6019c732801500461b54741825304e63932ab7c0150046559413a82790e56559c1299044aacf005401186d504a6406a7cfcf9f018e02e410c870f00ce005401182532ace55bc7be82751d6a09dc1398ebb0daa3a0a7bec06900ce3df472681611fad55c66fb815f1c1555be387956b231a5562ab6ce1102be37eaab5c70f2ab9559e00a80212ad2559c79c556980d601a40338e651f0a05847f04f9f8e1e4b3c035806900ce008400a83571f3e558c7328f852aca05747a99567aaba04e2ab2c06b002a008c1298905048a3feaab1c021002a557409c8f392ac3240c47d8563231a23da79cc06b00d2019cab08e0d02d63ce2ab0c06b00ce05940af8df8aabf01ac03480671c7605947b94f9f8e1e1cac967835306ae3e7caab955d80da01a4aadc5130ab9555eaab868d2ab2240c47d856311ed5566aac856b0ace2792aacca170ae2276aaabd53b2aa2159caaaca2504be25827cfd2cf2846019c7cf8eb500d2019c70e835306ae032c063806d00420054387855d0e56144c28d81390bc638148c8953b02b638e41e986c923393e7e967835306ae01b40348021002a55547cf870f0aba144c09c8f6b02ba4644a9d5555819602e428395538d1e454aaa8c96b04be2962a9dd53b11d1553e28d855caa9b3a340b18e128f7f1efc130554b8042005409c5549871a2274aa3c3cb2a8b204446d4e8584e63a12aa1c1a3036955063f0830eaa7f279447b81ed136154f6036806b0d6619baa9dc25f121554e613d8e3eaa6f0e048ce55358172032c283553387460f72a98c06b00d20ecc180834eaa5f01ac0338e5920aa09fc7f8552d84f209d4808552b92be097c4f8552980da019c744827520494bbe00a92eeaa4f01ac03483a9068954968f9801b04d1548e3bb881f08a610bc00380788733070c1cc552187ca1124217551f809203ac0414417897e12a424b8417102e20b2a8ed15b0885546e2718442aa33195ca23529985b24a6297bc0bf017a4bdaa8bc3f1094d545605e85d70789544e38b87508b2b165488955118746175c889550fa38e09a2417c4990d5e21a4417550d8b0e0662904c1c72411542e03081cf2481542628e83ff0df5541e2cb916eaa0b0afc130550380b212342115501839a051a936c1c70212056c93654ff81d60212a7ec10f222552fe26f83ff09410cf62e69291266a4f04a3894bf0c0a478c19e85130aae14fc89f86590df553ee454888f0d3153e6447885ea9ef22243ef54f5a47e108aa79c06b04d600a40694ac3958619d456054f1916221e431554ef8e164674361872aa9db1acca75c7130e9d53a63808722a9cf144ca72c71d0df5538e0258086a7cf103c9f385370dce1bac31894a7061d4f9e427885310fa1fa49f354e1881e537e309862aa91b1b7436f948ca9bb1c5c1d48752a9b7146c2cd93eb0ac1536620586810c55535e34c91dd0e81535637f87228a531b9c2948630a59306dc96481b4a9a719dc308862b096e534641c887ea98f1c742ab53d5a30a21ec9ea830ea98b16942da858aa58b00649625485871a0f324ccc25f20d1263e453896fa30a0c324abc095012e081c0d948fd91fa53144d5895728ce441c4cc896f131e22c443a8fc58e6a26924c7c5ab0b4a) (ReplayFast.packedGroup 6 0x27c020806d00d601a485f90731f2e040c6f883c707a23d9c92e4df1819202e41784a1784ea40523c9d58d008204740dd409f80ce01b4020809f1d111e46048821f0eb9027e0368067013e3aaa3bfc73d0785027e222809f0a46009400a806d00ce14bc2108e9c813f019c03680691c2e057c08e8a17013e37c43bf8e2b035a1e423bfc11d142e019c03680691c2e057c08181c7244a1e6c3c9809f1be204a4021877f1c8d1e460c393c111f51dfe05c9218813f019c03680691c2e040c04f8e2b038e4a34acb409f807a019c03680691c2e040c0358e5f0192031c010911302521e443ca87990efe4d4c9128e95014e07041ba809f1c6e39cc15294451cfd285e036806927ae15642e18181142e15bc5165597807a04a2984c03d01b24c22ac7c08d0572036c3c7558580da01ac38c866c9c3701a40338e15088e386a710c06900ce3854223844b1c361b3c71055758e321582a29c8b70e514b5e14990fea1fb01b403486f50dde158287cc7e9062543b62d894229d6f1c94751d1bd061d22fe22a84611d39088e0368067044622fc751844f1d6d438687690df08da4382876c46308ca43e2856c44d08b2115c876422388ae088a751c06d00ce22fc75d422388a6116487e404180823a8c1114f6184920c4c757d4a70c653a8e751845708b21134222953f0d9e43b2751c457089a114c222953f21cd088e111804100da008c7518f611d5e11a48cc827520793abe036844521ea117cac24ea3808211140368ea31d5e43e423295849d5f01b4751804100d642b483a4ea3808211b4231844500da1b3ca9f90e09c031c74a294041888a01b403380411c023aac754845b2a7e3a72700c067088a380475a84471c0754fc7504e0180ce111422784492a7e3a7a6f7c8cf248d010670082232846380c222806d00ce009400a95750082115423092d6808355d4222806d00ce0104a9f958d1be211246f74041aaea1114036806b00ce009400a80411cbe11243bec4231cb90106aba8445004a0054211860300da019c71a86d50d921df40208e9d0c7e3a92020c06d00ce11240208e7e9c6b01b40338de59d5e1124751477d8c0601b403386d50d921df473e84491cfd1df604e808d00da01a4033805d057237940208e9d1c2a38d475281630382133c8f29595002210da020c067013a37940368069004611240208e171c6e058c0e0877d0552466472355758c0601b4035806900ce01747558e1d1cca38e40e0958d1be6023406c95731d420f942258ebb0daa1b2474195751d7a0ae42679212ab1b005496a55318e161caaa5dc163038207daa50c1a306020de29b0c7172a61416e2d394a09ecb52ec91e4e019c02380c0c08a632b16296433d905a9c03380c0c08a6300ce285c2b48f651c023a842078a529ecb380c0c08a63142e15a47b28445004a00542128459089a114c03590ed21ce41bc36a827926c13d96701818114c601b403580671eca563450b85691d5641d486f845f08ca43d487c90ad8daa09e4856558d9eca01b4033958d1d563a74230905aab1b3d9422280cb017201b4ac690df08be563aac6c46d20b53d967018f64aaa31b7c187505b9c060604531956f2aba299c38e924712d622c43f0949c9ecf0c6486a4f65888a032c05c8025002a141c2108f612aba1c7438c95509ec301b4035907520b641ca700c4451ef9088e033806d044638042228f6708c63d947b04dffa7821082111c4450446113422b93c11efa3d8a111c067044611246ff84451ecb4f047be422380ce3812110c22304421d9a701c0670bca55f47b2958d2b0e380aacac81f241645849088009244956362f2958cab23482c21b558d9eca1114a9a958c9d0b1bd4377855c9cd33a14734558daafa0604033958d1d6943de308862a9ecb564422b90f71eca55f403580232332564eac9827504fe41ec36a905cab273fec82282790daa406aac8cf650302563487b957d00da1b3c87a558b8e32557287bd57d088a032c05c806d2b1643dc236958f8a0e43d287bc44521ed56362b785630ae228b40998912a1ef01b4a9a90f6ab17115c22c957d088a032c05c850721f93dae3f083128cdf19bc377866a9ecb55f422280cb017201b47b585071ec93daeabe844508ae54d47b55587888a54d2ac1c6ff0e8155f6ac1845f08d255f42229586ab130c6416291feab0f01b4ac2c025002a108c86f558389d60604ac1856f1419560eabe806700da3aaaac0d24f0e51484e9098436aa7b1c4ca9e529da53a125aabfc389237d55f62238453089e019cabdcea12ae71114a9f51e7838e479aab7c7152ab955964a4824914e9558e45895618fc20c32aacc245246d555e1248632aa7f009400a8422a61302849848128aa771c2c39652ff84be257a82bc1e912013e7e2d287449efb009400a84248d1b1c441a9872c8303454c7cf905703023df447b4181aa7e46e482b81810d1a3df4a9d95649efb54fc97f818100d6005401192cf04a63df4ab48ffb07ae55ca7bec27504f23df41eb901aaa7f54fc82b9426aa7f415c97f8f9f03021c44395953f0d1e23daa9fc0c70172086400a80232ad209d41298f7ca5ff3e7c82b8181018e02e403392cf0e1e1cac97f82191c721a3ca9f52ffa37201ac0338e6500d2387400a802304a639341398e8307a23a6418c824512e13e7e0c08f9f0e1e01b403580150046)))) (q (q (ReplayFast.packedGroup 6 0x3c4076860901de1f6c049808d01223b9484d90991fc617c449b889314a93b9605e8f7d053a08a47774a278dce1642029c0a300a6024c04890591e0124c60d1859e9077010449880bf01e2128c2508031003a0fc41fe859d0fa606bc2a28255107524c6a0880a3003600740298931094a128406884d3053a20ea50cc59d0df20df241dc927011e024441d893b1f4a403480581ad0c123f2c2f88a550822286249dc245048224ea41dc08f0126023404884bb1f6620cc41d81a30fe61f74524957a8fb7249c049808d01222514538824905621f6c41c84bb080210449a18a269493023c048937e9263007402893d109491f4e05e80bf053a08ee01884a08083249c0478093011a02442d88041128a29c412482b10fae1f4c3ed918510b220e42c784bb149210042088a270a2a55ca020c5b1011a024439a8ee500823c6411d873b271624c278cc09301223c060468f1320123c0436893fb213a01241418e749e0302440499009011a3c4c8418f1901d63c0278cc08d0122024c78980a300923c0613f8e7480833b94049808d1efa3ccc05e829d04523bbc36880ef1e62010413b8f009ddf024c0468f1901d63bba799cf7d1dca4164799824f2b0d3cce047808d01263bb40ef8f7d00821b4436382cb1e623ccc14e863b004608dc214929b09c219aaac3c08d01263c66780804104e63c6282ccf7d0146006c0248053053a0b2c777c0931dde3a067408e4904f2405a740c27304ea3a02777cff720b209fc7304ee5811e023404884dd0942128c018801d07fe0fdc2cb82551dca3b9c7d280a327f603ac7d6827f1c4d3bae30c93c49dcb023c0468f7d05420a7405e82d505ae028c1bc8eef1dd63b94379863f0ce210a2498c927011e024c046893b26f6224441c88610976163c2008411126224fc495557d8de60ddaabdc08d0122266c9bc891eaae71514a9ac11d062554a64598724aa23083c304550583463f52505c22704d1249e4938a0691274dec124938b1125249e0468091124e092450582b1277e4deaa78c301068d506ea6391e2a6ab4644214528d8752544a933c67904864fba92ec2cd04dd496e33c824305164fbc43c87c4903b2074000800d285548ae195826ca4334f0420f51d5844e09b28bec6f70cd943ae37c834aa19b0134915443387ca10ca863c4e503ca1d342f150bf843e5412855c7150a36175c2ab50a78bae4e5a846d0c7219a1a548465077882250c2839c0fd01f2182a831c71d0aa20d2a2cac1190b293fd623485f709e93f7e5db8411173d3f5628a859c9f371bec9548f998c4600ca7cbc6ff23aa1d027cac37d07893e4e327951a9f0f03dc24180829f07172c9c74f7d845e45f27b3c1190b32444a785c1dd06ea0b541988111077648d4889851b2a221c542ab4a179fea09e450b4eb3808e117431484189d4b13742cb85e29d2b04449144e37821a0cb49aa4e358e32199a710c1e10785386e166826a9c2f0aec07492669c07013c24080829be31c0430894f10e49240e17a9128813f240c2b28181122500de01b809f088a37c4701844d08b201a4a9f86cf1f29380e01b809f088a54fc7104df1888a027c01b953f00d2386c22684531f2523e62d3850b0a6523763a091110e4d212601e87b68f2b04749e0477fa83618023aec1c11ef910b60f981c10206496a111c6b107a21dfa110d163086d010604680931e1500de04f842d08a6115c01b822300821b44859404180d609e483d40378f2a0104216815d013e113401b845702060474035806900ce017447c818711ba43b46f893c10b9a170c47d891711fe142c39985a70a66212442c858b0b1a131c1f681c7244a1e6c3d187ab0eba208c21b87050c3608843b38fe105fa4ab26f8c445013e115c226953f21d523e66f88795888a032c05c8507008210b404f8453089a115c08e844521ce032c063806d00d2009400a855908424f5cab785e2885b027c2168449089e019c3ca95731d3d1e56020842d013e38dc0af811d088a01a403381872a7e1154224811d00d6019c71a93c91cba23ec2b489130d12242c31f86c91d4910b6020809f023a111403480671d2a3d9c0c38e03098210b42638eb512163accac5879511f63a8420488f89c073a540338041023a01a47b3818711ba38e404f84451c2e3e0c75d844b1c05385e0338041023a01a40c38eb51c2e18344814f83838201ac0338e6502061b5474182b91efb03948f24f67813e38dc0338eb5088e55ea74ac067013e010422280c7017205640ad8e392ae63a842238eb51d2a37c410c4e95841e54d2744c6f9069d027eab9809e8f2b009400a849f27ae10823c9c3650535027e3c9809f00da1e5471bd5871be3180ca1147958f2a11a423190dc8f2b437c22f90f48f27027c3c9806d00d63f7c97782751fa91e4e04f806d00d21e4c6f8879503823e5c2348f988f2b027c036806b0f2a41cc13c90aa8f2b027c020816701be00dc222806d00d601a422f8e1703e61ee43ca8e8904f23e0c71b906a9d1301b403490a71f0e38de7be81030a4604a26f8c04100da047405c806b1be2418c0dd92192a5137c606480b9263237c270bc5e52af937c62228041013e385c22f846b1d2a3a240818e37078e37c274ac06d00d61b4483b4e8980da01a43688f9a9c6f059c06f803700da070492e81f106321ee486787950252148c7be4e178f26) (q (ReplayFast.packedGroup 6 0x20dc83b84bb096e092ca0580dd0f0159fe18093f7073a1c441a98f7d068d59f600d9252acf716bc39a963eacf3188c92941a5834a0ed42ce86f10ea559de60d8b4d182a305c33a861304921c0489056758c2248ce3809232a3771cec40887e9061a1ba417993ad0d320a4435183770dae0e048dd56738d465922b38d4a7062559be0f6877eacdb20448d3566b8a36531ab34cc312c8a2ef2b33c2492c0f581c882556384920bd4ab187268a631c9c45888790fc250c42988312a673376499c8c42accb3df4a7856638a364ec2b30c313061e1bac36f85390c521c929c5c5690d024e2ab2fc38106ed4e3645385652719597638c843d0aad596e34094e0acb31c2c3a754fb8d4653eab2bc7090cea4942b2ad5770c61534625d94d10c61594e3518698ac3f1c04b0f56518e6621d445892472c9f19cc242564d9a6e5914600564b8dfe1a0c392564985c21b5a95cc2f52571591eabb9076ac8b0924b21c2f5061959062979430ac7f104446188a7245620e443d84bb054e41da87cd0f90e7558f6454888f2c7158ee1248312ac7318643528698a7c74f8c39d53398e660bd499c563786020e741bc5635849241dab19c209027158c601b895eac5f529c188562990fe22043f488512c520c42b16c5652b7953a633a94e8ab7b5234ade562b8dfe159489256298dd614e2b13c6a52c0946f68de8722ac4b1bfcadf5623848a4fba84cc4eb2131588626984a0ac3f19d4392561d8fce1fa4428873b0dc614e2b0dc4111be158661d996178e2e1d4aad2c6892b4958561809408ac270fdc26d84a0ac231214027848caafb55f43a9560f98220e346ba560d8322163ab05c38d1189582639a861322ae18b2b03c2f52ac5581639a861329f5580e38c86faa837506c2ac55c7817a02fcae35601ab3a1c9aaffc09b220614fc2a083f1025e00caafed5fb1a2e15d459555fb8ade15cc57d55f98e2a1beaafbc1ab0c0d57d61c19414abe700dc4fb49f3806e27ca4d8c037136157c61c69414abdf00b4017829b01a2129aaf6c0cd019e571aaf5c2d503ba0f02af4c0f70109579e01795e5803a04e2af1c11d061d5786092830eabaf0094aeb55df8dea199a8e1c125238557760a88558abb71c1c1c6874283f307e406955d9880219cca6f55d78196129aaeac3ff094d574e38c8556aba31c6433855cf8e1e155a8d1d1a3260d57361c4924723264c1aae5c85110fd572691e91bd248d289e46093ad10b2289aae3c29b0062129a9bac6ff0aca4dd4acc53fba7f62352ae2c51f0065570e37a86ef0aad57068d28742ab7f15949bb55bd8e4e4a6645887e110964a62addc6eb0a6956e639993d0ab6f19cc33355b591621c92ad9cdd91b5a1cccad655b18dfe54a6a94888cab5f22c4394555190ea229c45891852aa21c929efd3df0a7156b68959598ab5709cc32155a984d219baad3c3b1069156963868666ab470ff4017870f0ac254241808156ab4318649d6559f82ae1582acecf6b1161566e0a883c2ab33142ca6255978e2a4cf2ac7c51f0df55636385933cab0f142c9b691950a6555ee37a8560aae7147c0a993ccaa4b147c08d5523a93a4fe41e7550d81d24a22960c68325814f0e9e1885ea9ff10f485554d585ea533a9bfd37f234648da467c8cf0e4d534e30c86a50d41528e1c48c8aa8831fa41875373a6e62032a1dc8530fd25272a0fcea3220950569c89104a7f722cc92353f5a30a0c3a9e8c8751162491a8ffc06123fd4f1631e8f96a75b1cd49e2538b8e6621d445894d4a70b158c2b28d24a6cf1bfc890535b8e1e1bea9a7c8b10e454c1629d94890625276e01b89daa5bb1c2c3a9522b8e6a48aa94cc5350dd60c3a934c739270948ae30993c4a2d31ccc8a6c6ff26ed449639a9376905f132c41751178e0e4fd27fac0e31fe9438626f84a09be319d46f8484981b22122856c0e32a45105e1f38416933319f44cc50998816534a82cc1e5282940360e7936687370b041cd500b899e4d6a804c0e322d13f8e07c934e9f8b0414acb4fa580c6563a3c8c0630f213cce16695249e6342b48704f198b4e528a784c1cb2a193c0e10486069e03133ca204eff859e50ea3d6c1090f593bee2d293ac852b0b0414a4ef781ce445a468c4cb11a123360e888cc91930b0c46448c780ca231a77ac5a5229908c6118922a9de7016c9344ea583be3a9219ec71506793bbe0f092989dd70b6ca0f4ee5871a2272771c1e525b927e607a9328927703d445a459583be165245ec7391f8920ce02494fe8cd70b4c89240538fa619ac051404180a60104046809312764c123edc4a3094214541f885448083014c0468091008202fc3e984a10062007441940418082014c0468091049e1f6a419c2550fb724ec77a40418fb6249c049808d01223df4335804109ce1b1436784d30972128441983f71dc919ae00d801d053a034425040419efa1f6c02088bd01a20b5c25083f70cd522f67be829d0062128426f84db0cd722f439a809301221b44337866a917b1cd404980910dae22f4335ceeb08510106335803100821284068829e8cd73df4029808d053a0954165893b1bce3bcc13c8ef6808301047be8053011e02340188229046e128426f84db12763c0c77f8f091bce3c147718ef308a60dd431f87551df610a439f866b0d1627e2772c66f111210a441dc6190d3d014e020883b00a6) (ReplayFast.packedGroup 6 0x16cc9cc84a50062007481d825522de128c25283fd07e2137c1ff95a5208e0344018827109a6225414e958d0e6a1244ad996152bbe1864382963929a655f4446838106ee0bcca88927eac2b56a4b0a8d810d0a340ab0ac7352c79577e6b785a91a7149fe44c857f24fd56ce6c38d3f175230746848d8d0816092412f8ff2ab531cd4a6a963d2b5156b66bb9267173d56a66c09683174555f6352963923ba50f2a6acd872d062ea281dd39909460344354958d019e12941fe83ff208e0f0c8b78031053a0ddc379903aa4ff55f46b651bb9aea16a469f504786021c4437d500ba30a590a803cc110b4a304a782cb9d0b4a2e7a354c6a9201616cc9cc916f0922128c25280d109be00c400e83ff07e20a749fb8f051ae6364c6c28d3d0b522e9cb0296830d4a19ccad48d8a9e0b134ca8884d327ee02fc05182551e0a1c0c17a84df27ee034424894d50e6a49fc80391bb22da16a44539185206f09041864f05982a30746008c1118262d3412485b5208e40dc2598f04aa533054b418b4ca4ff1cd439288b10fc2401c8dd927f2c9946ee5d08ba92a522e8a803cd6d1aea54a46b746a9a00e1aa23b5c76b0e491aa69cc86a9237554a637f86752a5258e2ad1c30106fd566e1c68f50ab33577c2ab5597a55a0f32a19d43329bd46ee9cc85b322de124425184a501a2134c26f803107fa0ffc1f891bb1976331c65e85b529a63304b0a94d58e325a1a8ddd4d5237635cc6c98d7d0b6a1694a698d8b2b3638d28ddc7352b2e566439a88c1114e2224459959b23760924b258ba8ab3719cc1229608ab3316a42d28d34ab2f34cc6b58d750b5a1bfc9bb96510ade33f2abecd331ad635d46b785ad2c4d535639a8d6d1b0e36146bb86ff0b4a4ddcb28856f1a01534eb1c91dd2d594e3643e9266a1d30b9c7a8500ba732402a84cd4df12c7258c43f503b87fa155a805c3a30eaa55f426f86bb2d22129a2d9c5b3200f4e64acb84a29ac7169c2d78d429793455ca6f45b3a73216cc354c4a309a618122d9d399094603442528031053a007412a83f107fe0f8c26f84d322de1244b4b85b32b4a1aa46b190e90e665a5c9c68411200e2eec5e49099112a2e1a803c249207640c4819900722b211441619407201621a4410538d8e665a5c6a895ad1a8d43a63998da12b5a36d26b1d697112a5b1a354d399094a0ffc25184df22de16ccad280d100620a741f884d30922358c874969706ca4e3435494d30e6a5a5cad68d4ea71b5adc354d67b0d5143a639a96972d6a2254874850b29a636cc69084090ac651729c5c2070375358e39a84a507fe128c26f916f2b4a5a5c1f884d3019e0344248938b2d96142cb2b967f112a5a6cb3d8c0f29aa358a9c5d69709223694ad19656912b1a3c24245b3a7325a5c25283f10946134c8b784910b665b0c39996252b6637045dd8d511b6a0924208938b22b2593c68d45b389224e648b784a309a6137c25283f10062034414e85b30e6a5a5c067938d2b364fdc44a962b2d525a24acc963f1aa558ae6a4967b1765225630987352d2e1bfcb15850b112a5a64b1f912905ea3012b4cc6130e6a240c5a8562bad2e58ac6a0967b1755566e018829d07fe0ff48b7959b2c2a0f0c1bb86f32d0f09a4338538dad0e5a5cb5093752d3116ce24884a301a21294018829d0e6a5a5c1b2969d27ee4e34b6596cd0b665a7ab66c735177e58fc6aa56cb8e6a2ed4b1f8d4aa71b4e346e855a3a8fe568ab64c411081e33dab63cdcf1b86359c6ea90991a5d5b160928534ac4b1cccb5f8dad2c4a3662b60d6bf2d8236ba880c7e922015b0eb5f8daf1b9e5b066ec8dc31ace1cdc28585652d7956ce9ba95b2ad7f169c2d58d98ad7b1044a2e56bb8ac6103c29956b984d219b2b4dcbbf17162f3484c8b9aa9a7142c39a86190d4a1c14b1c94d3111a234c44c969b0e855adeb138d44a1d3365468690e91b3d5ad66a18d4d1aae16d438294d311a65ab2b59c4d309455abe2d385af1a955a0643d880cacaf1cd4b4088c3052221849b68191262a0deaacdc4910e6a566cb2b96af2c7a36f2b57c7352b59595e39a963d1b51566e248873522de026c37f96a32d5e470c45488c3111e2184b1c936d165a06448c3959b0ab1534e30c850b0e6a216c44588a326da595ca6956b183220a441be56af8e6a58f46cb56ad8d4a1c143a050e98d4a102427590e8ad57142ca2e56a98e6a44aab43cda30b4e5a1ab53c2f5274f228c9d356a588224f4a44ac50b0c261bfc39a95990b6a217442f88611132223c46c82f326de4ffc8df45b7848644822d9c5650a161cd4b02922b114e230416188b3109a2164a7485350b164db409085b30b6e1ac40ca87ab11294e366dc938d187514a62949128ad4715948b456a1ad2e5a845d996872cf63522b50d1692ca215a42b28d0aad3b128c06884a500620a7406796970e6a026c248969d118221649b68191262a461ab4fcdd117a659ec6b4569d9a963694b3d8bb4ad370e041798376ad3345a4b2885691a2d5a5e2d385af0b563502b4ac5a70b563672b49c1252b795a46018829cacaf0a44b2b568f803a47cab46c19106f55a2e2b28c2aad132eccacc8bbcad0f1cd46db95ad1b455a16339968384925822b40d22b2b42372ab2bc19105e60df2a05cba32cae2d32799c0f51e651e06148936e8d5310442d787352c0a22a491586a910fa))) (q (ReplayFast.packedGroup 6 0x5eee0288138a60b049498250b385b6543a857c2f52915105e74190a9215e42cc01d9363082d5ee639a88c2af6f1c9c8888742af6b033c28357b38d4616c4b2c57b183da2a9aa9bc6a32a6d59b60f6966d0e755ebe26e84a2af5b147437d57ab90b21632bd4c139258d46c620484eb0ac646c447c561983465862bd3d2c72f4b01540dc548b824a522c78c57a399fa2c4cbd0c4eb2e1d5e7e24991190b1e1b9cbcec5b10d321a8cb2c46e39a8e1b8c688880b10de13ac2fc85b125ba0e04ba2473186aa1cc2b07cd6f1976583c8e856f78a6a5bdc480579b950202ec0eb92c895030df45408378ae930a9c25d56198df21484b4f801b2e9145fe18083b323be5bccb0c919d22fe152cafc57998a121682bcbcd7b0b5e3542bcac2e72a915e4e0928312ae3f0e8cb8f579190ea21bc0d1877f0bf207a42d881b71432014c2cf578f8786461abc6c7330e6a3762bc5c4dd09415e26bbb9764af0f1a8c3a75785824a3c62bc1c43d09195e0617a91a0aeff5bd40c89119161e5df60a891deaedb2f3c1808379070246a436f9036902b5be4a16976c8eb315b4b4944198eb2205420c577b887a38d2bbcc5b10ea55a5ea1691691865500635185b12b05187e8e886a50c325002082c737114e4614b21804305ea230c43089030c3e0412b06c5b12c1918760f683ce820b1cdc89688992232072c30e8105032935aeb4b8d6aaeef16c4bbac7152e395dce28584930ac610242758533096e5dc641b884eaedf1cd4a164fc58e761fa48d0830d047a0a9c51381050f2e3f12bb6d16918511db63b688f8832b06548fb8760a2f745ec393576b9b1e34f4b8a8d92aed344acbb25767824a2c02bb2c50b11354b1e0da92c703715d8e0a8921eae0753146c996f52e065bcabafc50b22315d668ef975f2de51b8e42588750e6e1b8c39a97590a655d8639b87351b315d7e38b83b306025864a89917f0a961bea6b5cd6b0b5a16946994d6b9a6a16a46b5575d99da16b467f56f98e6a5be2badd3870fd20c3437286df26ed51be285946eaeb3351c2048d10aeaf175c9cc57558e6e1cd46b857538e061c0460b57519afe15bc684574f9afe15cc58e4c319862158c5fe574d85ea1c0c18f5141a3c64502ba5c5ab0b4e366aba4c1392e695d1e36f8742ae8b0b9c1e557439b36142c6be4ef5982615a45fb480f879a202c40787e110e6590c6138c471dea30c2b80c0c12e0123de01b88f6ae83025c00f9732ab0f169cac35737ae6e5cb2b9fc09700525a7ab9ec6ff0e061c04620573b89465ce626e84df2cb15cde064829cae6b03b41bc81d703695cce1bc837b01325ca2b98c09701320deab97c0b701820864a32572dae5200ccb95c19f2d3d5ca6183830900654bce04992f2ae4f16b48d0571f86f60de404c86f32e3d03b60da81b901da0862b92c7370e6a36b29c3c8bb270d5c8e2d685a518055c86165829cae3f0e8c8c3837b05ae1d428efc30107661c5cb50834e83e70ddc8bf86fa825304a48ef81f2ae3b0e8c3a9571b9182216488c571987e21282b8bc6ff29795c5624994c4ae2746b458153f5823a4fd2b88d1ad164d5c3e2b8966eae1b1864352940128795c2e2b9856f235a2bfab46c2912d195c2610583dcae0f4fdc7be871d29e14e2e099938aabc7142437595e2ae0b06441bc5547aa8e1d0ab81c1910522289ab80c0cd03ca461ab7fd5db071a551aa62c5a50e6a230442c88a9111e16d477d94c503221b9c36e869f0e8a593e148964eabc7578c2a256fd983e16a460256fb8fae20341e583cf070207a41bb81bb0522027415756f98e661cdc6d7549b914e22a48c287d906220ac404e949aadef04740f481b4adeb0c041d98378ade70c041d98376ade3158cb7656ef8482590ab76c7372d555bae43a880b079d5ba62d585a51ae15b9e3898f9aadcb00cc1838f9aaccb4fdc1ce9664adc70aa418956e187e21292ae7c5132b9d5b7e37f870318894fd69fa86d90dca52f2b6ed2472db7448445886e92ac15b6636f9576ab3b567439456d78b5a16946a356d58266151ab69d4a727dd3dae7b588d2ac570924b1556d184925692b67cbb32c8a309ab66d6cd0b5216946a956cd9b3616b46a456cb86be0f6ab63cc27199e0e346d856c38b6a3b92b5bc24927c55ad638d86230df55aa66d185a51b6d5a867be8376ad0f5a7c37986712d0e3df416c837aad3f0df41bc82d505395a6ea168c3a9b3b36742d285ad1a95592e61585a5184136766aa85a91b390ffeb25969b07fd5a762d285ad19595a6e25283f107fa14fab2bd6572d2316942d68d42acaf35342d48d94aca31bacac65541823a5502b27c38106f545e68bc8726ac9b0c04a73564baa0a0ffab15c8a72b1b461443d83112b1a18c2b13cb592c4b1c0c96056158a2a14fc9eb83f12be3016421155b18cf656c4b1c53f5a6ee229c36f93f482df07b40b755b388020474ad2d67128615636200811d0a8955f6a5c8312a76b0e3417a9105116222bc45d87e10fd6204493fd64322ee09cc1e54d89871a4414af888af0bd6443c44e46a99b7216b46ae45b3a37e06449da43ff8b661aa469d8ba5273235c42d484a507fe0ff439b8d83049236246c7904727c630626c4c6a90b6634ec9cc84a5094635c42d483f109a61cdc8b788a71166587c6c494ed1b22491cb2886811a0940ee35b8268912b0b9c89946a98d52) (q (ReplayFast.packedGroup 6 0x5f4abd1c5ad2df25e8c2088bc92d3b19cc8a94ccd9a8e2e3c124955319de3334be08d6a999b1a14b41457bad3a32b46668b710492554c4548c9f10fa20dc83b857aafa719cc5e457d1adf236746d78bb504925a0c39d86730fd2590c61497cb8e221caab1fc4932c7d5f0e2da85a506ee0df41c081910e8a1b7444d550d84925f021c7c875101607b48d98901235e0f3c1c783910ae25432b75cb1503da5baab46c5b510ea5a3446993fcaf834d0cad993c0a3831c3c180835523823df41be55bb8ace049445391a1109a56eab46c5b50b4a21d446088d310b222243a3946f0d360e04b46544ba8965d92bc8c8792e8f1004318570f8492526ab42c5ab200d59562d58f04aca73b94b0ad1a52c8503b60da80ed019a075c8c348d791ae5796309869a91af2234447918511ae5d1c1874fc599be2cec5e38fc51b4957661229388ab2f04140d1870f28da4e6428d85d90baa1684a26961309420c04184801d07e25e3c9639343017a04e405181b702e61572a26d44d2d3d2f2639a8bc8a9f30924aab82b129df1f7444054e18b5616946b6548790f2092443a94ad2dd151ee5908da10e6a5c3a9c4d643294e52b292dc7370e6a2ec2918c24923df55dca5651578e6e1cd46d04fc58b4a59b27cec25f24b5377e07981ba9bbb22a4309947a954746cc51ed3f9061d27b602a972c92bb097c321440da9f21a62082c105074653ba201d7d31a850c9e60096b7171908f6124898e820b45fc11e81051ab22f0c61b85ad13d21cdcbab8da0820b08f40829553064e5d5cb484327a2fe1cd4193895d13da13acb878403081a28f4371c1a30dc528f68d68b20881b5d5c6b644038e6a13acb8788c31072230424997c1096e12e40478401081a100c9a187351742287460a82f51f89257639a8cb1197e5f2c461883912ba5d5c664495d8926091c25b432799e62e145fc85ad13d108f611e83272eae5b5a193c23d0b5a0414aa9917f0c260c9c0d186e322fe30045c682f504921436a98830d0ce652e2193c5a50b5a35acb918b8f05ea092418687e510fa50c4123c401268508f6082955322fe08f412383270a1a1b8437297df09d6102c42b81a30dc6107c6ef86cf2a61215e5d882492ca91eb6a5386308a1b45fc46188a71072461443d84e909d6102c25b84910f5a2ec42868ba4864f1cdc19388a7230a21ec27484eb08165c3c3bf87ad109f46b45d247adafae555a3bfcaaf2c8a2b12274cb972c8a302a193cb792d6e2fba123d7db0e6e5d5c688423d820a554c8bf823d064e091c274840b0e6a229c43d97dc848f1cd446188a71072461443d82470af713ac20584b7286212441248b6f16e214360d19486864f554c082823d0e6a45fc453918510f615ec193850d2a625a145bf432783460c9c371c5152c2a16822bdcbf52c8a2e02193d5e519f908f639a917f047a0c9c27484eb0816124c91844e98e6a229c8c2887b09d22a8c2868c012c8a2e32286d6d52bb254c2274c875101615c40f689010b624e2496e4327847a15f4b9d873522fe1c7c1b288c110ea229c3f58889101646149bd97d90926213cbe0922b2c0a0bcc184819105221a8c161837b2cb20e041da85b1225a1b74287850d02b21eb419384e90af6215c3d59597234113a643a886f0bf2240407384e903d647ba193c063064e2572286d6050d4659642d8922b05861cd4460888926f621d440581570a1a54c4339968323420f340b48aa08a1b21d443785f91202039c27481ed23ce3e7211ed17f047a1cd446188a71072461412384eb0816124c25b424796da59145f2423d8c261cd464e8c9b16d62f8c12482f5114e213c37c958c820b554c29185ab083e1b8c0828d591a4613ac20485632dda5f0c6d041058dc637742d5917f0e7a0d9439a810522ae5d5c2d588a7230a230c41c887510de158c5208c21175a28f46a182f52c8613ac204830f048e08f43bf85f928ba12dc09081eb09921704286886b0025455e8bf8b8513d22fe2082c7350b56142c082977313db301c5c989e9af8e229a082c73519e627b44f48bf909260bd489688c1234216c444481052cb21b6cb294ddd8b56328c66d97cb2fa2158c39a979119911b8e291841f0b5645fcb78915729c25b246ee85632fbe13acbe185ab0dc62ec2befd7571a8d37768bf8b872fb609241278ddca9c345fc2d597df0e6a229c43d97d729c15f7e39a88a7230a21ecbec84112fbb5f5ca6f5157a2fe5bc4291841f0b56455cb648ccd194a32d42b184eb2f8754c4bc886cf1bbd455e2d587352f86455cbab8b70af875f0cbebc6732a615bc62d587372fae5b24b7897db97f65adc5c357d78b565f5c28587370b56230c4538839230a5f642088493225a5bb42f684b6afb32df4b228bf0af9b16acbe696c92de23292be6c5ab2f9a16ac64d97d78ac65f5620796ecafa72c248578c06afa316ac6588ca32ee6336a8abc24922ad5f3e0929780af9b5dcc249967b16d55f2e65884eb19455f26b368afead6303cc04455878d0a2dfa427c4930e6e230491596b12f811e06249841111f2561c4278191111e1e041be56198e6a5862be3d1852ddd58662088bc8abcb068cb0c97a9275e1684b4f85db0bba0c2425095e501d95f1612497be95472c24551964515715f0e658968316d95f0642c88892f3d5efe39a9157a2ae41dabd4c01b005a5ea2bdec1b5036e) (ReplayFast.packedGroup 6 0x159c0b75597aeae293452587152bc25c7aa29c19b2b9d477608297572e4a1e2c2d583b328a62d5c8ee88a6aa530914b21545387660414bab97250f1616ac9ea88a7230a514ca43d6451885514e1d997572e4a16ac4539185281747049c453d5845a5b3a9c4d64518194ba643e94528f175d5c082878b2b2d3c1638a971d0bbe0e8c3a8971f0336025c9b0861e8f175d543c592e91e0a21d4458961f23962e8a974d75528161694b74824925d23044bbe8b130ae64f54a4395aea5d316949749388a8175d54a05977d2de60a4446088892a261a8caf28b19049215ccbad540bad6e30648e596768f175d541c083b30f1630645d296e92d6d1e2e38a86132a523c145a682f50e0621d4a05942d22521fb42b7850906422dfc09d878aaa5335acb5b86832a5158fe1218d679ace1ca2b1ac5b10d461d5aacbd7572eaa04145d38d8f2b2e35cab07d71f07465786b8e819b0ea2573e2ef861eab2f09242d288a7230a590c60d9703092634f27efc6831fbd543638196a6a917499c6d4547b8b4a263a9eac5a525d319d48e58d6e8a6314c4295852d2b494b66a18852f0625447e3ec829105593f7e3918d67a23e52b26a0c70d0d121cb23a3d4890a71187e35d91832e12034a274d5cb2861100e96c8876820b13a408284030c3e1d1c6bb461f880635042748105080659fc6158db51ace2eda201c10509d236d439a8d4d1fbe45fc18084031b7236542d488c11112187c8c88db29fbf13a40828d4d1b6a1cd46158fdf1aee100c6ca85a9250b0bd48e8c79523413f7e2748105176e36d42018d679b2a1cd469ac5a713d113a608284e91776092469a967f185e0bd46a88d412ec236642d4898e9a8359fc0d1971f0e1e4e6428d947f0baa17646b390649a6b04142748bbb0492100cbb08d991aa216a445488a710fa4614b218c2f1a6a35ec9a1964d0802183c3184d3584925d846cc85a9114e4614b218c2f0e221044bd1915889d313a40828d352a1a2eac5c885a92fa534d63878d6b1a6a2e447ef97a3179134d639a8d6b115221f469a8d4123820924a18840f2aa633c26a0d6351a8134d669a82492aa650c42058cfe8eff1cd46b588a9114e21f48c2877f2c6a591460251c18e6a58fa8d8c43d0cdd402e18096a129e1356617a92e8999b5a546bf496f805a5caa3bfcb9f2c8a304a397c09b250913a60d1870f2eae4e6428d944d0baa176483283010612100ca3f872e88074e6428d81a30e1e513418483010baa5d5c2ec906528da5e3c05e872f2732175428d81a30e1e05ceb0984a10aba007496380a302e606da193c2192f790416274967f28fe0c9c0828c37166e0bd480587471b42522c6c14105864e13a4a3f967f020a1cd48d8874729c2100c3bf4747a8fe59fcaa9874688071cd44b79715080634da4b7cc2116425f3c6b6477f914e21346d28c3b16760bd4bc291a10f2a361a193c4e92cfe04148d896f923820c9cb6b947f0e1e59fc4539185109a35643bf896f26861cac9e084010ce604749ea477faf0a1dfa4b7cc192c8a2e92193c3271ad60914be043278c2651fcbe988c1114e2164426896f0b6a5c54193850b2f0a51bc0c88ccd157125be8c291d112de09245a78aa727fb0bd4af0496fa30a25bc18982f5024a2af28e8cb9d19d23042666c87511a61c1c44e9129070233328e0c10523625be4274967f238236bc5e88c450b4a5ada8e0d1c11b3a5f4a8e0d47f194a229c8c2884d238247448eec2f5048a25ba8e8cac72f0a30728e0cbb5165235d41249792a36313a4805d47f0e1e59fc0d193990a3617642d08d67a89a0c24397c1570e5d35666129645176133a6124900a994b16ac2d28d74970f06440da47478e1e144c9a1854100b2108c09783ef2b9e4cb42ae472f8e1e584c2ae457babca47743a344e9820a565cb7c84e92d2215ec3978b870b6a3294b8a8bc310ea230446988591dca30dc18097c305220904173911c994b16d46ac887511a65ab48c88d56972b4ff434d4b879aba373caa98d272ee65e846c391ad16751cbe38796911b4a36846a195531a1a13aca3d91910e5e367c1aa91d1071a30822bdccdb19be32c4b8a8cc889d30414acb96f90af6169465288c11152216443e8ce909d25c54aa98b95170e102c122960e972b554c2da870f1ace2e549a1872b080219ccaab4d67aaa61694b7891b12eca06448e097c8972b5f3468244e98b4a230442c873b0fd21f745ca8b9709d20c04be182912fa12e562da85a510ea234cb568d6723222e526b3c5a50e1e5e8cb414ce98af6169408295972df222a443e8ce91ace2f44aa98d2f2f9b102c34295569acf04142bd85a52b2e5be4454887d19d2359caa997d317165dcc5d44d678af604142d295972df222a443e8ce9092659ecaa997d31a120924205943099d3359c5cd82492aa650c4be98cfb081e34fa652c1052b2e15ec2d296f919d216d443a886f2fb25c54aa98ca52f9a13ac66185f9235a15c457657d98b4a32d4aa997d32f9a32aa674c5a519d2554cbe997cd198d5f4612482e70559586638686890e61333617983788af7565c3878ccd0b5a15ec5d897d3173a5864bd1c6730e5515eeacb81052df233342d688a910fa15ec12495531a22102cb07c6850c6515eeacb81052df215ecbe88ccd0b5a1c3caa997d32f464644967872b06aa19ccb0c960eafa71c3c9a1872b0802))))) (q (q (q (ReplayFast.packedGroup 6 0x20d437c82f30dee0c1c1808c390e0e21d446988d91b46142ca62928f2d19236661c87071b9a068c9d785a10b625ab43a08dc90d46584cb434835820a036c6db816f1ba237343c2c57b05ab368cb8a8d5a82e31a8cb4340db81b604140b882d50d4f16bc6a942d5820a036c5de82491b8205c4bdf8d5281b704140b8816f2f1a16ac16a80db17a62f3c30986a70df21bcc37b830116ae1e145d9850b0f062174b44881389262e623c2c105179e25345e981a3275e16842d897010baa1244a698bcb0f0a461c1bd82d71efa584c3384785929a25241c0839f113a034c469820b106a2e640db8411013a12ea353c105179e2f4c2d5978d0af62ecc28585b50d4e0644a37885d10be2184426888f11b25e14b868ab117961e0c5ab839d06a21c6c805478385ea1c1c44c46a7ac6e0de45ab838105ea1c1ca2f889c8af7068cb4f81a300624e6428d85298baa12842d040db82e205bc06d810505e616acbc6823c81b70b540b885ab020a05bcbc683271432036c6d685b510ea2304469885928de0644b1b837918860e0444e40db820a2864bc683650a524fdc148857b01b514a63098105143216acbc6836504921cec46088a90af61fa442c887d01b60a44be18c2705ea1c1c294831081b709242d588a910fa50c420a8407081e230444488590e761fa43ee861324561a6c9bc82ad0d4e036c050877b0f061e144098845092e13c42da946f235e4ab41894a198b565e346d882490e76229c3ee87e9109a5e145a382072c86311c9fb839d06a20a441ef82e105590c9e0d1837d2d3e5ea410381b700a61f3a16ac10502de0b541938bd3179e2ecc24ad71517310c9e16a810502de05c42d5978d0e761fa41938301290e16ac39d87e909290c9e082816f2f1a05c42d588c110b21cec3f4887511a60b541938dd91b5a59142da946f18860644bb64327820a05bcbc681710b56230444488590e761fa443a88d305aa0c9cb86857b092a35246b0968d28de5f0cb41871b0d4606447be86730cd208dcb4f47a7887a12122bdc5ab2f891256a0593d4864f16ac6d891c11ad10b5608281710b56068c0b9837d05aa0a445e7922b09221f3a0b9c1a302de1be4379830106124ebc2d0946d0baa1764bc780bd02e60c9a16ac10502de5e340b885ab0e761f740d1837d05220b54be88ce685ab068c1be969f046e006c7be829106f20b541c0973f020a05bcbc681710b56229c426849527324b1c2d89701023a15ecbc786a30d4a1e9c20887450dba14e23d3cd612d061c743398668892b0924bdf8d68871f1f544054171820a05bc6be8ba702e20e3c60d963703465dac6b9438f8492364cbc682f5071e51ec6b9438f85ea09240d1838f06f60a443c5970e871f0e043c581a30e0e0bd4a4d8745052216c450c4171820a363c5178a2b174e35f40b78d932f1a331412487a71ae61694a6285b52e2a5ee49f18171092a218460d838f06021c7458d97c302a23df41ba834e8f4f04140b7978d1b2635f40d181710f1716b469e4171974e09246c7887511825a0c9f188d3111219cc60d830106fa5a7cb8682911efa08dc6c595e50e3649120b7c16f02e21e2c6bb8db50e6a5d5c6ca85a70a161c543d38c2b07665bd4b79977d03220a4459593890db6470a3d3cdb50e6a34d45db41718f1605bc0b8971f0322068c8ab87a7143a3c140b84a1da9c21c54b8e85b1143a1c0cbb48c20943b1594a7093768f4f05bc0b8971f034653848ab8ba1114e461478296ef182905c63c5816f02e216ac2b287a72b7a04945558bc30e6a50b4bbe8b528f4f1e2c0b781710b561594174c2412eb505c60b8975729c105c65d08d830e6a32fc5108a1d2f72229c43a87a710e622cc40597571ada366c60a96f523be5bcc0c8813b0522289c24984952efa2c54b7581ed0ae659bc8d982e905c617ec0b8872903a211ac9444d9b9b061cd44f48ba08f1705bc0828db71b0a37342d587350f165c7c0c881a31b4644acbc4478b820a373439a8db70b56230c42897571b465e1459c977d178a37342d597571b46142c3c5873518720bd4a6791cb1b911e2e66e87350eff0e0444a416f9b361e2cbab816f2ec21dfc5dd8bab0c26169c28588c310ea229c42888b1230a59840928aa92efa2d4438189028eff05bc6cd878b2eae5d843bf96412d7e0924b5b975b185e15b4bbe8b2eac8358d42d382490a621c048e58d96ac6b229c8c2887b24651dfe6cd975702de5d841d9877f2d7e5adc617477f87665d5c0b7877ea4670924b1d96412eb5366e0b78d7b0c262e7c3c597570492366c8e592331af1366e5cf83b30efd1e2ebab816f2ec21c540828d7d1b365d0cba5878b020a370430988a7230a59a4b7a96f303220a449c4d7b911822184444858d2c6a1a6a3c5c16f020a35f4bab974b2ec20ecc116966882df5d5c3c5816f271259dab4ac92f0c3d59de92d85650b5656f409295af154e5df4af055af8aca16acbad88752dda18a4ad755e1a4b650b45a755cf8a165432acbc0e909e14e263c5816f0aca16ac3d251dd8dee38d23d2c2492eb505be3c585ab2eae0414b92816f1766229c8c2884d2f0a2ac4bbe952916ad05be8ee81052eae5c943c585ab02de142c45388c3230a213443087a523825e14bbf93888f4b5e14b228b432efa310a0b7c1052eae5c942d59597199e4f5443a977d23be1e94593813b024a) (q (ReplayFast.packedGroup 6 0x44aa9d9c1eb020a2ef480e857b2ec24eca9e1d01d03d6213c9e19761291736645dd85132256521e2d48d50a8bf1cd42d4971aa7eb1cd4a2f53c3a786184c974901d0e6a213c0f593f517562efc6d38b5105ea517e5c893c10b52502e08e91a0a7eb407428986130e6a213c0f5912b10ae36729ead6d90c593676b7e8da71b394f0e0f58105177a1cd480e884f2767144cb66912aa5b31c6437d8f998c423e62947c3812e0a1632427d5050bae213a80ec1eb251e2eec12480db02de40746e152ad8e6a0924453918510f64b62947c1eb02de036c2bd90510e6a35fc5df8ccd2c69414630992e891c714c48b4484f8a2a068ca26871d1a7d204e0d1837883e748b433341eb83e6204c2d290510ae6159447181eb0b6a4ab44278aae83d7238c0f990510ae6204c2d2873703d64a3cb5b91ad168a369c56248e383e6184c47192e98dfe4b02956c6ff0e6e09243a288a711860e048c2886106f20c340c886eb0b19238e0f990510ae6204c2d2873712de5cfc0f592ad2782144c8d681370a7e2acc47196e7080237c455652ad8492229c8c2887b062650c46b3c11d1acd4a3e8d68aaea48b50b45aa5051902607cc91990508b6716cc39352338b4a45a2828c1eb102616940f993f5278116ce45888af10b6443c2d9858c9fbf06aca264b25919e1c9a519c2431fbd233e45788b9221e21cc8df85fb070207a4b65489b8dfe233a409c1f30af6226c8d68513102615cc9e0853f154e2c9408e84012da1204e44d88130a26311c2bd81f314662ec46d7904f8492407637f86832db928ce51981f2a00f4ba43164d9badf22ed46148703102b184c6ac97231029204e0f988130e3a226c8d68513289a068c6d396f9200e1bfc80e8d9b154d40762898249203a15cc9e0853f2b662c9280ec6ff29ce183c12485132c021c9c08e88b12f221512803c89b0a26204c38e944d0346369cb7c8bb51b3a44aa6d3d36129ce144c38e973f2de64f0411b81370a7e4aa4b96489b83e607ac2bd86ff1b4e159444d8d709b4f1bfc8b496e91137184c960481383e6226c39e8d3f05c646b44098b71169e2a9c1c6857303da5052409c5130dfe1ccc12488132dba19d46d38d592e45369e30786130df61c646d342e385c62e742d596a285c71ccc1248d890b560b8c8038cbb0bce594a6c4c7a52d6e15946084d598492356428488569aa715cc6c44d3f834634fc9cc489b83e607ac8d68d531136496c7fecb4f154e1c0c6cdc57326ee27b62d68b8e9137354c2898813113636bc614861310ad226e2d68d530a2657e43078c0310af092417a830d0fca21f49d98630902744ac29f86e10dca1cd42008856901f55dca1841f3820a036c407857d0e6e16948d6851313da311c409839d27ee58dc38e824f1efa066ca2781f3053a02f406882cb0bc6226c2da912b179e09147fe901d20a209ec13c86a5209e393c5e5868b0111226e2d2873701b6041491948138a26311c2d28737248a16d494781911026092445388c310c2366c44d48138b6a2f3c5ab86130e0e4ab41488377070246a4469885b10263bea956cb9909264f0c77d528f86f251341c086fd0e894916289923397a644ae1248f05114d27b606d8513235a203c2d28737020a5cfc895871d289a06440cd92330b6a229c461918510c25f0c44d8f7d289e0dd4375834f053a01a405e95e3061e0864954811d13da06ea919c8a71e0a0924bac8bd2a257036c40785a50e6e041489551df8b625e1a895c513114e4614782824916ae43a617a8795061d3c1643d918506260c3408e86e92e8e15126cdc6e72ca1359e2008546901f036c082880f0a2615ecb928bb31b5a09246678c2727ee1c74a2793c117660924b9f811d026e0c4cb9b87e5281221f4a454ccf8c26144c17a958d2d9a229a623c3a30e2a07cc9ac480f81b604146238733101e144c38e944d03462ecc6d6824911ae04742a28401286221f4b6688a891af144c9d995a4901f311c39e873301b6041446b81a31766333c61397112d8e4f54124965303da17a440748d781b6144c8d6873d020a0de41be8a812e6a51341c082912e02047438c95051b5236b435288d6988f311c9e080da988f036c082813306c6311c06d81050a261c74a26900b03460ecc6d84c47848a311a6a9d5050346175c69fc5d91501311e08280db02660d8c1278d3f06f25a7c1be8381046e144cafc8bd319d643a46234d3f8356068c7e78ccf03da2c9a69acf7d069d16de34591b085c71694b428d89197507ae06d816f03d616dc2d5857b2df20b8c1ce8d351b5e229c42697852e0e0d445a24d358aca28ce3418a2f848a359a171d6f90b560b8c5e896b718890b8eb7c85650b56184c1718931976a142ca868b588b6f036c0b78d910b6e329434194d48b6f05bc6c88613175207ac06d81a32c6e307438186830b6d07ae06d816f020a07acb7c8ca512625b0439d88a90fd221f4ad79233176928ae0ac8360943b0f0c16e8a1985b219ba498cca517523644171c6832d0507ae06d816f03d616ac2b282e3106b1e945e842e381b605bc0f585650b56068c1be82910e6a229c915884d0922168449885090b625bda0f5c1a306fa0a441bc8381198e28dc5d48a331b2207ac0f7c5ad1a7d07ae39a96832456230495991330cea22240f781eb05c6524caf240db82de0414bc680db1ba236dc6c28dcd0b56) (ReplayFast.packedGroup 6 0x92418687e911760b8c3818a6114ba1c9434085410a7e333c68d42e3824207ac0b88bbb060230bc0b78dc30e665e5cb5b4171824207ac184830705e61be40b882e3082a150429f811d026604dc20088cf126a24e455480330aea106c5c1441590ae0b8c0b88613024207ac18082f30df210542a288e7126a2d445d58bbf12721c0c39388b111162e4424996390d322ee435191d10a81239e3098735049258acb0396fc8a8b15145a88bbf276a2dca2a2c6130e6a526a20ac85705c605c409081eb06020bcc37c81a3275e16842d885d509221f6c20a811d0a89215ebab81710c261cd409081eb06020bcc37c885727ea2eaa42bc8572dfa58aa171c105024207ac37c8171177a0bcc30987352c564074b66417185c6036c0b7812103d60c040b888e720a23332473c8e7173e2d445d587030a165a620b8c2e301b605bc09081eb06020c1c37b82f30df2068c9d785a10b621244487824911ce05c4609852b0a5a233a0b8c6130e06448429886750d0235fc6bc8cff29ae10f40b8490f83d61be40d185a1092205bc37993af0b62036c309812106021bdc5a88bbf0e06535c6c494d3248e1a8c5dc96132b6d239e39a92ad2d6e304a171c0db02de04840f5830111ce184c39a890f04920b8cb038c130b4e307a487cb9f16a2573c5d548e781b605bc09081eb06021be40d193af0b4216c424884150492581c609967b180910565a88bbf0e063ff2171c7352d2d04860f58309060e1be408282e3024210542a0853f026604dc473970b0ae6106c48789112e51239e5488a8d168600cc2b8841b1a59105609082e303d60c0420a861511ce1694499cc252cce2ec2473c1eb05c6048420a861506020bcc436d3870fd20c34124925b2489185618082f30df2068c9d785a109ba1f6c08e94bd2eae5b7a20ac12105c607ac37c8105179e1054bc6861505c604145e78249024207ac18086f903464ebc2d085d50fb6047499c86178b5a359220ac2e3020a2f3c0f581210df21054b9286159b5a1694895441585c604145e78249024207ac18083070df2068c9d785a12e3e176c3ed8d65026604dc2d6835d04aa376c8954195826e57fa090c2e303d60c040b780db0242159460c8d91174a1cccb5b85ad1a7504860f5830101b60b8c0b796df06ca239c43696f912662ec45e8894512862e945aa850b0b6a543439386150c2e22c4457884b10b6443c47c853528de46fc20a8121032924ceb7c96b7188a48cc612486d83d60c0417180db02de5b7c43688e78b563064ab18ba490db1be49d785b10346168418096df092a2f4439388af1172443c43991bf102b17ec1c081e906f6014c0db44958492581c8b48c44832b07240ca42e383d60c0418483070de60bcc37c8105092a0b8c4368ca5235a20542b785732aba150429f811d026e100446788e7184e2a82467c2492c5e50c240ad367102a233c2d289ec919f366c30986ff235a1c9c4588879126616d44674933925e24cc5c794d9274e2e026cdc6132c4d205630987352c5616946cd86ff10294d9e8d686130e6a0e8cb8f971d0ea2025c0c8819b0b62177c9b396950b4a5b2c0f485fb10de21c442d88b3274216329b3c2492c56581cb914ca590da125430981eb060205bc9b38565194a4ba69748ba8994b184c39a92e9194a5adc60e536782de21b424a81eb06020bcc9d996552ede4d9a9d9c7350492581cb42898ea74f1504667853e90db07ac18386f30df2068c9cc85a10baa21b43ed81372aba57fa436c1a303d61be42d08491273217542ec85b128da5d5c171849506020c24379886d0ade15cc2b2954f2582081c0da96130aba38dc9a3d18307c14b060ab8af5163a1574a69934690db068c37c85a109221cd4180830905e621b410381b5023a4b04a0f93678c264ba45ac52c186020bcc124960706221fa439d894f8b5616b4600486daf7a07a410592c110da17ec2d58ba9169a2a946c4913090db21bc436888b221e4dbc148837b07020e7c8df894f01a54b0639a8249120216acb038c1d0dfe3ff63938d89916222bc445910f26de593c8df42e3892a07ac0b982e30e6a0c0417986f91b1216946ced40b0a8136268d686130e6a3ff4b1588570b5a300a667c137184f106c01942e383d605cc24a8735060205bc61382e30b4a333c2da914d0aca2dbcb058b4c999f56bc5d442e385c62ed2613c16f03d605cc24a873506020bcc124947b05c632946c441739b3a05ca498c9311751235e28593a6892b407446b80db03d60c0417986f9020a309c5d98ccf092a2f4a667c105129207ac37983a32e3e5c749ac809728a5309e30987350492563445385a5199e309a8e8c30106120c1c37b86f3026e00cc21f96870cce0dcc0d586d107b9407606d81eb060e0bcc37c81052a0a068c2d085d50fb6047409b8545129257fa2a2c2490a8a0c4246bc0db0e6a07ac17986f9020a367446b8249176616948e848d7861a15163f2887d286210042a2811d11ad36768d6972f060254140d197570bb203b4bc78137017a086405181b683d707ac80e857b2ec2522c9d98613203a4f0c0f5896f2e7e144c62382451b3a2efca6293669b3b53540f58315203a144c9d986130af65d8489592c10dfe3672a6ad01d0c2607ac2bd976129362eac5a882f527e9531649a85130cea2ee438c86fb278214fc31081372dc9526e28988572dfa))) (q (ReplayFast.packedGroup 6 0x456220bc0db0e1e1cac367860d0d864a441078615035a064430285c30b96128c2d89553083e1b443398417049e215c2d3850b0f02163484c885d081e21eca578b7c90af048479490e710ae438c2558b8e882f036c387872b0d9e18343619291041e18142e185cb0946554c1068209011207f420f86d10ce64644967973f13b6034c1278359075e0ddc7be834f0aa2105c46c8b8d092616a4ad448d98486406c72682791ff5105e65d8b9d05ce105a376c12527cd13a627488f88aff092438393e32c8a594c17a87e90afe1bb242bd1752069213e10492e2902b36c43c08d688f0b1c448c646938b5e5efa30ac3792d3e0df4bcd8237208e4434bd445db83365c022a2d7ab11811496a7782b2882b36bc2d38d9085d355143a142e385c6169c2d48d3c85c735cc2d78d48832b0ed40cd837882e7103c67c4121882204820b7c5d10ea904862078cee81db4e543a740db8242036c52980ed02de35342d48d950a2a068c2bd93d70b420c1c0ca416f81da048406d81059aee16bc6a640ed81da048406d8db50e6a04146db816f0df20bcc37986f7060230ac8d0811d02e615046bb41738e061cd443a88b10e4a19cc3f685690a4a345ca678db3087a19b42ae825902760c8a0b7c12101b636d439a8a5314ae25bc0b782e31b7205cc43a88a91856234c447970d1b661c6c28993c10a7e04dc7cd42e38242036c0b78db505d205ce39a928482df03b409080db1b6a1cd40828db702de35dc6dc85690ada1bfc68b8b2b10ea22a446088d3111e2164b868db30e3210f40b98c2b0af605446ca85590a1616c4947874482e721d445887ed114e0bd492391a10ce614943c1860f0cda09647be965f2e9903b609080db1b6a1cd40828db705c6048406d81051b6e03b40b9812101b636d439a81051b6e50b4174cda718550b8e180942d185505ce09080db020a36dc0b780eda2d236e206dc121020a036c6e682e301da16942d58da102e6360a171c5650ae6360c8d68b3681db041409080db1b9a03b40b9915705d20c0417142e98242036c0828dcd05d245a46e742e981b60484076817322ae04146e68da705c750b461b4173820a048406d8dcd0c2a15ea076c1050242036c6e6816f1b06373c37f80ed186e0c040b98da10a16176a0b9c3010af503b6082812101b637345e182412c0d036e09080db01da16b40b9857303d646b458441eb8b5a16ac69b417381da0b8c06d812102e65a4418082f30df2068c9cc97570b4217543ed811d2e2e507c61d417381da16b42d581211a6d03b617186f30df2036c09081eb235a03b42b995fb278214fcaae8909026e106cb9440ed85c60c0406d812102e60b8c18081eb235a03b43798735020a0e8cb8e85b120ae5b2a0f5c2e306020bcc06d812102de0ba434981eb0aca35b4b8a8d3683d71cd40f584150b6a142c2a2469382de03b4171830106121bcc17986f901b61cd40d193990b4216c4b8084910d2615942b785732582081c92b91a08d27048406d816f05c60c0417493990b621bfc39386f90346168445788b9221e21cc40a91a88a8b1bfc39a872726ea22c4457888b1146443c34b869317290b8e090857b2d220b8c076857b2e7e036c0908545073a4fdc6d38513235a539c11b829d05961e14afd853f08361074b9b47858e6a1e1442786ff0b6a1c9c45c88730bf607a41ee484f978e1cec9bb824122011e168b48da48a8b0b8c06d87350242144c8d685450242036c07682e30a26311c0b9c8d902e50b8e090878502de03b406d8121109e0e7438e900b06a20b8c42b88d98dfe449242bcd872d262cea427c57b02de036c39a812105d2213c2b2856f1ada34042da887511522304adc88d3111e2164339970d2b065f0c6c086a31efa46c2427c1eb0b6a1bfc39a84150a1616ca20ad42d182907ae39a81ea85d3361c2b2817283d750b461041738e6a5a6a076c0db024203b417486f9060205cc20a91ad03d61694b258cc91b4a354c59044158e6a538420a42e982420ba442b884f2d21215e09087858af65382174c0ed01b60484174884f235a1cd43c2857316422cecb8a8b088f0b45347e241eb8e6a07ac2a2c2d50ae62b02174c0ed01b604842bd82e90a89176e2da85b285d31c7439a82e90aca15cc6c38d6d162a5ee437f85b502a221843a297c3070234d2174d14d05d22f1a2a2c735082b21d40f588d30aca30546c38cbf2d8635b2171c5650ae62c520f5d42d22d230ea076c1212eae5a440f5816f0242036cbab91ad2e5e0c0437982f30df21cd443a873b05aa468440587e917d62d4c6108ac1023a46cc186857303da03b41c09377079e064436d86dd05c507ae0b78da702de5d5c06d81210a2646b438a95f9289a183c0c896910e6a21d440588b103d60b545f58ac10ae607b48d993772eb60f3c1c086dd16a60b8e39a82a327110b5617a8d9c83d730848988b2082e302740dd40db824204140b88dd103d61be417986f7060e0c0416a8121020a374406d81a3275e23642d085d511a655043ed41eb824204140b887851ba105c6090810514ea29e40b887152c1d05c6090810501b61cd40b896a903d61be41798d9c83d70484082873502e25aa406d85131b4e150461c811d2f0105c6090810501b614540d1884f275e168417985db0fb60474b938d5a824304140f586f905e60c1c1848301024205c46e08bbb185e) (q (ReplayFast.packedGroup 6 0xf601e830701b6441c1078513247e1834303853f09fa141436985db2a7e2052184ceaf06190c1e01e84ad0df21bcc18483010a8214fc099813711c600f424a84ad01b61be429f854102661c7c180835d060e04dc1848365088a106c8ad84a1218613fc91f90c9035606c48f184bf1f863c847c6941d01ba12ac3d9884509e1238e21183ef11b31574996855691af1234b0891f290db33dc2d48d1090af0924b6e482f806e248a24ac03d095a1be417986f3060e0c042a0853f023a04cc09b8401284a09541ae90292aca1254aff90c3105e215c1248bce90af124c4678bb2905f068c2d044ad807a036c9e08513026e14fc256871d289a4aa40d594f4895b00f406d93c1026e144c29f8857235a12b4417835d0c1a1b4c36791352142432c1428e8c90af554c38792aa8edb036c28a81a32d3e00c43b6482f83fa06ac54047a5964e16a4587476daa0a29b42d045b3817a02ec1e1457b84922f2a298c363069513a6302860d0ba24e3a256c0db067a00f224ac243173110563098698864f13fc246403d882a00f418084e8807b10540ca84ad2df20c9c06d803d2dbe250c49985a70af654442d8853105e61254341850b0b4e1c8c7cb88b1115e216c9e988a3221e162c20884070c2246fc164882e8af713fcb64876c8a635b7c49985a70a1616cc24ac49517a112b649c80da832b036c10781950de615fa193c6130e6a036c20a820f007a0c9c17986f3060215fc49c84ad0a6224c437f88d70f4914c630987350a62169c2859667238244a437f8c0e895b1bcc107857f0602184c256962516990c9e3098735082a00f4193819509d215ec82889308f4b48fc3938b81116221e4b2d457b864e06542568a8d0a631cd42bd86ff049214c49bb457bacce30a2274c96f01b6083c9fb839d07ba0f6c17682ef06a20a7400d8139014606ea256c4ad0dfe28ca256d6671839065606d9107041e06541d1837707ba0bb4369829d2a22008c8cd4415895a105418082f3007a15ec499886d0b4e13a2256c4ad0e6a1054180803d0af61e9412488570b4e5bb4a1684111695215e5c785af2bc11e96bad96070f03169c2d78c028af7036c37c841710ad12b620a83010df200f406d84ad0af6215c48c8b9c8af7184c20b8a56895b1cd42568b4d171a16a4a1644ad94c21e9220ac03d11b212b43c0857b082a45a441ac5a70b5e351a20ac41510691e066c8857b09d245a2256c8d9007a12b42bd88e3125e169c3c09169173524be5da86ff22d2091429848e3807a12b439a88e30b4e58d2471c03d11b212b42bd892f0dfe09244714b51841248fa497cd4b2d5e5f12494c4ff0d161e9a256c61311b200f42bd892925d2184c01e871f01b612b4124975b200e16a48b644ad8c2635d412486ff22d21c9cb009007116222cc08e86730d0221e444596fb19fa50c417084ff0dae34cc35184ad0d3124a62bd8cc7197632ac2d491689233599c60848d9807a5d5cbac892911b224cc39b85a70f4a491246cd759032a5d5cb9f80db0e6a184c497850b151a543448c88d8951b169c39a9634925f036c546892f11b12a36b33896511b124a6bac803d1252250e5d29667183124a6bac81952e7e036c4a1892911b1250e01e97570c26295c4a18a618b520924b038c00928700f4bab861314ae5d544a14a57973a092480396070cea30446b789ed8766472a4a1d42d2f72229c4548c0110c222cc447849329d24dbc60b829129da58341be48d98b9a1c5407648a187664cd2429c0a101b513ce38d866889d334ec2d48d7085c70e341e54171880237c201ec0db007a0bcc379830111b213cc107857f2f1a05c449c82e309d22f3c6b28dad0492104447c93e110a513a610786131286142c91f817309d222841248bd30e0e2d5a0b9c41102e5250e5d98d490492591a0b8c0db041e2e9c6c78d3d0492184c49c82e31ae6124c91f8d070816233ca68811d02e124e610781a325921856282860c8aff0e8c1ee86c70ea113ce18089112f1a215c17189390c2a184c279850b0afe2f4c95c8b568aff184c12484e9082230346b4857f196d24e65d396b71835244606d890fa5221b149a54615979e35946d68c4308221852484c5cd29d9239e104947091b30c0406d92cf11b20824107835891b31bcc39586cf0c19215e18083090df2036c0d193af0b4217242e2809b2f1e128405e801d259258cc9634837802e04e4a304615ac8a522447c44178b8e4eba01ec0db007a028417184172e4a18546b28dad08225aaa40ac0d3073e0f7230ac0db007a0284171841701b60284b92881509fe185240ac0db014213cc3c097d519f118569a5881509e61e045cc88751182229cb7688d3111221ec200970d1ac210f42428673295d13ce5d997c51a91105e01e80db01420b8cb9f8ba71b1e34f420b84e7014235cc2498735115220dc27f84b70816341a20bcd3d1b1e0284171918b014235cc24986130e6a105c683840b11524eb443e88372e9250c220bc0a11ae6124c3098a2d2696364cb0293ad0d461a94148923f1b160ddc302820d03fa1a2c21e866f0b96034c1338a1c8143170c9cc403d81b61794387872b2aa619cc36886c30d9e107c948860d0c0a083c2e585c30c2a128c0d581ad082e215cb6490ef21523ca47b190e721c6132c074803d0956028492c84f290af5be469d8d051ae22e942d4840b0486) (ReplayFast.packedGroup 6 0x24d40f889fb0bf22a244ba8a250aca226c1c083951026267a2fcd4230b621c5438e870f0dfa17e447d89170b56159459245f9806e2974a1185b10e2a1c741e386fd0de601b40348067030e047453185ab0aca4e9439387b90bf222c4273884b0a76100424392fe94c728d433e8def2b920e04409898c94bb508c2d886fd03d2081c47d8a598b5615948bc49fb926a07c4a1185b10dfa01a40338021002a05642b981390e4e381445c81e910e617ec2d588e38b5a27ea0f8c0cb0e2a031ca1185e30e321c7438786f3126a01a40338a85145a07c44718913024a159c7028a591eb64b8c40948e380d2019c103818683e31c3c38e897d05ea1c6454283c70dfa008400a811d0272081c0ac803713e6097c3dc88e303e20c8c3f687e12aca0c42471c06b00ce38bc2fb8e630d9e238a0f8c03703e201ac01191992aca3f223dcc06b00d2019c7c28e651fc207c606f81c103e21ee43ba920100f2000c9124a5992fa2a5c06480c700da01ac4d383c5247a0e543ef8f4f1eba443c31f943c94a71c5403680690a36175c2b049e5abb629848bb499780d601a437b86ef069525be3f0873905ee578c3b34935926a298c01b955313c925ae17d8383063d24d64b58a590e0225bcada887912d629645299267126925ae4b5868314a525ae036806b006e2794345866f2a7a1a8c5338a5d248e0efc4588381111653a44b594b7132e1c64035806d0cde1a8c33686f714a60ddc14895e4a9d301b403580690e363bd437b834ea9cb0b5ca27829ca9c3198c6cd439b83920e6a64bc733192d533e39a94cea56b1cdc95a4f8380d23e0aa6cc0632b11524e0499492a3fb01848fe51b5811e46d2a6bc0612b2950ae22f803b00f142b60b090ad08a645840a08011000650aaa6ac08f23cd534e43a88a710164614b7183ce92f325e4a3854c58b9a1822a5ec5a9114d52c6385874f05ba4b72a4dc04b0105522e38986bf0ea11d5636687548843016421054898ba61822a3dc0fb245d25e62e6871512f625e43a78753267a0b740eb80d301f618129c8d3910e494e4e35c93928ba3174499e546f85a250daa29c3ad0756034a10bc21707b928f651e90a89d1b3d6c746815d1f1951362da889ca133013c0434ebb9e623a8484c8ebaa83f369c6e2433386661beaa05c15127624fee37c93caa7eb1bc4379811aa583025c04c80c101864c54ba04cada58232b42d78cbaa7cf169c2d78a00840b02ec1029284a7c3169cb7653dd8e3a15729e3c6610df54f0e10781baa76b142c29c53b38b62181a9d3c155069d41360f283c0a0935d742d585af19e13bd638d866c98373bd460d502fa05e412482653a183a6444a9cac30522254e260eb81b2a70f00cc0cf9732a6eb1c74bd653678712570491b49db93b600dc2b289e4a6730a4c156530f8b624f741e652e98b864e5a960c5a70b5232aa34dc2931ec653dc34d52b982664f5a850c24121414ab62e18606992f1ce439a8c9698d331a463d85a918d531a62d285ad18d14aae91b928f85464c1a6aac38921411e2e1c497448d4f1a9c3c58d7c8d4f16ac35341ef83de35fc2d78d54a50b444c0db4f3f81363cfa940c38906d9412639f9048a4b716ac2d68caaa4b302dc06182f0a4af16c49ae492f9b4e48ca0d0c1a1125d4916165829ea467146ca72521fa0ca167a8acc0d122b14746165829aa3770a4c1b5519b81765ed28bac2e7051d456e73c930ea2b302fc178422984520a828a6d63706bd44d60ed811102ad3e5e0ee91129e7f0fc40194f3d9e7a31742b48c729e7b15947cb4e059c3a3cfc70281611e7944969129121801220a27b8cad30aca2b3a70ed1211c3a059c7b8512182b6057471c510d87fa129a77acef50ade402a3f1c7e3061930368d4889d1819440eaa79422a2030b7436050cb89c2110a861c707278d42a61c483cca1435d149fc9236a133112c7555057a68a546c36b459d8a420684294859b0b3a12840d0915aa0a3590c94093c6a03b06742ce500b97e62fdc2b28bfc94670a4c5194f6b9ed61d0a803c71b1b4e1bea7fec38917a93f16120937e97772eec720952d1fe13f0e17b94509f3709041444f978ade31627b1c241246d3ca6662838918f13c860f285589cf302f405d83c09b8b1c74ac74da78606369a498c06b019224c26e1c05525a934d605e80bf0d812eee69a8bba9b4f0c140194d9d89ae141a6cdc2db04d5362637f97b69ab3590c91b8bd491bb1bfc46e4d538dba14ca6a3c5b10b350dbe1c491a924be0dba0f7c5ab03dd34d613f82731cb134ce852827920d1333e51a8a970aca299a623d103006604bc2a04c27988e309cba84ccd82a24ec42ac851d0885331e86385e303c6487a652c14d030d30c60a88344983730c460d4c479a62364c2b18dc4984f15a42b28d1e981b1c1461f4bbba0aa54b473c481d80ca20725cac05902712a361c6838917c129b60aa93cc94c31fbc46a41f9840a07e252bc92320aa09f473c4a33a46e0e248d1496f8cfa29624a1c67d138524e6a58924692675854aed493180d2031c1e08344925f14842ce492384f60a1472c43a1a7f6560a1cfc39f07412466b5791ba804b0054012806700da109c24348e3802a0094033806d084e122a40ac6ff286614acadc47b3849255f22a2c5450ad215b457f45459a0a15d458c44ad8e06356224ac50b0b4e1512183c7190cd1)))) (q (q (ReplayFast.packedGroup 6 0x378c31a882d0936125c25790651d5a3852416c4cd2b2220b2832c70d0136386404a8de30056005c2578e15231a108a739d0651ce54a7e9058430a3f3208caf050658e1a5e8a758c09b018a030404b90649d275cc447e4e739cda2a6453c8017013200a404b8e732b4626ac12982451c86388c1b38e3c9ce729e400b802912fe5cc44d58253072a39be1228e429cdb472c3398e6d2a762a4404d80991cde3a2c35986951d25231e463929f1e1139b633986b3018600a48fc866e9bd737ac71e82a91cd938ae33996772cde38ac3598e729c5738ac5484ea78186030404c8097065e3e52739c0991ce6026c7538eb10d2a2a42715c09b1d4e29e47158327141e3ab44fa840b1d3959be00b80290ce659bc34682531c8e49641408e7eacdf030c01482691cbe005cb37567b8cf229e2756c02b002e283c213849329322932715c0c50182026c04b9065012e38ac04d859f1d5a2932b3bc0c3002e00a41358e5f2cdf09dc1298e46861700c4017830aa883537ca1988810dbe5102a43c683283d3666b6b94871b3159a62eb92e085d30e2417490a8acc30e2429a90a8a9df0acca778630acbf0e8c1d488fcaac35584374862ea39b1c0c8e69642acb709141208bb6acab1ba41865651834658dab27c20f0c0d591e308947cac834e4c94853918e064e4299ec5df267958d668b93851a0158ce6bc8573162d58be1248b38ac5715942b68b2c967f049459f56278d6e51ea109c2130c195896220855886e30bdc1498370ac2b091449c495d8e1225727cdd24d1f35583e39c9132ac1b0b64a8743fd87fa164c25354cb8d46532ab05c24927a94f4e9e9934e8ce31bec33891c72c1540f6725845720794bd600d92f4ac170b64b03c33b04d151ce16c832f2a1d51be35987130d1610f4333541f848a4f52886d41f0065417e272946e8bc31c542f0875293f70e54381867d13f651cc9234e698a3644324fdc25f13f539467ff8e691ca13ffe7ff827904ea407a7ffcfff04fe417a8ccc2272331215e37f8856ac03144caffc71d02a21572094c103038204a2afcc24516c54ec628993b08807169c2858613082218ac2498402abc74f0402c853e86d70e5417d836a99cb3394628839517d957860e180e70f1d429616b829a92d71c2412f896aa0ab415481590a504e641a282ad5e1050209dc82a55e1a02209ec7f85545881618aa879d545290941e630280fb0c0d41c687990710c7241e2879c63d0c7643caae7c01d01095706122824116a5247648e80d2ab6f00e403c554daa9a05b40b08f8ca70f115c80a532d84de09ac19b91c6a083394422b9040867307a49e086070a7a0274ada81e3021a01640bb932d0672170c9c355b58c1a1b4c1f05387a70e06daad9d44f05354e1e034809703524fdc1ce8301289e4aa49c3551789ba165ca8b4ead9d5a161c75355a9845e194413555958c961beaac7c319028956362699718ab130064ac4436d85f60db21efc341066a0f7a773c091011e3b9a795c4c5099e3caaac4c02f0845560e0ad8ecca273078c89c557d845e0b4c1345563809604e2aa0cdb31b0215946e4553f81fa11e4042552d87e25e2a191c06100c60c8aa7bc2db04dd53d60a8818ca7ab53d436d93d4a9eb5b6c39254e98d66199aa5bc4bf09e14f169e28b990d062e4a9e2d55316fa1a145c953af8c4210fc33652ff8e021a943a0527d8df21bcc2ad51a5a34a2aa42b28aa4a3d72e9c5de8567156146962b9856d173d462607d86d683ff07fc1d383dea2f31fa491b50678a3e1572828c351040e0f7a7f0c5d726b934ce0378a571a653e4638390509f1f1c1c8c4889c9f0b075c8f54f818cae4cea759c4a91d653d7626095209eb703dc03381e524f93a8e26383ed085d34fe0e781468a6b14d44054ccfa0ce0c6485d4b2587025de253dc8730b6217ea531c77700f128360c88a04941316acb1645f394120d3a0f8c70f126a283453185730aca07c453d87150be529ee4da88f1a35a23c22f9c935141a298c2b985650e3a508c2d88a7b164a0e3477288db1022582c2f983cc964b25848d688e894f7333c8d6891694c728340f886f3126a032c063806900ce289453181e90bde07b44898715030e2a5ca11811d0bc61c7469f897d134e3b94533d1a52479298e0f88a250de6032c0638715152e508c2d885e30e3a34fc4be89a71dca5514854474b8de61bc40d1874b275d28360f88a0d144a060406480c70e3a1c544be8a9707860e3452ec35b2175289638789ca941b43b40f886f30196031c03680690e3a1c545068959139e156444d85e3072a34fc4c24a0d8e3a031c0f887150e321bf439388af221e1bcc065806d00d2283451289810ab20e242f18d3f12a5289606580c700da01a47728383135a156469f85e2941b1c9c45787eb11362604544825f2e9925c64b8906694130e0444d45358fea2812085c10b020614d2482cdf11209281617b836c93f70bec18f49718c7e4f123dcc191113d17e6036806b00d23e447c0863f1f1d07c60f885f90e1e1c744be82f5126a1c5454b87332782283408e97268bf307c438a87190e3a1bc449a85f9151225d43998a090b5a0b522fcc1f1126a1c5438e80cb018e508c9e085e3023a24fc20085f905ea1ee45028ea32c3d1ee637885ad1be229ec39982d48bf337c44b841f181961c5406394230bc616c438c871d0de6) (q (ReplayFast.packedGroup 6 0x20b406b8673146224744a08a9114ca16ac04d802b004e005c0148a0f25c21a8c432951d150e51dc30c8a4d0a16124c2068699111a2244426883912ae1b1425b49578b56026c04a85ed1e5e12cc29944b78b5612dc87d84010bde14bc2478fed02fe3da2432ca0f14ca2194a3b8a4c90cb16acbb9886492835a7448e8a910e6a20b45328a310b56035c01580290b622504543854f0a9251dc30c8a4d0a16283c249840d0b1618dc42e889905e64d32206c493081a162a4a0d69d152220b453280d7128229e4518809b0056005c04c843d13ea10942b1840f21de425434a90e292831acc48ed69d105a247406280c10136025c90f491d9522299454c8a31149a16d4285912d141d20b63399153105a2534883891d0056005c48492c0923b283c54889ab052624745268493121226ac4e680c30182026c04c8a9907820e24847491d812e4ba2432c43d13e920b6b3d8a8682bb05747ab438785ee28f206bd69d01ad0e160ae8f4e843b09f414282831fdd035e06b9107043a036c4d5421d843a2a4414182851059035e339821d01ae007c06080c5016e030c48e82f106b634ca06bc9cd15220874142827d00be030c05b809b012a022c04c8029012e2194ad189ab05e22534149905321064204786907f04d6116426383ed01ae0e1c1c2863524192196548821d050a09f406180c10132025c98a83391356030c05b809905e225341499053065e41f2416c94d0fff4ce43eb9185246d18a69058ea2892f0c04b9f42e9812a02646f582e91bce0a8c6f642e9854a0a9c71f421d843a125c174449b8186030424d42e98c5229e433c82e8893723f41dd42e9950e25fc06280c30182007c05b809b012a026404b8673123a19bc35186b315322a4438386130e623e54749837f139a519c4d582e9151a576c17d92f111a63e2c85a90611f7e3c7443c8277256a126c31847318de645f2174c97f15321c1c06180c1012a025c1e289ab1d26273498082e88c5302dc00b9553010915de76286291da1125e10e8673092e1c4405b80170e6247ca24bc21d092e15da3bed4d3129915de53c80b7002e0264014809723e62a442bb877d139a58dc1a889ab04a22534121829320091df606180c10132025c1e393148aef2a4453c8099012e568c4d58577139a51e492c894d05ce090c14990028aef025c04c95a3135602dc00b91f3129a090417b905105c24ce43eb9185062204744ab44978ce654c453c84970cf2472c54344978ce654c4b3d8a870ce61c5c359866f0cce0d0474243398132025c19c421d8132025c24b877d043a0ce61d995a2843b1df424b83391c5620b4b3d86390c7a1cf418a80c3012a005c04c8029012e19cca9d826b04a638ec72a8e251bd239ac10e82a70aee396c1cd87ff052915de39e83310e9a38342bb8e66905b030c00b80990052025c3398a6f150e268434689c504d6094c12292371c4638f471d87e106ce09ec97e477d892e0ce406180c10ce61df44168a871516268434683c1138a0e240618017005209ac1298e5b04ee390a416c77d092e0ce471586730c7a19e406180c1005229e453f899d0d1a0f044e0838904d6396a3bec497067238ac0618017005209543be863d0cf224f4120826b1c751df600b8029013209549fb80c3016e29bc4a0824904d60bc4a9c8e3a892f0ce47158673092e1df4416863d0e562a1a416c0c3018a1b04061802904e2026c730809910591df6061802904e2026c04c877d10ca3984416c82d1cd618e454148658ce618f4432477d8ce61df431e9153150d2196a988a868efb030c01482710efa519c706477d818600a4138873d0aee399c3a680991caa025c7128e5b06ce071c084809b1cc21df42228ea325a6206a3bec6730efa1154732477daa6227d22bbc0971c4a071c04d8e6107da131c01580170b0e1704432920b085e1114225877c892f1c5437980c3005209c40608099012e3e541bf849712f62a0c54a89a50c7a0e5472d4497a8ce030c0148271018a026436084970aee20b431e897715160e544d0482d9caa1a5473545779ce21a5474d4497818600a4138809b1d2e38647309071063225da19cc0c30182026404b8e6d1ce60ce4379871b1f290ce619c8497027655ec73980c3005219cc33696070ce619b47398e6d1d4e1cb47368577067219cc53c8a99149a1a144fa832714ca16d474745778136025c2cf8e6d1ce63ac404d80970ce6168437886f50df219b475383270e5a29e434289f4892f0ce424b449b87da131c22584af253a10c219cc3390ce6454c38c955b09350ce67398e6d1c56031406180c1012a00ac00b8099012e19cc2a5946d0bc6454c2f2849b0a4614fc9e0842324d6540c222913b0aee37cc71c8339262915de04d857710aa47c47518e8a893728c453c8e2b0056005c3398427141e122c20889f508aa3a8224bce731cda026c04c80970ce6125c7138e751c1e39dc2c3882c892f125c7368e730186030404c8097093628747ca86f90de6155a50ec09b06623a2a24dc6731cda39cc715849b105b030c060809b004e026404b882d143a3e540ab947f0df2168c526482d8136025c38d833106823bd437a85a30e5a293224dc3ed098e18d406180c1013200a404b8719086e20843b2849b1f2a1bdcb5c449b862a0d0485f8e250b0e399a24bce2b1c3e026c70c83ed012e381c2668587012a) (ReplayFast.packedGroup 6 0x1a2c1354e039d8e0b1c31f821b04c23b3418c83d7263e3b3a54ac0f323e603cc7018ed1099e00740448ed9088a120ca908ed7241603a442084f109ea26542f68a94810303cc0bc80811dae1e76241808881033b7c07981d50f3a3b2c04080171cc203448c783d71d993986033929525363b1c3e08ec88f3b3b7c26780f302f2380c76883e51be610bc905884109ce075407495971db21e7427a89950bca17b410c8edb251a3a940dc4e55811239460c28ecc9c87452c7664e3381d213d26f9c44f1db1225e6f98ec7044e03a444b920b10d2133c0328e330c6a5164a238ec905b2512476781cd1d7e09b471dc3351d9938ce22984cf086938aeb3e80849c4309f41418ec714163b1270fc4dd07f93866abe8e17865e3b3270ac3ed07ce3b4c768847505d1383e18a8ec928063b02703c27b04e609e476e8ec51bc237cc9038ed69be718fc26780e904f2378476692af1db23b0c4bd844f13f327e44204ded80ce03dc8a8801f1bd71b2476e4de7898e130476a8ed701363d6a63fc1c118fd378eb098ed49a67154476d4ce59d2a3b3263fc5511d7d2f7e2608c7f112e482c5ef843098ff137404d806b037a0af407484c10d621cf45ef84312416210427a85e52f163a940178ec1039206fc0e38ecf1d863afc16c834101a63884108815697bf0f8cbc54a9984fe3b12546c4c100ca1144142827b050237847668ec71d8a4abc8fd8ec31d9e070c546940707c600341f68e171daa17c454ad78b1db52a361408ec5050a378476692af1d8609ec76391fb1d9e070c07482bd09820194905921101223df476449f9a41610d222ac1e113f2055c00c8ed9089e115c22a8ed71bc23e1c76e49f99d9a05f4464cde108ae3b62427c74d22011e4626794bf1dbd01c60388ec3259605ec0888ec103924b8c7674071837e07140e18ec11db63b3c2a5855300e2583476340718aa23c2c7648ed3226a05f46f08ed908ae05640388edf1dc60f44115c2791d9501c60388f01000e4a8a038c4cf0c7e0244163806900c610c413c82751036208490588231d963b143b2877911920c540389211109e05640bd936500f23b0c7688035037e07140e18ec11db63b3c04b81110aa6152c1e8822b20b24aa4019407181be01c4761879102024b2a427d1351d8206fc0e48ec31d9e213c7f147c18f823b7413b8ec526463b323e0ca8b088a4d5c768847b09063b4c795863f07ca1f044fc4a8b81ea2a1e541808893f34d5c76880f501220b1c031863f1192133c1f283150f3a3b0c76689f902fa3b3c0448445090610c48fc8ed6950705f4766464d8c7e0f9426784368c8f19343234a7f88e63e4a539d74527f240da537ca6f1d42114c8734a6f888e113475a499d8e6a2672532c4ff0c1529366698565197d28f6a518cdc947732fc1c48c74946330ec66f83831919287650e8beb072a313a50ec38d07122f7250acce5071a0e245ef454f8a92153c8e34a0f9fd238cc0b28f6e940705940b5816d1e6928062ec901c93ff037c9114915898624524f7cb6f16e615945bd49c5a34a47aa4e0cda7279526960aa89a18e3a156a4cec7370e7231fa4cac9951ed212bc76b4995896612a476a49898bc21b021c5c0e700c2058c2fb846709ea210441e8843240220a43dd91f5071652ea4bfc5d922dd25ee26085f7089e13d24bbc01d0885255e0e0814492830f9c415c4a912821a5424cc83f105612624a0c4a9296d247639f8cfa922b038c99948dfa3ca535c008842e917b20b4815906904ea3a42416c82d04fa09dc720482d9fe20a0c72c42018402181a3c1ce51105a08743c18e51105a087471f486581ee526a41bc38d1ff920b67288281050609dc72b478384f638ea34bd23d18b90ba60278084852f03d404442538a26580a00fc01f0d060ba400b80990052094c5398297127a090434b899d11fa0a4c1a89004852f0ba44e082970d2e267214bc297214224f23bec62722511a5ea3480da852f0a5c00f83810712472c3418a7e8b131bd437894e8896f44148c990fe895716a44eb43978e6e1ce44ca42e985d2036c174946d072e125e24b8a030b4a280224bc5a90b5a28ea1cbc397117a007c1208683296626721cbc01f0d0624f2174c01f05d21a1c00f868313dd0ba63398017052e02dc8f9843d064d0a5ea5a801e844b4f9c50a85a913fd064e1b1834881af43cc772401f804e5a7425b801f149a526441b401fad3a12dc48a882d14ca030405b8095012e1cdc2d2801f01ae273410c81ed03663b8408e877c81af5a7400f857d105a299406280c1012e519406b973107a60e8c54c85e31311035eb4e882d14ca26ac17b9461023a035c18887e92929035eb4e94c8803f5194b4e882d096e007c4d58a650b4a1cdc11280d705c2253445487d904824ce206bc2252d3a030405b84b7105a08640f4801f0afa035c06280170052253447e81930bc64a341d483d922965384126821d05d1064eb4e882d096e007c4d5894d052623f417b819314ca169439b891511be026c04a808b0132537454c85b528a246bc480909b1e2a0e5c06e84ab097e15c49444225ad3a2a4200fc7370afa299406280c1003e026c04a802b002e026404b8365092e5cfcb99972f28ca25fc179838107460f541e98a990bc616d444e8f8f21464314791908b11aa507415285890f061ec411286970fa20a5a25bd1ad2d3a))) (q (ReplayFast.packedGroup 6 0x4402d8edd019a09a41138ec51d9a3864344835a9c333784766827f1d960f5c1e885211d8500467698edf0c6a06f418a81450f46208c21a843700ea003400891fd05920b0c70c8ece80b737840668283050a3b147668ecb14160cd41978ebf00b64486a228ec29e43078479050719d8a0a0c13f9070a1ff3b648798de101023b0c0b18ebf03b606ca87dc867103d43ce76c942902da07547614eb19d623b2a290c05b1dba378406f8ecf037a033402f8521062a282cabe826f1d8a3b2432b865104fe3b4c76f8ecb099e3a5c3ba95b708a63ac2290c05b1dba378406f8ecf019a1484762827f1d961b2c76f82c921de3b4c32b826b28b23b242a780911db613448ff50ef837a0b242678dc5a9ae47fc0488789801a3b2421b863528b1148602d8edd1bc2037c06682272a32511c76986350ca23b7c2679365281e3b4202dcde101be3b3c0de80cd018e030402d8edf218a0a0c7628ecd044e282ca2a8dc5066e0cac18a86350cb63b4c37d84590f123b6c0ef8ec12826489ca2b87a322c23b4441187771d2201e42908007115610c476b84c7282d431684a8de0a16b37845058a9880b7378402d9095850a3b2a02dcde101be016c76081df1db613448628ecf037a033406380c100be0a0c7628ecd044e282c3c49455062a0cdc1958ed30cba1bec08c8e911da249cca2b91210ee537160668663288d1e2606f81bd08b2133440e90ad05920aec76b8edf03cf1b34765405ba18a378402d8ed3099e42d43c4405b83d204ec0c881e70a9e04248628de10f1213142658ed71daa42541fb81bd019a031c00f8de114160c54a2b8ed100b644fc79f8da70cba37123c4c109011e06f40668788a18b378416182c9057a3b247678ecb218a4252871c31504d143168eb83b12869428e331865721463b746f090b5844e4252851c22705b200a400d808123e602148518ed30cae10ec76e933703124c6473650a38036021422280811d8647cc1178ec91dbe0b0c0488623005218d421584cf086a428c75f817d1c6a195424191c71dae44bc0738edb038a4142851c81f22c205640408ec30382535c91280e501ce504c7658ed703ba426e27d9294a12b0a0c7624e199c323b22840c2bb05923b2c76f80fd09b24a521c5cebf059a09ac1c580f5010a11148f98159059a09ac0408ec31dba0c5476c9081227a54fc3668ed11da63b7c1f2895722c6501a840c0811d863b5c840843d1da542060738957120f25ec42287a287173afc0408ec3200603d41668edd009a013c2bb8ecd065e3b3c840907f010203d416680891dae3b0c76e801f00d63b6424285f702c6198c21d8b2b120e3b7c069860b098a077c1c58ec0a103013c768863501023b0c07a8edd062a3b6423081632102022423c8ed312ae458c219508181ea41fe1a882f09e670a0c7628ecd066a475a72ac0f9257d3946260884124165482110c2d901ee020476181c1227a0214768801b07ca09ac31a8221028902063d480811dba03cc7668185255e022476282811d963ccc1eb8337267d380e23c95cf226d1ea676380811dba380c7658e510f5209dc7624a9584f63b72040ce551da6020476f8a950d963b2a72ac47b1ca941f69a48442a0e33b2c834c6cb1db939560798e54a0cb0b747c984e30056034a82cc3670331414e0e6806106321efc908875f0f7a003c13047bf8012002c3df50518c6a111421e8ed300ca49e2802c2b5059a0b3c7638ecf043e0c64130879f2411378e76f84cf0996378c76950038382070c75f83411d9d3ff63288edd017e02ec05e80b71ffa378474d8e6a9ffb19441418edc9a6703f476b84c1098634cc7694feda3c249ba7f4c4c109863b4c2a78eda9fc70b6401681171fc61bec6e2871904e13f8e01682d90cb6385c1384f8b898649ea7c3ced701ee3dbe23b8f699bc23d5e1428edc9e6b0dd43354ee386ea165403681e509c250647718ecb01ea50d46f08ec51e6a09d47634f4fa6563b3279ad57d28b21c6c19d8f2b8cba1bea791c0f51d9611ec76e827b05023b1c785cecd23f63b12771c37509c20794a0c8ee31daa165cae34ee39db201840b1875a9cd3019c75f81c11d4244f47688ee1090611e476e8ed30ab209ec3268ecb103e4c447344ee181ee4adc762827304ee3b2c75ac6d51db939a68b0958f1d9d2a2e0268ec504e63b2c5458ecd01ea02240c28ec304ee3b7400e8f931dbe0b1c7348eb18daa3b5a734cebf01120564073855f098a3b5426d93eb0e32535476095071cd2156a756c841107a4804892455f897e024c073847b228602240428ed1285e00747c98edf1d4e3b1c03182c71d9a05f476c8ebf0bee116c0e0855e9d4f11ec32b940508853a8600b809b016e007c76a8edd010a120c76b847b0c523b4a74dc06701ea034a74bc09105824842749c2751d9a0cd47634e91a5525032747cecd066a3afa314cdf301ce18a4420897b1db13a2e3658ede9cef0ad415b82b9057a3b2476395a91dbd39d6908920b1be63a8a739c0f304fe3782738c4c51dbd39b67628e6b85023b2a721c0bf01ea3b2c735847b1c8539ae01884430cae390e1408edc9bcf13346f38eda952b2a547638e039d9a4abc1398ec4952b020476f82db0ca209ac00d8e4281031a8c0408ebf1c063b2c7288a949c0739449ab8ed1099e3b64a9088210eca03cc3d4808923e63b1400d8e03059a) (q (ReplayFast.packedGroup 6 0xb449174907920e3b1c3d489579c0e3b2a483c03b07ca133c22486350862208c3bc920b00ca241c76580e104fe01e4762942923f60cd4767957d00e23a5c7644907889200ec40b8ec3059a511240bc0df02da01e23d4c42b0d461b54337447f888e483a13bced904ee11fc7658edd01ee4adc2d1c2811d8911fe26b80f700223b7400f929503c23b1a13bc0f709ae0204761801104ee3b2c75092951dc23b1a13bd13d240e03dc26b81d51da6019c0088ed107ca112413b8ed50136034c7668e7701023b0c0728ec523263afc0e08467099e3b7c16d82731d8d119ea6b842e84ef07547698ed1089239dc0408ec301ca03dc04984c71d9a464c75f81c111bd07560ea801d04ee3b748a48433803a24ec7658e7701023b0c07283f71daa024c1f78ed11dae265425f8ed90bee116c27789d3107a31fc414427783aa0fdc1f78ed104ee265476b845d01023b0c76c85f70c1a33c213bc1d501ee573a0eac4e101023b0c86585511db23afc0ea8ec70cc6195c76f8edd003e0fe413b84331dad09de262827687f3004415a82bd07f110ce76e801f002203dc95b92951cd909de0e0806101c617dc2338ead09e9075627085511d7e1524865863500ce00440ea8ed704ee038c0f08edd0c92193c8ae8edf058e53548298ec11d9e2a2c04b8373022e0214803951522250fe674d8eca84ef075476b84c51dbe3e4c76e81e184ee09ec76291451d9507560408ec309c2154475f81c1219618d4033801101ee06f476f8f931bda3b74767801f0632034c0a282d70f423b240e9c765217d06f60408e691d8500460de8de1002211142198ed701763b64174845b1da106f600884331dae033e2348ed880b750ac768401188663b5c00884c31db6016c76984bf12fe3b52008c4331dae06f40e98ec300223b3c0f081dd03ca3afca098edb1d2648943d188451ded00462198ed701c6033c0ea81d31d8600447638063037a0b141fc8ebf03c63e2c76d43f980223b1c2198ed701c60b1482941d588663b5c07180111d8e023c0568ec103b6077475f90531d9d074e2198ed701c6004476381bd0f5207540e981d71bc23afc76094131d9e023c162831921e647f2073cecb1d163b72071c0e301ce41fa067c63500b63b4c2198ed700223b1c06780cd120e37840408ec307f211ec23a8edd1da23b6431d85f71dbe11fc2d1805b1da60fdc87045a388663b5c0088ec700c606f40668ed5132a0f9c2778841107a205c4148eb3057e3b149be8ec887f30204761805b1da610cc76b80111d8e033c05d844327d600741f783f91daa020c049942f02b2053c75f94d91d9e07740f28ec10b463b6c2c38cee920f241c008825d1d8d241e31a805b1da6004476380cf120e3b4499d827d1db9241e87984331dae00447638063037a50ac3b9825f0f3220a404780091d8204fc0ed8ebe88ff023c76081dd1311016e23f84331dae016c75f81d51d86078c76d85f11db2182c87f844f029e2be223fc4331dae016c75f81db1d82023c0de80111d8e018c0ea8ec301ce078476782c503c63b6c2228f8a80b73b642198ed709820044763805b1d861ea40e981d71bc23b0476780e31195016e2198ed701ce241c02d443380223b1c05d914b1bc2020476191af1dba47e476582771d9a3b1495b93231db210cc75f881f22c2016e0b180111d8e255c02d9124886746bc76e914b1bc20044763844508f211fc7698ed10c7a10ca8fcd1af1dba00448fac27b1d8d47ae0ac8088a35f0044763914b1bc2481c76282731fd1464e0be8088a2fb09e4763514b80223b1c8a58edd04f23fa28a5c011226f09f4763512586323b3a877c4a706ca4c6a851c0e501c241fe76180811bc1016e0de81e103ba016c75f50719c2e3b3a70cc65704d508ce75f822181023a4c761405ba8264892008c0bb019a016c75f8221002208cc134801b15072a0c8f9423380b63a3a110c05b1d7e02ec066815921e637848f9801b1c7609a202dc22100b637848798010844302ec0668269003608840ac91f321e63782110d57d1d9202440668269003609bc03080bb002202040428ec3088a0884331847921463b7c76c8ed71d9e0b0c26280e70bee4cbcaf04221819a09a400d80bb0022021422280811d8655f47648091044e3b141378635037a3b4c11086511dba0a0476586cd1dae039c260843511be207c16091611d9e48940ee941284433b4c0668269003602ec00880852afa3b24048823304de06f476f84cf058638d422280811d86120c76b80e711bd016e02d863501023b0c70c86510cae3b7c76982211d27058c76c4221899e02ec8a18ed1062a02047618e931dae120c1108ecf21de03947f4c6d51d953a4e26783e501ce111c87784311d9e207c0ee81e522c2504c69f8eda9c33099409d8edd07163b2c14093131d89016e05d80cd288e09ac1378ec5003600c418a91f3010a056402d8edd05023b3483f8eca8a43133c76f405b81023b0c8a18ea709063b647688ed31dae255c8b18f5c802306f40668de100b63b74008944704d651641378ec520e23b2418a827f1d263b7c04882c31d963afc766832f0daa148476b8ec31fd2038c0e9941323f9004602d8edd1bc2017c0de86350ca2195c76f8ed3099e004475f81e103b6078c0ea8ecf1d823b6c76182c90e7e023c06f878c8023016c76e86511dbe195c76984cf1bc2) (ReplayFast.packedGroup 6 0x4574222847308ee11ec7688ed71bc23b6401d82791d9a3b2c19883d11dfe16cc76181bf102e12643b98edb10521d3473841cb804e0084008808301a603540a58ecf05923b1c03181111d82023c1608101005e072c76f863f1c0e133c7658e9b1dfe03f46f08ec31dae06fc76692b120124c9c8fb90ef1da9072e0e585bd1d91072e01781110226045404180270042004406982c91d8e0c6c76e8647099203540a58ecf00c63b0404782c1052211543a68edb03964ac4433831709423b5222ac0111f2a0cc476643178396161c880873d0b81020e0a58ecf05923b1c03181111d82023c1608027017e12f418b80831da617b476f92cd09ca137c22a8ed68bdb381c76593191d99020e1648ec7062e020c764821f097a02fc0a58ecf00c60444760808f0582040427084db09c63b6c76a8edf0396161c34a878f0f5e20c41b288d11c2a378413c8ecd264e3b2a22acedb1daa072c73a4317817e052c76782c91d8e038c4648ed71dbe13547698e071d9605246f093291d99052613e8eb48107052c76780831d9a01c619880708107020c26e802d07fe0a6a041c1111d82023c16084bd05923b1c03192b123ee0c5c76f9211241602fc0a58ecf020200640168ed505360d947848edb09c2135c7698ed70c7e0fb494584311bc2111422a814901050c5e080802d09ca137c76d8ed50f263c220a5c1111d820404016814b119a47dc18b84e509be17b476d431782960b2476381150226009c18b864706363b72401c199098e1d262be839b894e3b5218dc01104f609f47658e9b1bc10c5e46691f702223b040e48101005e00b47fe83171daa0a748aa8ec90afa416218bc14b1ffa044476081c905923b1c0898115119a200c8fb8101005a0a743608ec90e7a1d241b3839b0df6066418d83170c1e4ad27fec1111d8200bc46691f7020200b476d84a10bdb3b5478483670bd913267fe8edb0992438476a4ffd8aa23b4c7fe84c71da93ff6a5f85530df523360a588c902223b040e482c91d8e018c047811502260b040178021004e004495884bd01a6233476d8ffd098215447694ffd805e044c08a814b02223b040e4808f05820b24763806311924ac40138021002212f406988cd1db63b5c95380f71f0f3b2c777c2791bc1233626184cd1dae3b4c07e865f2a363e1c76548c98042009c00880d501c6034c26c8ed68297044476082c91d8e008401380111dbe052c06a80e301a63b5c26a84d709a63b4c76d8ed50b0e510c87d88cc82973b7c0888ec103920b247638063011e0b047f692b12422219c905814b1dde3b4c3268f011da2111484c88c89ddf044476085511db623342be85871ddd3fb6089811109a2133c76d91731da53bbe8b78ed4859338ec16449158cba199437d481b9dae03f407b90c48ed300b413542c9805a09a2160c769056a00b4134876905823b7c16490708687206c0a342c18ed20ad4080802d122a136427184e509be3b5c7698edb1daa0b0413883151be60d0c75f8d3f1037458c7514343805a1da415a82c104e204541a183411d9e53947f642c1922a138c76984df1daa0fb42728edb09b23b5c3b480b3020200bc00c8021004e18d43288edd08a210c440d87ab05820d94b948f0910c6046476042c1922a1af431a84df1daa139476d84e31da61da415a8101005a004414d8ec905823b3c1e28eef062a33968068ebe922b1da415a8021004e00b400880d3122a0a6c76482c11d9e09ac7fe8f0a922b009c15a80210ed200bc00c802d2e52147c13588638cb64f1a41ecf7d06fd1da615a802d1d8e0afc2f6c29d1d9116f6016829c8aab4fac6f084690bda130c07185551d961da476e84731da250ac2dd877310c616f23b4c0e30ed256dc762827d28aa3b1a3b4c4c301c64cc22aac4db1bc21554768933b1ead15562aa8de08b77073c0e581d11d7e3b04767855502b233922aac03b0bda245224cc05f0bda130c0718829107a12fc8b7857d016908be2a78edb1db217b476f822f1d920b0c04884c501c600c400d85bb08863e04222847b1da2378402f83e722de146c8e385551d7e50a40e791db28550f9e26284e71daa265425f869507ce12622ddcedf1d920b0c04880e3017e136c21c8ed50d2a16ec0428de08b7717b4262805f08d2346c94893511a5e344427a85bb0ed143ce26284cf09963b5c7698ed5013622b283fcecb05b60a1476e865120cb511c54c4fed85823b22003c1cd02c2001c7f688ab81c6033e0678078800f073403080e30002001c0018039027e3b143d1920128aa208c31a88ab1da6198c76f8f5d898a0b249084ee19d9e07440e18edb1d8603e476781cd1d7e0724760811103863b0c008807102f60f5c196821906ee170c8894e519da6111476c8e511ded3ace218920b10823bda745ced11da60f94260806501361114071801109ba3a2c76f8eb31d863b8403380f51d364a5494d82cf1d8e3b24767863f03864a7c74b4ee189ce121a759c4e70102121a745c4dd09ce00441688e9b0d961222277c8231da2584c7ae8ed2897f038c2738ed5132a12fc2774e6989c600441688e9b002e007c49d8edc9bdb024c26180e309c6020476180670022058ca6c8ecf05ba1d6c76580f51d36419400f8edc8eb7058c03181c505721d6a63fced50b7b45bc2be85bc93130b740408ec300ce004407a83d11d420f0c35c80d292ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c76f82db022a09c202dc02d00b60b6470b826880b7016c76e80e101c6428c75840e18c6a3b3c02d8edd0ca203840028ed31dbe0666267814981063afc04781c702370404160875e81c300147698edf099e020c75f81c7011e01841608101005e00b418a81cb1d96428c134957d0f0e1e3c0688ec90f56208c1b381990afa129c76a83ed086d016e0c880051da6020c0108027002219cc02d82db01c212f4260881b01a503860418005032219cc02d82db11923afc0e3808f00c20b0495891610392482202dd3f523ba199c37a811a800b05246f0800501063afc010802703aa3b1c18c8ecf00b6073c0e08edb1d86138477f822a80b7020c75f800503aa3b1c76683191d9e05246f080e100b618d418a8061058200bc00c8021004e004411082331d9622b41e88ed707860eec071873d0e265ca413e8edd0c92193c37d8edf02323b04047878c846705247774221859e08aa0eac1491bc2016c0028315005a195c92990951db9052602d843d0292020c017801903aa021405f91670a3e156a070c0831d7e03846f082951d9e0884119429580b600140418ebf06323b1c3318de2846703846f084bd0042009c008823301a60b746f142339e4603dc0ea8ed709863b6a0a4c0830465038625e805b000a0c54013802d0022038405e81491dba0a1413e8ecb252a3b1a0a4c6570c9e3b1c76f8279098a3b2c0a48ed681c300441348ec704fa09e476e8ecb0c9e43cc76f40b181063afc010802700220c5a02dc0831d7e0404017805b08860a6476b84791bc250a407080b1015248948f0837e81c300bc02d844305323b5c23c8de1010611dc76e8ebf0042009c00883051db6073c14a80d501c2034c1a6cecb059a44da182c2991dae016c00280831d7e00840138011060a3b2c18bd31101fa3b3c94a83191d8d0c16017805b08860a6476b84791edd0a66017805b088611140418ebf0042009c27380e305323b6c18b8de128520c1405881c1039a071c7618ecf1d823bfc7658f6908e63b44a158779108a13c4a838994860b00bc02d8083062e3784a1480e31d7e0b040809225052a4bcc8b084c51daa1ddc76f830528563b1c768827d14fe3b7218bc02f00b63b64221844501063afc080808108ea08847618ed1038217dc91287a3108a584c25f429981c600bc02d8443088a020c75f80610582073c26182951bc202041108ec31d5a3bda14ac02f00b6110c22280831d7e0b040808295244a47948b0800114c50a56041942880b7020c75f82c1020212f427084db09aa3b6c76a8ed7039e024c071805b23c9050e0b08ec280b73afc11094291bc100160418ebf0582040400284bd09c2136c26a8edb1daa3b5c0e7809301c61d7a002c01900b6001476b81432bd237820a1c1431d9600bc02d844304f23b1c32b8f568287001476b8021004e004414c80fd12fe378a002c02f00b6110c31a80831d7e0b0407183171db63b6422a8de1069a050ca1484691d961e848b082950eca1ddc7638079000a098222ac08103aa058c761434d8106050c8b094290eee0ff48be431781c600bc02d84430c6a147c0418ebf058204040e784c30ebe023c3df8ec11d8e045c48a405b81060c5c8b08777069a378402d8ec7052a3b2c851837f1dae50a41fed0a328560a147688f811db90dfe23b847128523b749398ed0860b020c01684c509863b7c76d8eeb060a541c1fe811a852b00b40088299059a0a5202dc34d1bc20c5c8b0877704f2016c76580a905310d3618b87a3108a1114040847908ea3b0c76b8ed11db217dc27784be80b7020c13e8edd08ee11cca14805b1dad0c5e0418ebf062e070476180811bc2050e0418ebf020250a40a1431781063afc08081468533020c75f806105820404017829905a20b3416782cb1dbe3b1c7678ec9039a02441a6921101c63b5c18b84771dba18ec85f876508f21e846f0942926a50c5e22186352a020b263cf90be8533020c75f82c1020200bc01080270022034c4568e9b01aa03e476b8de11d8605840e0813f23fa458404780010eee3b0403c811702321114235915d1db90a568798edf0cc609aa0e5c2cd039300b4871417b85820404016875f02970c541364115860a5492088c7b1100a1f4410f8319052a0b9c96840838106044476f82d1003202f476582db1d8e09e45418de08223052c04181111d82023c08a81130582072476582cb059a3b2476381cb02f61f046f0827d1dba0a643298ed285333b1c03184cf0f0e038c3d48ed682f7072c04181c91d960b34763806302223b041678ecf05963b241b3811306fe052c04782c11fda1e1c14c8ed30c7e1f047668de101be01cc761817b15ad0a6604181c91d960b34763806302960444760808f0582072c7f6878701c63b5c1678ecf05963b241b3811306fe1a8c068802f088645cc9b584771db63b7439f863b1925072e0888ec10106072476582cf1d9e0b2c7648367059a3b1c10f814b01a20b04080802f0f9a1eac14c81990d2a1d220e4c1c91d8e072c6f0802d022604541428edd1d9a0cd413686552b29072e04180bd00322a0a0e4c083017a006413c8e0704f6378476988b51db9052e04180d102223b040108027037e07247618ecf01023bfc16c8de122fa3b2a041c0270042004404180d301aa052c76782c91d8e018c0888ec1011e045408982c1005e0c6c76e81cb1da6) (ReplayFast.packedGroup 6 0x1476980831d7e0b0408080190042009c00881411d964b0c76b817b1d8607048568de11d3603d426e91f31daa056404991e482f702c406f8edb0042050476580831d7e045476380e105820014769863f20a63b3c013943707aa45620a0c0051da6045408cce071d8d02c608a8ec7000a3b4c0418ebf058202c408c8edf0c7e414c76782cf12ad02c606881151d8e037c76d80051da6020c75f8101014e038c8518ed71d9602c416882cb028e3b7c76487a10c7e074a08cc1151d8e020c75f82c102020b7416b8ecf1d92073418c92a4822b050476180811bc205ec31a80831d7e018408a82cd1d96428c16082d31d92024416c8ecf039a4844905805b1d82046408b80051da610d438c84590331050608a817b05a63b2404882c1059a3b2c85180831d7e018416c8ecf039a48449008101003247940a081591bc24144043417b822a0b3476590a301063afc16c8ecf039a0b4c764809102f5045606f8edb00b63b0408c811701063afc1608101005a038408a8edf10c6044413883150ebe07347f18ece822b04540028ed301063afc080802d033e378422987690c6a10d440f916104d20c54a809070833f016c7608119000a3b4c041802f00320084013802d04d209ac803864b1dba0e2c5468eca83331bec3258edc822b037c76d80e101063afc010802700223b5c9b484d71d86034c0e080f71bc2058406f8edb00b63b040028ed301063afc160810123ca2074049844d1daa3b442cb849e81c30084013801101aa038c06984d71dad037e01680df1d8e045416c90e301c1046ea75923481c3037c763811505b2020c75f81cf00b63b04160810101c21d7c0488f351d91038601680e0822b037c763802d022a046c8518ecb059a0386070863504d5046e767811b000a3b4c08080831d7e045469f87a31046480406f8ec7039e016c760811700c20b04016875f1d2e0034764843705a618d49e5827082370014769810101063afc08a8d3f0f46208c90080df1d8e073c03082c102361d7c74b87888237016c760811921463b2c166932d0c6a038208ac0df1d8e0c5404180050b62016c7608119005a55d413640df81063afc08a831901be3b3a08ac1151d960014769811b1dbe18fc0d380831d7e073c160810101c21efc3af40df83323b0c08a8ecb000a3b4c08d8edf0c7e069c2d8805b1d82020c75f82c102020064010802700220c5476683d128060f0c76496590122067c06a80e301be034c76b8de109f602120cfc1cf145647920ccc1151d960014769811b1dbe18fc0d380831d7e00440cf819901c20c5418c8f4f1d9d069e0418ebf02020b2c1678ec91d9e0c641648d3e833f016c0cf8ec083330014769811b1dbe18fc08a8ecb01063afc16090531d9e3b341e8918e8237045476580831d7e073c02d8ec10582040400882d1119204443af811b062a0c647618ecf07aa067c1dd411180b63b04017802d0122024c76481111da9046e08a8ecb05a223240418ebf039e0b0408091e50ebe0584ac18315063237844c48ece822b020c75f81cf0582040485182791bc20204761811b1dbe04540a4ce9323c9045601680911d920454852411b800a381c769411580b63b040418ebf02020d941ba8ecf063234fc40083988223137c14d81a7094d016e0028ed301063afc03082c1011e071c02d8ec703923b2c0a490a30c6a044476d84cd23ce1e3c0ac8823086a10dc22283e51da209e484c8de0822307240a481151dbe016c041819127ea00147698111098e130476a8ed70f224a0a088c1151dbe0664767874d004e07247658111004200440418191005e006408d8315078a5ca4a92411b811e020c75f81c703923b2c851811a833307240cc8eca8393045476f80831d7e023c0028ed305820084013801105a223240e480d31d3603e407e8de11d863b5c0b084c123cd072608a8edf01063afc0e3808f000a3b4c03082c1097a137c26c878f1daa3b5c41181ca8293045476f80831d7e071c04780051da601841608ecb214607243c788230292137c26c8ed51dae072e1f68df3085d05260418ebf0022045476f8ecb0222052402d8ec706323b3c4278edb004e008406990a3038e0b04047806103921e3c435802f1a6a1cf42e0857d0b0e0e6a0e4c0831d7e016c763814906323b3c7658111022a3b7c0028ed30042009c00884bd099a034c97b8eda82933b2c088805b1d8e001476981991d9e05246f38eee82933b2c851814883330444851805b1d8e020c75f88cb000a3b4c0108027002212f426080d31dae03dc7774111a146045476f805b1d8e020c75f81c7000a3b4c080802f01a20b7416b8ecf1d920c641b381111006052208ac05b1d8e00147698957022a0014769805b1d8e18fc0418ebf059640147644115800a3b4c02d8ec70c7e020c75f81010042009c00881150332035407190a301c2034c76b8ecb0632135c2698ecf1d9a3b6c76a83d125da231a0ccc0051da6016c763895701063afc02d8ec703323b3418c8ecf000a3b4c26781c70582023c030924110d2045431f80110445066600281991da504560028ed3099e016c763863f01063afc0e3808f0582040418a875f01c3001476980831d7e040401080270022035407180d31dae135c2698edb201a3b5202dc02d00b603848518e1b1d9503860c8805b01c200b40a5814881c300147698083005a)) (q (ReplayFast.packedGroup 6 0x3b7c26c8ed709ca3b6c2f880e3097a02440a58ed300ca13d47c58843056e1eec76581f7078e45620ccc0a91dba03d4735414b81523b740268edf1cd23b2c2d1819901523b740268edf1cd23b2c0a580bd288e47d20ccc0a91dba013476f8e691d96198c8fa414b809a3b7c7348ecb09c602a476e801f00ce004408dc0d305b647d2026c0a91dba007c0338005023618d431d86391d8e3b4ca2c8ec902963b5c07184c503323b140268227288e00cc05e83e307de0fdc0bd8ed11daa1114415419981523b7408d86391da618ec7638635033202f4721826a833302a476e811b0c6a18e4769814b1dae18ec76394591d92007c0408ec3002205ec22284751da23b642fb83e709b64a54735417b810a50144bb414b81ee380a08dc14b1dae046c76984cf01523b7489e8ed108960f9421888210eca05ec0cc8ec7037e03dc00f80670022381c76581a71d921f0475f83191d9e0b3c27d80d2837f03dc0548edd00ce004485f827b1d923b2c0d3c4fb253506660cc842902f6046c76984cf01523b740a58ed7227a3b4422583e50862208c07b8065003e0204761801128b23b2416181a720061e3c851909b1d95069e0548edd24ba47547364199823602a476e86a3003e019c002866f0332013411380330c4238d20ccc6a30152046c33780a91dba052c76b817b01ee007c008909b1cd905ee0a58ed701523b7408d8ed3227a3b442258ed9099e0f94218881f10ce03dc0408ec30112056413b8edb038a17bc2df873f1d9e3b34994855882973b6408d8ed301523b7422880e3099e020476189f912f5046e0548edd029602fc26a84db1dae3b5408d8ecb02f610ec8a282e91da250bc2bb845d19e505ee0a584d51dae046c0408ec309c23b6c2f884db0c122ee46d98d4f1b76090c309899529dd046e0a584d50235052e0548edd02963b2c13d82811d8e4334762414b81523b7400f83f901023b0c033801101ea4a6c74d92951d920b3c7638091043e1f04767806303c23afc0e1847906323b5c13080e30f7a3d7208dd673015302a476b81991d7e046c76f814b1da611ec3278f9327d600c42198ed529c23b6c7638ded1db1052e0a58ecb1cee02a476b80e301023b0c0cc8ebf1db213040e08163089e05ec00688de8237052c7658e7701523b5c07180811d86066475f81c100c2131408d8ed31db2058c756897a82f7058c227817a823702a476b84c50d46052c7658e7701c6020476181991d7e070423d8ecd034e3b1c0df80910126023c7648ed51d824fac31a87bf20a63b3c7718315023506fe23d81991d7e06fc76d84551db106fe0548ed701c613140cc8ebf00c2052c7658e7701023b0c0e0878f10d61a8c76681a71d8e17c463f814b1d9602a476b81991d7e0204761875b1db1069e0548ed70cae3a9c118822f07f64dd4136414b81023b0c75081a702963b7a0d3c0a91dae020476180111cd206f476986291da9052e9ab8ed101ea02047618ea1034e02148f5801d0296072c769414b81523b5c76c845b098a038c0408ec303323afc0e0842b0c520f94233814b0ab1069e9ab8ed101523b5c0408ec308f63b4c72886291db63a2c76a414b9daa13741fc40a99fd2052c3398deb1dbe066424180f723d6021400e8ea70151052e73b90a30ce637ac76f848303323afc0408ec301ee47ac13b8edb09a2070476991490036013ca6b8ed10c9a0f9476384370c6a052c6e2419983323b5c24180f7150d06660408ec3000a00440cc81c5038606fc76d8ecf1d8215442a98ed30c523b5426e8597094e444c1b9950883330204761801103323b2c07a8ea1034e06f40e48edf1db6137473041a781023b0c76a8629034e3b4a0e4c1991d96072423d893b07ee072e7538a8b1d8d072626181991d964d5c768819f01c63b4c22383e5103210ba0dec4df05a23a6a0d3ced501023b0c0cc8ecb01ea157a0ccc005002206647698ecd08f605f48c98157010e02fc2a6832d003a45720ccc1991da2013c2408ecd02fa021a0cfc0811d8617dc76c419987ca111c0408ec30982038c76c85f71d9a0204761800502fa48a4767842f0792207c3dd81f482f7070423341498982111c972414581023b0c26084e51db637cc2f88e32828308bc70c41198022138408c82cd022253ca08cc4e11d9615442a78ebf28520ff43b9879904da09ac18a82d9028a0734767411582c23a3a088d25d01f23b0c07e8ed7000f3b3418a8335065e3afc0038ece820300e440b8ec304fe03e476540df899e0af485180df1d92024408c80e19db2115c8fd91d51d9e0cd475f9429039a237a06fd459023102a60de8ec6814f50a475f801f21463b2c0718ed7002201bc07088ad1da6116405480a70202037c21a806b0c7a3b1a080c81f22c2051418a8e2081c33784851834c81bf004406a80e31dae007c8518ecb12fe3b7c45680d31da6134c06f83ed1da9037e22c940681630714a1f408381fa25fa02dcde100b6020c0f3405b8162004402d82d1254d02c60028029002e00ac04d801f1daa3b742638ed30c9e11dca8e408380d645f202dcde11d9609e483f8ec6800b00bc0028ed300b63b0404184bd099a131c76d8ed50b2e129a041c1411dbe045476380df1db6008401380831d86020482f8f86810702c40a08edf0222037c76d80e101063afc1608101038205220a0c0df1db602c4070805b1d82) (q (ReplayFast.packedGroup 6 0x33c6f04005806a3afc01d80d5017e01346f0805f1d9e07340328ecb01fa03e476b8ec302c20014763831904fa09d476e800f1d8900160328ecb000a3b3c01cc04d1bc2475c7628039007600d475f80f91d86058407e8ed7039a035402f957d1d923a5c3ba88aa80cb00140268de104fe09e40328ec5044e3b1a032c03b017a01346f0827904d23b1a002cecf00ca3b1c00280931daa024476487d30075001601a8ebf039a00ec06a80bd009a378402f882924221ed4905807900e200147658ed1050a09fc76e8ec52a32511c7698635029101e601a8ebf039a00ec0268de11dae0c9407e8ec31d960f244ff4005809a378401d80b9016e00140388ecb1d9a0cac19b8a99044e3a42038c03b009a378407c808280cb0c5401a8ebf1d9e073401d80d5017e01346f0805f00ca09d413e82791d8a3b7476580fd1dae003e0048829242247f43b987bd0006003ca15807904c23b44229863526763b4a004c03b01fa3b5c01a8ebf01aa01346f0809100123b2409f8ef322c23b443bb942a80cb01346f09429006b00ec0268de100ca03e4761803502da3b6201ac0811d8e01c405480350076019407c8ec301aa01346f0805f1d9a0cc476781c3058a20a404880a71d9102a601d8d3300c9029e0408ec7009a378413a8ec504fa3b7401d806501f23b0c07e8ed701aa02f40088ef31da250ac36587791dbe21148798ff51db1020671d807180ca00ec0268de101023b1c088871900e1020601d806501f23b0c0408ed30aa23b6c0e280fd1dae130c76c85f7009a37842349073006a035402f80a7016210f45fb89e7015102c661684290153096c41440a78076019407c8ec301fa3b5c0408ed31db2154476d803501aa01346f0805f0c6a155476a825d0161020601a91f10076019407e8ed7009a378422984c11e0210d476f863d20d101c601a91f10076019407e8ed7017a01346f081110c6a543c2a68ed31a664a1a01aced9007601346f08065006a3b1c08887190ee603e476180fd1dae035405c80b7000a11a40b6810128563b1476891d7044e0cfc748403590aa1dcc01d806501f23b0c07e8ed701aa01346f0827d04ea3b747628ecd1db211a40b685f7102e50ac2bc80351da2148c7798ec925be0afc76984c1103a01c47704065809a3784765917d000a00440328e3b02ad01960a88ecb007602f402690b480770194763804d1bc209e401d40658076428c0268de100be029c15a82db05a60b6476f8ec91d9e02440548ed7098a0194769845304fe3b141138897010218d435886af0e7e1a5476d8ed5281e2f7c23f8ed0810301346f0803b2146029c15a82db1dbe0b4c76480a91dae0194769827f1d8a131404880e11d99019603280a91dae029c1698ec905b63b7c068803b214601346f080df1f02195c76893eb01023b5206fc0a705b600ec054964880cb01346f0803b014e0ad41698ec901523b5c04882851dba019476980e301bd01960268de10cae019408c8eda81bf0134054842b090d02a605382db1dbe00ec0268de1015209fc76282851dba3b3423b847d1da63b64768890701bd02a601d804d1bc23d5c01d80a91da6195c9a283fb022a47549ba82311d9904560268a991bc1038e0268de104fe3b14113940e815301346f080a9014e0b6c76f803b04fe3b1406f8ecc8153029c16d8edf0076098c0268de104fe3b14766940f1da2241c76c40a780d600ec851804d1bc2017c00880a71dae480c76a809301523b4c26383ed050a09fc6f58ec51d9a3b7ca2391fb14160cd415e86351d9e3afc0e692128153029c76b806b00221354069802b003e3b7432b84772689029e01d804d1bc23d5c01d804d1bc200440538ed3098202a431a86510caa192c76f82bd04fe3b14766889723f6282c19a86b11d9e0cac75f873f0df6073476d90091daa13742c9872e815300ec02690651bc1029e32b81410cae004427194f2807700ec7654083800e3b0a040c4cb08be2502032c4731da23b64222804d1bc216ec24c403b80761b4476e403b807618d4032403b809a378401d806b226d00ee00f804d1bc20014008803b04fa0a0c0328ec71d8a3b3494a82cd23ae089c19b833523f612f419580a71d223b4423280811da64d9408a912081033b447678edf09c2136c26a843b1db61d5c4ca891c8077007c00882d101a600ec032c04d1bc209f41418ec728aa3b1201dc011003e020c76b804d1bc2137c76a84e31da64a2c411877909ca3b6c23580e305a20194763866100763ccc03c8ebf1d9a51140a1403b809a37840028003007600e47688ec523ae089c7488315067e3392032c04d04fa3782026c01100ce02a476e801f009a3b7c032808102363b2c16886b501a5046e040804d1dbe02a476e801f00ce00440a28ed709b2046a0a2c08100ca18d40a58ed3009a3b7c0548edd003e019c00884c108a2066416d80d309be051476a884107da4a7a040c06501523b7407a8ecb01ee3b5c0a58ed308a2130431a819f13f238ca032c0a91dba007c0328ec7010202f405f831a8103052c76980a91dba0194763863d009a3b7c00f80811d86019c00881991d96020c16881bd1dae034c76a84c108a213941f68eb31db5066676380a9152901960268edf01523b7400f80811d86019c00882db29ee51646cd944720063b2400d8ec50332034c8f9808502b211140408ec3009a) (ReplayFast.packedGroup 6 0x1bdc33445f1848a55642f6c6792da5177633b86112a8917262d8912c8b7f1c541f78479088516f628993c12c0211ac1f7853e8b7720dc63245b38e0219f4392455f8712157a2d1c86f101607b48d98b250bf514d629a83cc8b3b0e0c17d87ed101622c4921458787060bec18787df0fd21f843f588bb1016490a2bcc5cb0c0d15de2e789a48abf0f3492a92468aab1a0c3438ca28aa701b424689b08a9f03dc3ce42bf8ea64d2c15f94708a4b07a49d94521879a202c40687e111664e7223fc47f278113d61c1836c89e3443ca1e44ef85ee02a2270c2f723dd1376633856518d5136e8f9848a899f3eb47d482791c4d0a8e15193aa83cf0e0c17d81e71dc9132e3fa87b925d11326643814519b1131e2eb90a70e2a1d4c0ee814a897f07c4aae44bd8de6157224fca672afd12661c4889a892b2874518448383e2553a23fd2e90b8657da23ec6f30df256ca23cc5df284111de37b86f30cd20cec3a84473872a2272235c12d026a00ca1b9d731230d0afe07d82be828b07b41b9410d821a0512233c5ab2d7511963419614843b08747ff43ed805a0fb2053c5e5014d02ce38c80b288bb03d47154459812a4a5a22ac2cf1f09114638c93ae83ff0d440ff444b8e2a4cf221ac08d1dcd076e28995e28353076c0d444338b525e7a218c737144d10668df8c0c87fb139466343f98b4e47021fbc7372b5d0fb600c859c87cf169cbb941a58bba06921f2c3032d690f8e0c1886487b7165c8aa439b8de243aa02dc05b14de115c22784491d3d016e02d839b08c6116c754439ba1ba11a474e405b80b6437a1ccc137025e3e621c5c2d904dd0666a76819923950dfe2d684110aca4f4a09fc565027d0dd633a8d28827f142c46193e110c204fc2c54373a15249540fb434d8bae42acb09939a866f16c4a82432d8e1e554c195c177259d0c9638785d7214e4b7474a94da86371fbc18f43178c22186c20c43098d664a32146c67d04be0a320a4c82302910c1635183a085bb499cb4091a685b7099411c42d3823a2e1a164c719087a5662162c5af2d490b0621e87190a26155a15fc4d9001d0aeeb2c9531056b1b2430242a983224ba2151d2552151016e02d90f485331c642ae429588f2135407b8067059a54fc0bd8e2b002e1c6477f936927f6156a13bc6052282181a07cc0f9043109c6185934884db157408688d884c7068cb4f41a7834e1d4a0bbc513278214fc02c8423005e0fd41f785570aba078c0bb81571c6e539a12ec70324a108ce2eb9662845f1f14145422b848a087a113c88712b9088e61887f11b35087e454873b10fa1fa410f4221849221e43f0821facaa18b20fac38922d24eac44d88bb0bd607d20fbc573275507d640890a883cf3e3c46988db0fc21fd4408923d215249b494041e18b5656fa0eac5ab2b75074e00e8668839f460c1ee41cda2a60d6a04bc1d3039a0b740f2874d036e025c1e281a30c2a431a07fc4110395025e0f2874d036e073c0dd810f073a3e5c0e981cd012e139416e934706521b0407f9232839f073c0e9c1d300d201b474286c32b09074e3a684e5220103fe7cc804b0d8a1b1c07f41cf8e9a0b740f281b70782068c8638615039b518c8a841cb85ee0c220e4d4530bc24e4a0dfc6bd0e9d06f633a87012435069e1ed83d920be1d420cfc0592bce10920ccc2d9262d05866a98726829b0d44924414ba5ce1d4a0a2c17724d617840ab414398ba07b4624414187060e54654413f895249d2028c1b700a206d208dc8a70dc218aa08cc6831a4d04562e4901c822309140678312820315949c040fd81fa040471882751fb9040613f82731c5d03f67e68e2d04f23f22073c5250c59038e0f291ca81c3091417b921a81bf053418095a68163029ca438d94814f02c40539290819f529c31740b38c4210fc33340a7814e02c637f8daf0dfe369436f8683015309148f740a78d661c046cb87010e06308c2e693350772291452386fd01d9020eb1596328013002478d8f0705463c5a040c1df222501e6180939480e33a340388f3b02d6384a038c16502be37f2032ceb91d7a1cfc74c405b94de117c755404daa9a283a01dc29306d500e63418db8806b1cdc24a401d8dee1bbc1a3401183e2440a007c2dd287100260049085054e407a004c2a9054a403a003c1dd2711001696a801d2c41000e001803b017e02f405b80051d8e0ae4163831b01cd00160028ec3000602cc01d80b7009a378400880091d9e0aec8408ecb1dae001c01c4009800602cc0044005807603e4765800305763b3c15c8ec71ce63c2a001c005000600ec05f80bd016e004407e90f31dae3b7c0078ec7063641a2002c003000a3b1c0268f86800b00ec0268de1000a3b140078ed701fa09fc765400f801e3b4c0268de10986131476d8edf0cc60462007c04d0982133c2668ed71dbe016c76d4005844e00ec05e804d1bc209ac0028ecb050a3b74a8c86510a423b4a002c03b017a004407e90f31dae3b7c26086631da5000e00280031d8e002670b80351d7e00ec06a80bd009a378413791d91d8a09fc1418ecb1dba03f407c86571dae3b0c8568ed28007001401a8ebf007603540268de100be09e413a8ecb1d8a3b3407e80f907a23b5c7618161038200244148773001e000c8f24009806a3afc01d80f91d8607040268de102c202440478e0f0011003e01d80d5009a)))) (q (q (ReplayFast.packedGroup 6 0x27e01b81bd019202e400a8023013e257c417824d05e20904173806b00d23ddc7a883191fdd062e39b94bc804b13fc012409f809a01b4033835b0d1e463424684ff03e101c6036806927b901361df804d00e2027c48988fb2686562c20089051215027e1d0809f126a062c038852100da01ac03480670ab21cb414a85b103d204740f884830aba294c1cd8a1112c2169438182f5293a3adc3f3867310e6123427385fc831701c41df8a2d013f04cc14a4071809a14841df81bd00d2019c038811d060a062c0f8893500da01ac0348913013e154c2d883c30dfe1c0c380891711d2242c1a289970e9a57421e1c5ab0e4e22bc88783c3122e294c47f873726ed154e2d5806d00d21da42b088e90a36441447f88b10e6e21d2182c11d06090f0e035806911363b941c0862e860b01b40358069052a244ca118e850b9a16c448b830512160f0c2a98def07020e3431745538ce6154a317c34511d10f0e036806b12e243021d0c06900ce0e82038c3bf009a01b4035806900ce508c0388913031a082449a81f1090616ac2ae8a530736292c4be87372f0101c6a1185b100da01a4742852300ce282449a85cd00e20e86104818c80e301b40358021002a04e448b8f591e9a0c14485863f0c7a0e82026c06900ce008400a8159009a148c3b9404d82b201a40338021002a1dccab783bf037a031c0348067078628b454b804d00e2553408e81ab070e269c397862f15011cbe0358069068a0e6c1c083cd101a29d4ab28f04878701a4033872f009a0324063806b00d21dd418a83c30eca333c7c647658192031c3ba8315078601a40338071035607a40de806d00d6556c3798a810eca059474383191cb11dd6063806900ce01c40d5811d03d206f4036877513020e1c4a98a81097b1be425e4775932e5934498472f82b201a4033872e8ee704e4038476980da01ac034839b27991d9603488091f120e344d6472d80d2019c0c645218e5a01a403685210e3a556a290c52111ee01a403380712a9614860de83bf0e5a1d940f4806900d60d141c089f300ce1da40c5811d0412276c29047698e5a01b4b00476580d2019c3b2472d80d2019c3968765831a013447b472d806e257c0de80c7017201a403381e90e5a23dc10c8071023a1d94a4e87e110160f3419e838d13ed1d96034806711ee1cbeaa580708e5b00dc4af81e900d2019c0c5811d077e27cc38181bd00d6019c17a8eb71246548a1dfc06b00d20efc1cd8997208e451c49843bf837a0324063916b077e451c1e1872d0d121cbc1c695f28e5f00dc03593f113e11cb6b1883bf8d1e45aa0dec9b1077e270c34592ef037a01ac03388bc877f06f4036806b077e4bbcab390251fe218fc816455380da019c2b2848d09fe24d21dfc55300d206f403583bf07020d143968958877f1a8c0de806d00d601a43978959068a0e6c3b283bf0e9a4f321dfc553077e273a3b2c6351286154a397c5530e5b06f4035899904be1b2c977952e8aa726c44e581bd0d1e289439641bd8e5e26c40f8918d1396154c4e7875b037a270a397c9b10aa6273c3ad89c30e5e272c0dec9bd06b6559c9b081bd05ee26123adc68b2a791d2613f8e64860b01b403595852ba219cc18245538e9226c449a95531396154c4d985ad09ce1bfc3ad89b50aca1d923adc6ff0eb61d96876917a8eb715cc47845539362554c4e586ff00da019c2a984870ce610044de9433138d1d264d89553139601b403384ff0aa6121c3458401137a37c44e1472f936213fc033868f0aa5199602c97a4842308441f0445588aa37243428d2a88ab19fc33c8d2485d31bdc37986f90cda42cc8ee429580ce01a40c542699a4651445c241c998ae1a04636417bac3a0c3c37286eb27bd05e607982e90a8d04b61dc85e081bf0724a2993588187537c9f4841481371cbc06f80f70136012c042409b8e5e037c07b84410cca198c096817b219a11540bc829504d200a400b80950186026a134c72f08aa110406f874901ee019c134875784ce50e4a0542698e5e037c07b8085003611540bc874924fa19942ad851f0c7255f413480cd05b20ddc88992148e93037c07b86478c06367222ac72f01be03dc22a855108bb181c97d44558e5e0622166cdb50526320a06fc4410cc605ec03386d701ea0b3422e808502a2005c02580df286e062206fc6650cc605ec36b845d00ce03d422082cd010a005c06980df009653b40a8940b08aa062204dc06702f245949e487490132026c00f8009128e24f4492892d081e191a3a4c03301a6147c0ec855a8e5f20cc0c28183037511d6ac38ba0884b06cc06d9112825b013c23a83ef025a021c0c18dfe825b11d41f7817b0e5e117482b874908ea1cbc22e804f02f6433403383ef084a199433185131bfe04b48e380331e7e026404a801f001242344a3474988ea4262397c04f08ea02141f78475009e019c05b80bf1b4e110c132865d0d851bbe04680931dd91ac626282bd0d611b8638e855d1d0a1be4361d37522191b0623585428cc325a428e95c48ca318340ec860488f71ccc39c8c9882bb0574743417b88f63a9c32b803102f602f4135464fa29e0c1a326ccf51a72103c6ab4649a20a4444aed4647a1e2425c34a90e48c77013c21346398a36156a199cda7066518be37986f900da1572314c3130c2b493414740e785ce090c07345f78de6) (q (ReplayFast.packedGroup 6 0x4410381e902be24d402b891311f6245c381977714b1015e02e8023002207a40af8935004a015c38191310ae622e4439806d14b216c49cc97752386293a036c025146a0e8c1284057804a081c0f48a2d152e16ac2b383a30e2a294c02b8753149645342d881912895017601180250022081c0f4815f126a01740368a2d0b56159c03993991496096c9ed4073926a16c42fd886f0fc25bbc4a4406d82be24d400881e9004a081c011805d226215cc45c887300da1c1c0f489350b622964039406d82be24d400881e9004a081c011805d0ae644c445c887327b622c4425806d00d24e6450885ab01921424b62405d8e0e244c47d8a590b6216d49cc88fe80470094008820703d2057c49a80b90046017447d891721da01c637f8a5880bb008c05c801103d2057c49a857300ba28d40fb88b910e601c4039c8e30bf501c602e8011017228d404f807112c101760af8935004602e400881e900da01a402e80e90dfe29642d885b5013e05744b2406b804a01b4035806900e503a649a85ab0ae607a44c0809f0bf604949d2409f804a01b403580690b6201ce3b4871d279a0f4c744405d82be24d42d580230ae602e400881e90e06441452c88b1116e22bc45c884b0f921fac4398601098601c44d6873905f6065c04f805d00e5027e09e81d128e9017647084e7088a01b4033805d0a163c6447c8767023e048c2008489013e0fac30d831709da47b2039c8e1098616c4036806900ba293c2e0851b10ce1584958871900e603a41468a8880e3057c49a85b100da01a42da8071072a26440aec51b019307c42b0407182be24d42da85b10192031c05c8315078a008c2b9801100da01ac0338d890d4601c44c8939721fa06acae8899f04be17e41c28e5a80e3057c49a80230ae616d488288af0fd616c406480c701720c541e287030022019c17d832100e205740d590fd272e06f2038c011062a520c0124023804a0044103802307ae28b44898021002a04e4977812500e1008e05c8025002201ac034806704fa25f41a283d5004509f64d38a970192031c0358067062a0e541e290611d0e097c13e8a850d1642f205cc01102be24d405c8a2d05ca015e0128207122616ac2b381e90e2a294c525805707aa0a543a942e58172057c49a8a2d0b56009400882071226159c0f483d30e2a294c3a98a4b052b16c42fd825b90de212cbc240b9804a004410381e902be02e41e9825b126a15942d580c700da019c01080150e2a294c3a991130b6229642fd86dd10de21c49d2884b1166047429987290372100433992d50911096e49a88fb131a15cc39c8a5304a2284443985a51185094638a8a530ea628442d893d88173009410381e9126a549c05c88fb12c215cc88288b910e61c545298a110b4a17ec2d8875307aa015a05cc9350aca16ac01281e900d6019c0f892ef177620b41ea87290ea629ec45c4011804a057c00881f10afe057c00880c7017200845299113259106f6036806b13f60e5452287192229065e17d825b07260c7a038c06b00ce01c40cb8df904e637ea0cbc27504fe3d2a0afc025028f083c91f407180d6019c7a08df704f23d0a02bc06b00ce008e00a802304aa2eea026cf4b1bf609d47a1403f80d63ce47a94025a5de009402680c900ce00fc72683bf00ae3a0a01fc03f009a032413c855300af5114038403f804a057c064806b2ad23fec8c783bf20b900960af80c900e24bbc8c780250aa609e413f955e804b032403892ef231e01ac0348067004a384470682731c150096064807125de16cc8c781b10356015c0af81bd00da01ac033805d004a395c72f8e251bd2557c17582e5011e071c01f877b1052130414a86031ff10096064802500e24bbc2d9918f03560134033825104e638a40a3831506324b8c73d41478212071c033806d1cfe00dc0a383430f363a043d581970afa575a128c0c9004a01c497785b3231e01340d5805704a20f0c0de806d00ce391c71f8e2305d60b9404781c702121a3c1b083150ebe13342608e4f0c06392a2d9c15f019201a40338f390bfa463c2d982732ae117f60b5816504ea3cda2d9c06900ce55b2038c057247e094202bc3c302be00940de80c7017201ac0338935043207b42d9807100ae1b4407e45b3837a057c49a81ed018e009405c821900d2019c71c8e052ad2015c13a8fd68aa7057c035855302ca406c13a905c8aa701ac0348f7704ea3dfa128c1bd105e0b9c05c80c905e2057c01b806900ce0054011825113d6090c71f8f7702ca406a1e1c023002a01ac03380b901920bc41e145218e561bc42a04057804a013401080572ad60d8a0afc0c9017201ac033801500460bc40af83c384a21e0a0afc15f004a1a3c47b43a1832213d2193c38110250c16260842e852b01b403580671cce133472f415f804a0d8c026409f93ee1a2c544407180d2019c5018e0902be37d2012c04d013e0d5418283c3052a027c0369601004a027c026835500e229d41d0830480e30c1404f806d0e020c9cb0080710a36287c51f87370907169c9284327860a0c9c1d04305860a013404f835514d6521c54243c38cfa19e453a43bf80d6019c13f82731cc90e8604f804d00224d841aa8611048a18b4440887d0fd222dcaac85b3134d0c9e5a88294860b0a5403680670d161d6c1938010852b013404f8355049b27cc01b948713d5) (ReplayFast.packedGroup 6 0x840dc442fa7ae15042a385190a2e108c2178055004112fe7cb85e1222512e663183eb114911ae28993c10a7e04dc8b8826c886721d42d1442f8cca108a209cbd52cce2d6a206c191070214d2203cd190b4a343a202d1ad0025100e19e801287d709245c442fda35604cc10486070b2a06d210bc5d300d6085c17e416f87465cc42ed829480d70bbc03540df8896037a035c1bd05fa05ba009c0131a0201aca98867307d609140129049043d0fae0b9806b80263404a438d06802701ac06d8012802300443ab43c380221b8215fc011057d0efe00886c2873f00443604399802219821c9c0110b790e16008846a86670044199437f80220e621bac0111f310da600892d8839f00440e740df8022037a007c011001d0d9e00889c08687004480343198022589a18bc0112c810c16008945285ff0044a3d42fd80224e4a0fcc01103f10bae008892e85cb00441cf42c58022311a076c01101d90aee0088da6852b004430f428d80224d1a13ec0112e51096e00896e684a3004494d424d80223bfa10dc011271d07c6008937083a3004498841bd8022460a069c01101a5069e00884f88067004401941a5802244220cbc38126b106065fb89ed1a3101ae03581738b9a0aea035c8e7002601aca4f8173121206045808af32c362bf20c0c15d0302344c092850b004a019c9ef418182ba1d620b9c0110b8e1d2c0d280ec80d734940b9875900d505ce2d3811f1a1901a6008870b0b9a01a20b2c41115e505862d8863882bf0044274415d8b4e16bc677413fa2f2220209ec2f714e62e12009c01302733f84b0990aa8247004438b8753077203b208fc0112956171c28d8715022a03b2074c51b266a045495040cb8d6659a2064c5af08220dfc36d86dd12c618aa063c2c5269d030eaac94a724cd027e104860c812f3cf4631407387022812038c5652eb501b69c28d1680d7239c57d40138022004c385809f00d633dc67789d718ae33b4679806d018e2fc2036c0110b4e142c4eb806d19ea1acca7686892396465ca9d83ad07564dc41ab8cf1215e2bca036c2f70c260094038870900da1a8c8ce8381012d01ae009809f00d633f462c8d011a0a16a430980c30d1a537494686730d1216c43518d03081a1b7403940c397e6030c33c95d8818f0d4c1d481a680e31864038409f813e33bc62b8ced19e6169c01288a7230a556204fc01300d633f46808d05013e030e8c88d02813f316464e84930b520094061910b15ea027c2e68cff03da22a446095a12566223c42c83670865030e62c8c9d004a2fcc45387ef12d5027e08f965880e30bec384889926822234bce406b802601c4035809f2322343a04fc06b1a2210442d78679179101ae20885af017201ac8c88d2880e33434285807129da16c48968d2280e3343428585af1a42348c30c80710b925962038c493004a53ea009c071002633b204bc613004a22643fb806d0d2a4c1a036c02511322234af2829316f9004e67785a719e6315c67c80130d66472c1c08cf700da1b7ca288b7c80db1a0c036401399f2142c2d38cf313aa274c0128cf50c2219d43808cf72c122f2446188c1298601b404f8047080e218444182ff05fa1a8c00985910c82208c751407380223414309849313b2277c4ee85a90d461ae4061841509461014209888d112221ec443883927de1904321821b00e6143c00980df104602ec177842f060a133425c809d04e6082c30f8097216101ce2d48025018e1032038c02500e2343467e8d13024216bc45388b3109a34445e486751a1e2424685856502c101c603885a9019201cc68284930c264eb41498b7e80e7032ca7685b10a1616a401280e9092601cc2c5885f111e52445c440e9a9da16c42d480251a5a04fc4848d1a8197142c01280cb01d234b46958613092616a49d6960528be0da431b9128823f1a8cb0240e9804a01cc1ba40cb8a1610442d480250196124c309840329be030c2d8887710fa1a8c3a7885911121bf4baf869f06d2211a065c0252c8e34a2061c493018503262d48071004a3404692850b1a46124ca2f912d0b6253b469087010c324bacad0407198be318c62d8c59082216bc630849327c201c4b0240c7913216c417d94dd17e502e6beb84110926100cbd980c2813f184c012806d22521a8c1b48ddc80e7184c249850b082216bca2e8bc928be48ac39092ea80e31a8c9488f3c80d70094035406d804a04049488cf080d722a443e97d721ed01a615f9290804b1cd439980251a5d019e68381731a49015e1248afa804b015cbab802480bb00442e394ab057e171c3a740578e6e1cd4688403f8bae4b7201bc5d70ab5009639c873518c100869d081ba802b09942794011802200dc02b89e100ae00fc0358015004a0044a3f80212ad604e4967835325de01a403391c52aaa29ac09282451bee3cdc0b28f4680af00fc00892cf0c6a554c02e403f80d60054012801128fe0084ab5813900ae01a4033803f1e72083c70e406b80220094a3f955311ed017601b802500220d4ca95405783020046008824c804704947b240118022057c25f401182be24d4012801103d2008c02b805d26c20e8cbba896112fa16c452c8701239625d202ec02503d224d406580c700ba16c42f181a32c6e25844be8071130101760f48935273201ac4b0897d1302259437f85b514b1015e02e8023004a))) (q (ReplayFast.packedGroup 6 0x1274b10425b84ca3bd20f9c43d0e36007c339851326864f0414c965d083a106c097837f02aa0aec12d82eb03e509de2d5875884971ccc39a8dce83cf1cd464441e3887a58020a2d6ef1709050e68685a919e504a601284cc81af056c094405180462ff463180131a620e54383802500a2347406b85351a2614cc23588c081af34940128d070b560faca59405181ae008c0098d2500a205140a182fd06bd05166988c6317fa0e5415484b88287008c6838c631a2605140338142828b008c0098d311a4a318c06b820f17fa0e5408e81b5032212e20a1c5a70a161d1c91e40d78046035c68e80131a62329c6318bfd08d60e5438380250a6a23043a28d130fe616c41d0939681af008c0098d31194e318c5fe82fb1a4a0e54383802501ae025c0a08d0705fa2c041f5851681af008c0098d3117fa318c1ca83bd01ae0bf41ae90ba81af008c6838bfd1a4a035c0a0c5af19f1035e01283eb27c5025e95985250e8901b62e1863880a3083c90b93b727e607940ee9511036e014496a40238026008c036809701ae05040a1857304961014b8586130ae600942568aa0828731742328d1682832fdc2b9855281af035c68f4097812e050c9d588b1004a2fdc5f885ad10e9025e0098d27012e2ffa036c02300da05040a28f3d08ca58d20a2c02300da05040a1c14308ca445c2d88395275622bc88788b10fea345ca268d0d141a4e5a0a1c41318bd05060098d27184e025a036c023002600945ff8bf320162fdc9d585ab249d008e011806d05fa03fe1af84ec80db008c03680ff02820e54381820f2c9e18342d885052352234c3fa87b92591050662f904f16b503fe0098c651a4e34243418cfb048a03fa036c01317fe2fe42328bd48047004c0a081e3004601b40a181e7028a32848d68adf0ae607dc88b88af0b6a14cc64f4145828a46b49e0811d04ee2be424f85ef070d09dea358163070d051617d910505460adca3a88b102b605143f08696849746b457d41e783c6050c17d80130282008c03687030a264f049a1811d03ce09da0a1c0130282078c011806d1892092c62e91ad1596050c2b9941484971c0c28993c12686047413b82f503cf0c3c2d887710fbd01b6009806d1951035e2b99712812f599c5c5406d98ca4f0408e85868047078c009814109e6025c01184651a02328c68b806d028a0ada011c097002605040f184f30e06079c06b8c9d00462b7c10486070b8616c4656874481af179417d836b0afe056410486070b623e3caa480d7093e594c072824b025115fe57a8b7f0492599c28bcf9102c61f8a1b5c57f0412181c2d886831bdd0ade17d9105222e19241519475116222ec26887f510220dac9409261056e145a2bfc2fb004a15fc2b68545102a19cc33a8afd099a16bc579457f85f61c0c012910511621fd4940819125d205749bb41e78e063404651802315f60824012857f0c0e16c40f3458b8b5e33ca2bfc5a710ea167204bc0130282078c2798c590afe025c62e91050b5622c401288748aff15fc2b68acb0412181c2d885c302ba23122bfc703004a4ddc2d78c5689e71c0c009802518ca349c68484f3184e347c2d5937689e71c0c0118b030412009427992ad1a2913ce381850b0b4e0974a5986271205008e2b6802283c7004c5ff8bf917aa2f8c0f184f317ee05142a9d1ad156d13ce5ff8bd503c62f8c28993c1023a14fc13b85b1093d078e37f8be30aa613cc10492ad03c513ce5f984f300462ada0f1c2f717e61bfc0128bf503c6142cadc877d2965154e80581f517ed14ce1ca910f0fe622742d8853306d914d62da8f9e8a6706447ea451781ca46d2287c1bb1066063a27cc209036913ce5f9856d156d13b610795b4899b1c1c43a87450fda234c2d8831f06421d0c12c813b0d46193a0f1cbf30b4e2fd20a0c1e302822f8a134c209037606d441981a9030d05060f181411891078e2dd8383106e2ffa009c01300ae1c2c1954195a89e0a820c0c30103c6077c41e834e80af015c0ca8269030110be30987f70ff221ec3ec888f0c624de4257869e84d3015c0ca8268880b04cc217440381f60a32134d48718be100c68b8b8505ee00946918cf3052616b4934826903220e048e58d210e02568430c8491092644a4bcc8d0c80af015c009833d01b5015e02b81819a4a100c68e83eb18c6009423594b280af100c06d840503022b2c5508afb00ae48dcb3a87df15fa1fcc8e58381260e0a4c57f44c78cfa3482203c3810e2a4e0a0c0c4030302004c26680db080e11de68e846b8b5a33e2206c2932bc9101e012840d080e599c25685730c26346a203c40d0a260924b0596751e0a19cc44693c10a2611ac0978137080e131c7f0966908ee124435184151a51101e276840708ef1acc23b836889db2fdc2d28bf4881b1c545b58b8316b607b42d2840d1701133620181811a2e16b4679440d8bae429c20687528957184c256446ba93212ac4f141818806060418a801302b21c5423541818026056401284ed099a4f04289811d0e7621d43f488b109e615ccb0f81810d2d13ce012912b171113b600984ed004a1c5428984f9225613ca27cc02522562daa279c02508662e0a276c02519462fe468b8717086513a643b88892bc90afe15f874e899b3494afd8d1689874f5c2a085190041130617b923089370ea424d8304837f1c542ef81be8043) (q (ReplayFast.packedGroup 6 0x146cbc185d50bb2235c14c863b037a03cc1ef84508403054c20f843d2cd5054e0a993c8802b188c00a4153a4324f2416080070612054c27f847127ae44e4289829882a7007c20d841d057610f412981531d0900561328015224e08e20fcc3a7074a01920f1c683167505761dc83b700c900ce28a86fa800f00cc003871f02b907860c38331031d064e20e8193091d072620e848f0096151a0c9c04b0a85057600f8673087a078c2898363053259740aa815d0d6a1adc06980652f0603cc359923f0aa50576289965d087a0a6433985910b0d019627d850301a500ce0038065006501fe6b5937680f71a0c6c340658e36007c339843d02a201fcaee89691d0a146c00885891dea48b413281d9073201f40988ca48067001c339807b02ba001c21e80330df20cfc14c4033800e10f40ae803300ca1c6c33981930cce072438d871f06c60d24863851b10c507262a58862832700cc00f815d04ce064c339865b0dae001c0a98621087a019438d871f06c60d240f28e9b08b212240e496690766540c96280208393036c8264193800e057413380330e361c7c00f850301a605540f2819282bb00cc339871b000e1c7c00f843d0cde3bd439886b30d6e127406985030a62054e21e801f0ce6054cb0883748137006496284da8067001c339803300f713ec35a91590dad00ce003843d0e36026c019806d8df20cfc2b040338136099400380330cb6099c21e801f0ce615640aa83bf00da034a019c09b04ca099c003843d2ae61c6c00f8673016638d401986f502ba29b4069850300f61b5c2448e5508b22e540dd409b800e10f433995c31de901b6281961080cb001c02bc4ff003e19cc21e848d090a584431d92c50062114428e83c3067e0da2027c01f0ce607c406992930dad007637a837f0a81001e0038513009e1c6c02b86a30d66046446e85b1003a198c1008560803b001c02b86a3009e1acc08c88dd0b621c7c9d883631b120e04289801f0ce6114400e857680af001c38f8057060e4ec202bc0070e3e0d8c02b8065067e0c1c93e40658e3e0d8c0038307000e015c289871b122a155a02bc71b0ce617dc1a581530735001e38f800702321a1c02b4007809e001c03685b11136155424c80db09e607242d7916880231bd42a48666800f53b408c873300da013c00880070d460c042aa86ff1b120e2427981e10d06320a003c0110d4653b4036804f000e198ca63851b00ca10141f586871a2a0fdc69340658aaa36241c480db09e645a42d385ab18f5001e00886b70d6a1a8ca76806d009e1c6c38f801f0ce601941a5834f06c60e046c4840507d616acb16811d03f218e44d081870a3e20cc003842480cb12b424f4011842619cc059801f026a0544b1285590136019419794f5002209348c44065826a007c10981510ce602cc2ac809b2c4a099ca76806d009e01940fc818680cb04748cc8065080a28241f542138ce6193c0a8813484030cfc431406d80da1adc35a81350402007c2e7821284031adc35a801f20f208020aec6f50cba1582032c065050640ba036c04f026a1c6c0a8806d121219cc22e85cb0b9e1534133866f0bee11d425c83af12320facade811d04d104d6341868715f633cc28b8d00809f1c7c00f867302ba074c2898423060e1acc35b859d08a2154cb008659026a48b41fe81d906060aec1cf8385009e329209ad3d7026a0baa2a9c5130b3a0d8c2a9459d8cc6196c14c8155067e48cc9164553803e19cc2a981e5218e0f049eb837f2c990c1e00f859d060e09941c94307803e19cc18386230725167633980b30a26007c1b185870b220a6432e85768b23099433980b30a26007c0a995e30065161e33785f720c5108e0ae81d30a261c6c00f855b0aae054c21f8423073619642bbd5e30685108e38d833f1e550e6e289801f0ce60c1caf1837483a71c7c34386832c69057638d801f0ce6057428981db268605dc2bb842308a202cc21f82670736556c0f88f830c1905762aa801f03a616442e585cf02ba1adc2c3415d8b9e172c2d8871b02a201b4343802512120464339854d04ce11d41c0815d237d16460e98151003e589422e90790d6e08020e9c71f003e0d8c0e986b50d6e0e6c2e7858783e2034c106860c8aff0f340f4860c8aa71c6c1a383450aa21cc21cdc6b70d6a007c83c80d302aa15dc2ac86630735153600f821383e2084c06944758bee5d8a08cc687023105761c08687003e19cc46d910f10220f2c17086d703e223041d7815d18b2428423a445d8ce6054400f864f0c0a589413385050403080406941d38e3e0d8c00f867303a6099c22e85cf03e21b5c8c7860c88bb1c7c1b181d304ce007c302850509fa034c0aa85770ab24fec0eb845c83a719cc00f83070bee19bc37a844120c615dc30285050112034c0e98a5682bb15a40ae45178b5e1d62279ca3b0d023162266c1db08464d0a25cc5b10aa217ca256c6f50a9a3bd224fc65f298d12762e785d907f911ae10d923e88cb1ad4209c43b0cdd10166dc86811a3d0fae68486811b0d0e8620d8032870f10f438e815112d20d44aee8e850a364fec863866686d75374272928c85fb054c1e142bf8b9a0afa168c5c32cd501fe0a8801f0ce625a421e86f52bba3bd42e785cb04ce034c0d3807f2f050ade20d853e83a71c6c16782d103a50aa691b93f924c10a8e2e2859b2a22) (ReplayFast.packedGroup 6 0x4acc5928900810707dc3518007010601fc34182030cfa321c6e38739026e16b446088890466367c8918293178107de0038015009e19cc0fb84ff0dae4a440ffd24505c201fc64b915b0d0604dc33e8cd9190e371c5e0838924c244cc149880b21221f5425a82ae83ef001c027867303ee1b5c17081ff040a01fca8983810d06080c09b85ad0421081634181f3040619f426441ff8ce607dc36b804f03fe544c167918f05e203bc0db81bb021e59a410242118cfa3364b078c8683ff19cc0fb86d705c2013c003807f0d0646b437f871f0cfa3364643954126e649820fbc04f000e005400f84e70422057403f81f7000e007c00a821102ba01fc37f84e70d06080c09b85ad0e3a46b40a881ff0b6216d431c867d1b3d084600384e7009e544c03f821103ef084c34181f3040604dc0fb85ad117221cc30081ed00ad084e34181f30ae6080a108c0072a2601fc041c007009e1c748d68151010507fe341871f040645ec0b0c67d2a81020e100808302c207fa100c68303d6080a0ffc6ff0e66229c8b48745230a07fc2b28200810735ac37f8733114e45a48c281ff0aca020c29a82018d0628ea041c0830cea35ba02bc67d19b1013e02b839d2c6e001c00f8015040213fc02795110336083c27281ce8403036c02b41e78032028a02bc057000e051c00a407f8d0601fa027c4ff0ce61b5c17684ff0c0a19442e5804e80db085491f405780da0ea402b418d8e72079a036c06d00ae007c0c64057800e015c341807f026e07cc101857303f316b48b441f38cfa2cd20c6c6b9025a037c0de970881072eb47b18c7c80af0d440368083074a0e9c02b84e309ca5772041c06d000e0d44111406d80da0e9c3398007003e00540fc86d707aa0bbc0de8007002a19cc041843911ad020e003801525921c740a884392bba16542ae407f8cfa372a036c673000e01b436b8015010601fa09bc67d1aad020e0a682ef003e19cc38e85132686235c0e4841b08720b1415d81bd238e4e9a03fc007029a4a3464b813701061c7c0f793ab11621f840ff85ad0b5645b2036d28d000e007c03f8351002a13ec0f98065037a073c0f4806d031a178c10042038cfa36ca100c51326864f0489f941a831b14542a081ab0f9e56349a1406d800e325c273818d040216c438e851b26ba0654b10961305be01b4a844201810608049d581ef0471080645888b90fc221cc2ff81ffacb61a0c91b8c8283e707ec10041e383f60674964418d992e35ac09bc08322d200e403d81e3024a4e8a042c51b1401020e33e808280ff0f641768007003e005403283d905da055400f834504d6006c0188366802b1a0c34384c6800f01fc003801506a2007c04284d90d9a1adc0ff82ff05190216339800700fe00541a8801f026e0e941d381f9010a19bc1a0820702a706240c6804b2bd1021600f84d50806034a03fc007002a0d443398137074a0e9c02b86b50dae0f543068007026e19cc00a8351074a0e9c02b86b50dae0f5403f8441017e19bc1a08189031a04c40424137800e053400a407f8ce600541c3800680af007c0de821101a50056003871b00ae0054180839d27ee084c8c5401580ae001c00a80072316015a00ac015074e1b4c91c40158a0a13f400f80d3037a093c1d2801507b9015e06d86730e36001c03f83a700ae466c0fd83dd0d9a10f40aa8e850ccd015e0038309192e054c08c86ff00ae074c39388b30d0e0a0a02bc00700fe02ec02b801f0a260dfc0fd8137014606dc0ef8a6d087e0d0a0a9c67300ae01fc902843d03e61224962815280ff001c1848c9700ae007c101824d0232094caf381d300fe588428d859b26be16c46ce81bd04a2226a129c0070406093402b871b003e19cc289837f026e0bac0de927107ba0f8419494090665080e33980070612325c02b801f04060464a718253083e074c9d5826911661b5c14181bd0882016a129c057000e1c6c00f86730a260dfc09b82eb037a1b5c35b80d304a60d0cb84833b08a10bae35a84410ccd0a0e82488a684d31a8c35a86b71b1209960de80d304a30e04b844203800e19cc02b8309087a07ccaf3815300324b141f695730912178c05f91f282a72e54ab1848880af001c38d805702a60c041ce93f70406084e28284fd1efa0d3c0aa82512471080e06d815380ae001c0a9824f0426005628284fd0ce6007c10180d3037a0c641d2826705be17dc00a82a084274f0c0da92d5000a00649a88f9704031b4c1ee4153800e0c2402b8153003e084c08c81d3233609942d884d7113649c41004265800e0c2464b811900fe074c132966b09aa49c203fc6ff03a601fa109c007061219cc38d8057003e10f40fc824d02aa084c74285592276199c36683dc84cb107c33981bb106603c497d91691d764122126c01f03f2093400f81f909f61c6c3398065037a0c6413382df0cd2188c150424d89f6007c0e74239a2d249d401c42138a361764536405780ae462c00342018702073a02bc0570ce6001c0a98309040235ac3d3811903a645a2100c05702a6001c184801f0ce608042d885d50bb206f436b86a30f4e04640e988dc840359acb09935c80af054c20f805701b6084c1008007061208e42f180bb03b2077ca0881b28473054c9628201017e5044010421382a6107c38d8673087a5e0c2ab851d0c7508060a9841f000e19cc00f8201087a))))) (q (q (q (ReplayFast.packedGroup 6 0x178206ec74d042d025e00393770dba1c0c380975306325af461a407f957e15b46094039803601fc0a7801b00461114003801f0ce600e42f284ff16a2181491f81c90ca2462c2d8820d0146025c13e81ab2781025e003871f06ba5cf41a483bd02761d1420c90b91e3a04748f181ab096a234c06e8f891f7e13dc3f081c7021220fc91e92d28073053c00d80db0336053c09b80db0036001c00f809b007204ec174811d03e60cec0038097057648f412985330fbd025e3998097114e4ee464141f38cea07cc5568573177107ce39981f303f212ac6dd41f98ae616b458541f38e665ada0cdd1ad040904de00d82030d0607e409b414f803601fc1a2801b0046001c339814f09fe0d9c02b81ff03361a0c30281f30b6215b416b97951741066e01e82e3033507fe01184ff003619cc10886a303fe1b5a1b3c14f028e008a1a5c6830cfa321a082c1eb02090d2600384950cea28521a2c02316a2053e06d801b02c208040a743439b0e15b459d40978e6615cc04b8b36867736cc2b98b3485d3001c5618573185a19d461540578d06015a16fcd8d0aca36fa15bcc2d0aca305a0b0c6830e3e0582101c6830405006e003802305be006a13eca810df20adc13e42dfa35a01ea129cc691b3248f43f287df111e1fcc129803b05260dc4b91964b26de161460f413ba7925044261407b8e3210f4289826d278100e6b6a8133040e50440dd401b8036242400d94ed00f6175c6b5401b8046006c27f8b51247e083416f401b8046006c21e87190072036c03d80071ad60ba40d0851b0676574c2ae85b102760bd47c7433f981e16bc60e42ed85da2ad2199cd5d0b5e361a00dc0230666001c3398b51247e083400d41a1929e30142d78c12810b021428d81a12b3d0cce06d800705d20ef419d80070e3e2972174c01f000e036c04d807b1ad6078c01180070ce61c6421e851b05d20344a87846485d3001c38f801f0ce606f406986b70cde0b641ec9483039d01ee03d802316a213fc91f820d05be008a164c02f0a3a23620d2cc330aca307203dc07b01b6008c0038673034a1acc0cc91b0834b01ec06d8023192e06941648038834b036c0a7cc9705d102ce0fd8f2107b901ee003802300f6007c33987130d66472c1d683ab00ca1b5c0de843b08ca1624b06409b817a02ec05f820b078a073a03dc0db192e23048878023000e19cc174803900f61e9cbc1863b006202cc81d845080f7001c3398503029e006a01cc07b0071006e21e8719013623640d2801b257a136a0a7c4fb0a0610f400f8673040e053c0e780d30d8a28620a7c43d0666053c37a8559280238d2199c719087a4aea171d10511762044324967305c50bb65768a9f00762b22164c33b0ce60bb446286a30b620b2216ac2d506650bb637f833b239d0b5616a829305d90cee003868309290cde35b866e85bf19cc16f4333800e1a0c5ee4319800e1a0c60343078e661cd462242ed800e1a0c5a942e9a6ee1c0c00395c12eb501ee2b2807a85bf10f446b42d7800e1a0c60a42d5800e1a0c61b41438e721cd46474119aee212ea04bc2f5299e142416a4023802a1a1c0128119000e1c7c01182e905ae0bb439086e3060e025c43682df0956050a16fcb7d0b522e0204bc013004a0b7c693809719450c1e5fc8b4917e22fd4124818b05ff144c78242df8026009439d82df0fd2025cb228b8a812f0e3404b42ed8d0e004c16b80070e3e008c0128119007a349c5fc8ca319e650b41c685a911360cdc68642d785ae0ba2175c6d323150ba634380070e3e036c01142df804a5adc5b542d7800e0464168c2390e3e03fa162cb930b5a2eda15dcc830b5a31b2157d18b1b864f0a14ec7df0fd645da141cc110b5230020e9c293096d046608c80130d02074c2b4856f121235da074d75701d1074e08c80130d02001c35989092cd235ac8ab942d182a30dc6158c0707ce30820cdc6ff0e6630549bb85ab0b4e30ac0a9c0a1184105162ba8569162904ae10780da8253169c6104119825604641c080070ce61a1c3418d0117f233cc17a85af025104d60a28bf88257093c09a811902a604ac38f800706b6066c0e982090a1d066e38f800706b60b142aa415382a6001c00f8673055e0ddc1bc957d03361ad4220866e82a7007c33987190dee0bac157800703360a0a095c71f0e32001c00f867305760abc14e855506b604c416281d302560de40d5837506ee181c306957d02a6154433642c5a05242ec1c695c0853b1c6400f867306ee0de492582ed053a188c175819b8336081c0e742af800e1c7c15742bb800e1c7c00f867305d210fc098827d055f1a1c011428386f60dccabe82d70cd109ae39c873516cd01e603c834e84d316bc2d48b9c84a74f142d685a9175509461db86bb2a2509369a8961305a108e60998209279218346e181ba83ef16bc5854083892658f2027c6a32a25001e04181f71142001c00a81f709fe020c1808683047207cc33e804f0ada18346c0871d2782144c7ef404f8d0619f400381f700fe013c02b8015275622ec408923f03d2469c5e04239800e00545a881f781b6020e0fb8007009e1a8c041821100fe0054111c4ff2695084600a84ff0dfe1a0c33e8cd9190e0e243a1821111b508560f4923e842320442bf4083809e001c0418213040a01fc38b868303e6080c33e8cd9190e07b439c81370b5a) (q (ReplayFast.packedGroup 6 0x30da02ec05d02c6011c021800f02a625cc15f8c3b248e22c43fa91ad025202849748bdd092a28320a9c00f0086011c0b1805d02a6082495680a78f020a0a02ec00f008e058c0e987350632494445486db0dfa1b7c44781712522017435180a70d32124c6039231169505c6adc81711876104460741d3801e1cd43ca955082c7011c0218163235a06820d2d7232df90666b458c1482c7011c39a800f0e3e058c45388b30e4a5604adc87011836069415b843d0d661a2c33780db0331065e1a585af0b563542023c203008e010c10a819705ea003c3818eb7023a1c9445887e111660824aa181d3001e582c5cb818b17610856023820301b6065e381800f0e4a22c43f088af0fd6065a101c0470406336a08dc725116222cc43c811a8407011c5bc81eb801e582a01bc51b0e2a00da042c6e70a71011e02380430e6a1c0c0078209235a51c430385b10b86021439288af221e3b941014085a35a0212080c6190d4a2572042c7350412181c2e18cad04b9011e02387030086003c06d91ad02021c9445887f503d608fc0428215172108fe5cf92d704ed07ae381872511621fd42b281eb171a085696b84dc83d71cd41744101808646b4381800f0e6a08543924047808646b411f800f03d6021439a87030202011c6a640858e6a02120f5c73504ba011c0f5423f808646b4381800f0e6a1c8c10ac215116221d408085af195d085639a8cbd1956078e2d6925082c746b40214107a932125a042c5af04b901fe2d78b9080f716b463340458a2a14a47ea4043810a010c0228ac50aea15b45fd8c19268601ec2008c3d1be230da022c043010a003c381804515da1c9445788bb221e20440838b190a8a1594597807f168a521477281e90b62299203fc00f0b9a4cd41c0939103d22992022c0850ae615b42ba8043001e041c6618d05145235ec15f8d91071a08549c84043808601145608045008602140b18abb00fe23ac00782bf102a2b1a0b1c043008a003c56081538a264f040b1853e808b02142b680450086521c60a4045810a003c02185750ae601149e09343067a047420081712686100419e9441187657246038bdd0b52054a0b8d5b9179230ea0b1c11d08025102022cc2b17ee01ec9a181711859010e042810702c601140f18703001e1c9445887f510f21cd4021825d0a56169ca6f8b2101420caa021c085020e058c00780431629078e381800f0e4a22c43fa871f138a036c96b8f70808b058c0838085008a23d415f8af115c61c0c39a800f248e22c43fa82ed0142120c5724163810a1c0c083856d0ae6078c007816304ee1cd4928823f001e582c1b3427781b631ca11fd1a516ba02841348b8c83c702142b681070e06003c5b7872511621f84b774107801e078a022cae30aca2b9a021c7030e4a22c43f0949d239a22bc3f582f50646010c39288b111161cd4309937b286608fc451810707d21e5c0224203923209720b1c7030e4a22bc3f582fb07060c840b1939083c71c0c19d8724810b003c042820317de2b140f18b548407003c381872311621f8404283452dde0d220cbc00f032e5bbc10141d3adde2f0a042c08503a6003c54d963f1581074e042800f03a5078e39488bb102222dc3e482e7234e090414781672b39074e0e98729116222dc45d88790fc21f2440895c1295a2d4c17391a70626059c14741d3945e2faa0cbc7032c861dac139974c829f0224a8f94e31bbd03a617086cb032e0f2a042c34503c60d8400787030e4622ec40888b10fea1f84b2182770e061cd49bb814306ce03a404281d30e32053a13bc0db2cb60cac13b82c318e90d9e0a180a1027507ae0f58d7683c7003c1b080478e061c8c4588879295a537c44588af0fd61fd43f0873526ee59140f1804686c3003c3818723116221e43f0835d2dde2dd21aec24529590d2e69d85ad1af50d2655793fd1749053e5e0814f178d078e88288af0e6a1c0c17a81e326ed0d1600787030e460cee45887e121d10cae55592d715a90b0e0e9838323662eda023c04726f6184c39a870305ea527411f950d06460fa408387630ec21f4428885810b0610549b784f50586498a18ccc152c162d32183c0131a110ba62d6825c83030ec40c040118e32004215fc715057d0b8e1d1849a819315940644015802a1152108c0ad04210b5e38a847885ab00bc1f6427d8026349a136c08f0ddd094e39992b2842f1c3c19540e18d060382080c5ab0201084e39a8ddc842302ac3df42058e7252ca101c38316cd02169a89613010908066cc94df2cad07fe954805980b2109a0fcc40f08162c120f9c00f24a1078e30994330a4e1d9a0e4c20f2786043c0db41c785ca48e20cdc73512f20c1a0b0c0bb03c5053e3528648810b170c042407f80fe15942b98aba826f1d541ee40578df21bcca8785f680731c0c3808c3480370ffc2cf400f801e00e400d80070e3e0cf406d81370696080c0a78057235a1c5428993432782084c1b0819504da422489f82d5219250b42fa95f4829f00e400791ad029d008e05d83ad03f64b241ee81df0045053e003871f003e0d7c04bc44b01be02ec105828c80471b1c9b5400f8072008c00780968287358c69b85a91ad904a60948c14827731d42d78c6c812f006c0b0801b01b604dc1008096801f13fc00f85cd08964a4499a9079001e182a09bc7390e6a48ec0a14109876a) (ReplayFast.packedGroup 6 0x362c59f8312887709045e5420b839e082c0694439848a10be1208bc4884f0a4488e4425a34648f2175c2eb2471108e383831f14c2227220ec2f5071a2a8a20dc2e70482566a20cc25f082b5bbc1738f9a882716ac09285670b461f84425830f0dd65b12202c2e707f9100e003885687ff4ffc88d43fd84821ffa10ac215207a11a42278e4687ef38fc1f8d01508ae406a1f6c0771c7d03ce079914287d709141208b7487d3120484c43e784822e82010d3d70a824f2428c802087cb036c14f43df8072010a1dfc00f27a10ed61499339075f4efcaf240838b52020a1d5c24926410e3e173838e870f058c1c384491cf90e7ea84962086c3004c13e836119f50e4e044854f01e618321c5c0bd26390e1e1d5901486eb0e2ca7b919c86e30fa48114367ac5e2ac2190c3211c0105060a08d0686bf1ccc39b8da4868752bc1498877073e1fcc35183af260d0c8e0098ca88643144c1f28392860b542425243039b7a16b46b0417f8b5e05fa03fc38700fe2e7a0a3c64d0822051a16dc151251a0ea43f88c3127f65384aff4073852601cc1b842d3881e102c65542cd8b5e32f214ac39d29e1036606c87b683f30c8cba741e3a47a0b4c50241c9878607248894039849e00e2038c0710e490666b058bd082f34fbc278887681af035c190416fa6860dd4a734165882214e20a6c01319f5046e08d86db0db251f20a3c40b1a0504de0fc81648267188c16d40838e6a020a06ec6b9052901ce124842e80db45940bc403980da003c01c836b251a53740b7830907520534039912701ba128ca43899d02665a44ac092510ae60d9a06ec161052a5264a4f4039a90e01b406e800f00e6036c35d829f0d661ae40c680390272128c09b40dda90e037209bc1332d22494206ec71f00da003c03980db01ba267447e809706be46b46b581992b0104ceb2d8bb71a9a36546da82cd292d0376b34806c80e701b4948910701ba441c10795110a0a04da038d433116222bc200896e80db521c0368073178e35741208071028e36e4354975b0ae604cc59d414780da01cc6ae8bc7048201c410781470e3648fc1078bc70482373c1828c8d1ec60a4c3f2937f0fb2064493b82b0828f01cc0368d5d178e090403882391676083c0038dcb0e0248fc13e83df0aea46f2038c0071b0e16bc0a383512056078c0388db883c71b441ea41479b0e2cec1a1830280e701b40f183b5000e2e4c1f38ba1028e2e4c00383bf0e36001c92388b10fea1f84459820f127a2e4c1828b63031648f45d6811d0a2a05840da82a3032201cc0e7430586020c121f3cb93000e0f9a0f1c06d03c60ed61da8007248e22c43f083df84820f463ca8312876b001c92388b10fc256e40a196511ec604ea0f1c0071726078c0a3c147077d078e0038bc117262e145e19247115e443c97f95b10b621244249935d175901b6007806d290e0ed492388b10fc2078c1ef8b9283c7491c45887e10dfe1ccc0f1965b2c8630aa1dfc3d1176d0b46a539556818f16bc43a406d8e3e0b4412280c7047201b2168c2d1076b30ec1da8bc680db0b4438f83bf048a01b4063c35f242e1b44815406d85a20efcb058b5917362ea438180c70ad201b45c543bf98762f1c6c383bf0ad2462c27f827c86c31044205830685a30b441b043e99c821134812436187d2215c92388b10fc256e4b77836087d3521c5d08b9307cf16bcadc43dfadde301a1ecc2211769079e1859508831f285c1d58e4680f306a403c413386a204cc103938b2442063a0e4c1e703910f0e10792c8860704941e142db86060b6a0e4c20f03924a121eac351294906260a8818887a316b4adc43c598e2049456840ffa35a03fa1e1d48d25321c8a09bc4fd026d0efe38191bd2ddd0ed612091cc8647159419143b1ae420f441bb43af8702544a02ac05529c50eb65938493161d0eae50b8e5f04e639fa1d3cd5b1b46124c6e6438f855a0e3cba243a58d7a104a155c38f05550e7e27494ac87371a2c36b43878b5a16ac5c643498756522a0d3c1a70c1905fe208964680ab05fc1a491f28043008402a97a680cf0cac033437f947a37421a2c3451b990dee97a92a90c49095e89382570ea10dd6307939e86e7173466643678e022cd2051d5df0b4e16bc6a2405580aa028a1b0cc150b5e301a1a5c5af18e5059657a816515f50d26280860c868b322c1498bc48147008405180bb2225097628e935a833309740cc431b8e0e1d0c18d88d486774ecc3a2432b86563614204840f1ab50cae205840f1a790c8e2b68b328633104458d4305a6864aa4266427587de13320f9c27503e50bb62e785cb037905c675d8f31117e05c2174cdf704e637e2161c1d924590ade16c932c826f0c1409b42839cbe112472e427584ea398c231906c84eb11a422d8e5c847f08fcabc8e4d04f2406a11fd05d0e923fea10ace4d208a114c81f412388f2048a104d59304ea117c81a41f383e63992101d02508a6409a0f9d06f08be41ea0e9ce6520de113483a419b9c92394c34a8e3c82e33cc46f2416388c6115c9b1827f2061054e07b80888247034490e40c98f8a0a3a02ec5cd0245011628a804507e21682023d6392d5a12446a3404380ba011c0218c0b019216a42d78c2525723062064c0c900ba011c4bc96df033607ca094c739114d0326023805d1816011c02e8c2f008646b460c800f0192))) (q (ReplayFast.packedGroup 6 0x1bea141c3d705de4b2202ac24f0ce6040413b804703e610fc02a846308d240ca0b8c70f0e564b3c1ab91b905924d24185805b8d9e462c06d4021a59e0d5c0a7805b083e57c4010405b82e21b3c02d41d383a60a0c231845720d509fe1208bc0809b0134174827f04f23d0216bc2d720f90ad62e682b5252111461398e4483df1b2c8ce82cf03dd108e17a9653071a5524139842287d30fa4a7193c888831fa4b2a417b824a05ea1e8c6e502fd03762288c0506ca072c06e840b185a47145fb40dd81ba0ff21dad23707f90c9620592da819722043f483d0817300e45ab409785ce01dc0f6828f0f8e469a023c39d2aa604045668ad915aa025c56e83b5073a102c5e494df0b5e16a443b8acf15a2443c4448515008e110204bcad90172025c56b40b995aa0e748e28acd042e2b3c05c80cb15a1025e04b8ad1073a2b5456680b9065a2b3a04bc635073a23bc01f83812aa62a7419280971592065c56a4441a3222b5a1dad69d073b2b6c56a800f2c162a72182c0070e49096e3089529048a19e4a5c4197832e5d12042c2450626044404287e682032bfc080830500262c0c352839c820300ec309801316060c14550825b0d362b2cb3f8ab702020e768c88afc84b71104550803b00262c0c56f82e704b60ed455b8acb020a2bcc57b839d0b52581222ac5e501b50c165808305007501160d18044877f16b411543ab90f20914ab043118ae215ac1324305801e09dc9ea4045808a24fa13ed6710755096e3838310804f0064013418986aa06220b2c5af02c903ee07d8646845b188c12d42098b4e4ed2083c10700f5015612c82088097012c02a409b816e026a09ac2972e120222028d18b0d9e454a01dc051004a08b409a827d00a2009443a88b1027a34944539185221600ec57d413d800e491a01dcb850076340409282410625014601d858b1a0100ee028803b042e010c692403b80a2328c5c2803b18be0c0409e8d250e220b9c679824f04821cac0828d230da234341828493202d04f601d8c5f0602001c13e9247116600ec62f8cf303161db4686405180a22fe48dc80391a49014602882171a49014617a827d0e0e33cc012800f077e3adc2d4811d27ae343201dc27d0076328c1c4813c80770d9413e8b8500a22e148dc8bf91a4609f401d97c70fed01466928051000e090449c44538c3252a2101c2031c81114606d83fc820319e493393ed02010ec61d483b12519103620694cb2375110657d8243154110fe30a92368877090430a903687fb10ec1fe8c848877554c21d40c9848a0b9c11080c8887710ec5ed8c5d1906105c635443b87fa321462e8c83237231ac2058c4d0d0a091431988810f9610ec8858ad2887701dc14782e716c1105e2058685048a3abca9443fda90e320a1f0c7e12a510e6e032839a875b09241024021a792008415780da873b2bdc57f849315e50e3e562849315790df61d68b4286a7305cb778ba28697186434d43438e0a551a14ec24504822f1a13bc245053909965cf834b197a099401c8d7c84cb0d2c65e826518261a34b3f868918e635e47b194a72b5909966bb826519fe1a14aec8d7a84cb09946bf8733069632f403d868f0d1a27a460942659af609946be800f048209dc17b91ef1aed09966bd834b197a1c2c12082650ce635dcaec8c1306a659941a18c7284cb0d2c65e8d7b14361a3460982f52dde1f7c06f844b0fe602f405d827704ca46ea1a5cd7b080a09da188c2e7071a551a181d3ef11021fa417ec30d0dca087a166c46308d2404c89f9018853b0904555429599ae37045de84051909084e372850c804f009c01682fc840f0bd414e949c83df1c2cb2c93170ea10686405878a832f5a04933413f84823552094c24901bb04fc9f7407f85ce090445888bb0faa1f8409482b280f701fc06e820701b6065c202807a820b0c040d194a106fa0e04148838e81bb00e40828d6b042619cc00f86a70d1a05840d082f501b601ec14a8381072a07bc06e919c852b065c03f8249046f0a4c981421380fe092406d819709c201ea103d25b059a32ba03dc07b069631aa03dc5ab00f507660ec80f8825340dc18982f905ce20443e59745234e0a3c0b381c3261216ac4244015802a04a406d8c90802b081c14a8da9046e0c0c6eb8207052a36a439b873b0fd20054375850b061e1e546c540158e6e005467188c110b204a46488381071a30fc180837903220ddc2c6873f1b920a441098dd2860753041034295870204a4648801519c6204ca5086f9187e105c1c68dd6840f0a546d482070252324400a8ce31796372412483030e6a374a181d2b30e7607a43f495352a850a56103801519c61cdc6b08dc925661cec45381e90fd221ec2bd830d0dd218c4205923f1a5508de2d48d60840f35840948c910b5202846d441299796005467184051ba503fe18896290fce18c4042c851010900565e58015187e37246748d6101fe362c2d7820702523242103c2071ac202840c58da881ff081c00a80fe840f2f2c00a8c3f0606374c39a89e8802b08dc6488015040e0d441f082e117960ff46e94015852a00541ce43b1804603721cec23719220bdc39c83032341005611b8c9105ee083c6e48dd3048a47bc91f8014852b047459f93c11b1508de38e93f705220c041ce9459052a0d4421d812b07ba2f2c17083b1055a08dc3eb964d230a) (q (ReplayFast.packedGroup 6 0x3fc00080410102023c048804900a60d5404693cf07121fd440583cb21520b9c49b81ed11c90236047809101d62542029c08f012602447e090872bd642dc1c480ee8093000438880410102024c046809107fa247c024838100a6034c78f9087035a19ac7f38347079208d48e8909e81a702340488355008e07b417382410556469a029c08f012602441368fb7236e09047d34049811e024c04880531f6e3f1c7e093a903ae0d540248fa280a7024c048805324ca57ac173908280a7024c0468f25216e06b41aa8feb009307b4023400180020ff404980911336262c4d186130b5a4eb2000c08100820124047800113060e0c1b687f9111e29f49bd8a92800302040208049077a023c049808d01224f3c1c487fd1f8e423c79288db035e06b47af8feb000243648d485950dfa0652000c08f01224f3c3fd8861012616c4000896d1df64d744b34001811e02449e787fd0fee1fbc1c4870705f60294000805300f617ac29180d680a71ce439d4049811e024c4c389d11376256c1ca889f0ff61ff443088db1df6227492b89b88083023c02085b1021e034c024898712b6227c92f8472809301042d8810f01a603e404083bd00923a940fd808f011a0e240298ee881f3023c0488283123d034e0878081008216c404780ff01a6247cb30820103d2047407c40ff924206ac4c340d3821e023c04880d307fa4f3c3fa81a081a7043c024804101a6202c2d8808f012203fc173861d221623b2069c711011e024c04887f510b64f3c77d89930b260652024c08101de023c048804912423f144c3404981020104752808f01220124069891f03120ef44aa838d1f61062604780911f5e0d5402381ed05ce3e840ec8fac81a716c4047809106de0e2438287071f620ef40f283c105b23ebc7d4833104223db2024c091011e02040208ea50b620ff41b783890e0a1c1c7d8842912da39e40f2961904324b22020c081011e024402089bb14d20ff49e787f914aa223c9bd8a5e8083020407780910092034c020808d1e2a06b47f280810312261c0f688ed033a0ef44aa838d212506761aa908a8313024406980490082023478a81af1eaa06b4040819d278226dc0c483bd12b60e54849418983120494479419d81a6024404780ff86de1c149aa40f9811e024449b8921123e25440f6836f11ca1c1c0c4891a81a701040d880410092043c3878081011a02440698f11077a077407f8f671e1e3a542ad40d381021cfc06985b50372067407c89210712247a0dcc38d072a261a0cec95b0712255207cc08101a603fc04680910356261c4c9804705ce06740f68f0d01f23bc20d5c08f01223f12087c08101df023c0488951135e03ae9bf824914f9012602080490b321c3c0ca404180820f9415080d10475010604780911f7602440478081011a01044dd8a6907fa24dc9e787f90fb2596c1584041811e024421a80051f7217a402040d3811e024c04889bb14d20ff452f93cf29021a72040c70b03565ce4040810f25ba52c412b80d303ce1282069c3b90116034c0478091086a3ebc07580ef065e133a087c1ab0bae5cea040c70b04ae06ac0d8804100f606e42cb8081021e4f020dcd7390e16023404892dd296207741dd8f0f0652542425041ab8e16023c04980910356095c7db41ab835606c60d78041278201ea0d5c70b0126023404882571e2503fe046809106aa3c3a024d5ed2bde444a001c2c900820b44306809f0c0a000c0d581b104da387ca96978b0a7e579a001c60d041a181404f82db2792000c96381b9009203fa001c08d035a000c174950707b65a3c24342e9812602347978f2d1e4e14b425889fc85b7024c04697a72822545c0018f2f0a5a0b6c4fe85a926a2284a16dc68f0a410b4627f82c9a2a619cc020808d0122249c2d78217144224ac4ee840b29f10a0e48d870706dd07ee4c389552f2a26ba028c1fb00a209ba13fc5a9086109be4a58a8f14ee0234048889284034eec52441fb80422a3c06d89a914921fe4447937b14ed07d6200841126862e720f9c1f50bce55fa0b8c35105b5044e089820a82db0fbcaf8416984e2110a0abc71d06f6539a0a3d23d05ee1f948d0887d040104d639d91a10fd20bdc189824116d1048e359839a822707ec1ee40ff8d1e123a059c205008d02261689644810f15ac376405b8112021c05f897680ab16bc122841101fd00868c88113259e0d5caa98171042e02cc1758055004201ec080803b1a06048c122814726090156059955323724b3c1758357026a016c10b870f0e5619cc8c88171268a110c7c990cb049e03441378055047e05a4091c3111a32159c6814055a59e0d5c09a872b23220b841eb824f083e19cc02a8157048a09fa059c05b2322554c0b8870f237202cc091844280b71c3c02d872a81674644059870f0e561574833851b00b6554c96783d3042e0d5c7cb97bc82d3011c59a8b3d09822ab20abc157062207cc0b4816d0c5107ce20f8fd11fb63f4c7ec873f06c1055e20f8e4d205e40d403b83608227554c31a92cf06ae46e438782170e56107c3398171029e044c865934508864facb27935d01a2093c06d826f0da2055c01d824527de22043f48d5882af08fc0f9831104be3a041c78ab8822705c4387872b0ce6085c01086cf004a00ec8c5807b045502ce38792cf06ae46e489a82830166055c28f81132302) (ReplayFast.packedGroup 6 0x1b7ca438bb71b66472c1c08a72815b001c39480ad015e334c0f58b72815f15cc8d6948715d102b600387290e3e29340f589ee81570c0428993c103b604bc1b440a5879e0f2c15981c301b1000600091e8813b000405a409380021d72048c0012a15023e000878e811b099c19b40558822091402a86e90dd618c4ae58164810b2dc4bd88baa80a30144368953080a70b349c34051810a184439e801d0cee0084a98824500a64fbc43f888110a21fa4028808d02b2084c28682b50dd60bd417c8313183e2fa423380e7077e4c2416e408d80a21cf41228085003a19dc02993ef11021fa4127802106b2591480882e717d101468a383550e7a0074222808b048a021433b805327de22043f4830d05e60234189811d049e008402882e707e20322028c73d003a11140288cbb02ae4f22029d53100a61cf40478245049e0074222914706aa2a9c03b86ed1c9a0fa45ce408f8e7a00748a38355154e15c415a8baa80a71cf4122824f010a184400e867701160dd45a783e10e12014c12f88850c8a115c7fd408d8e160b5a042c08501171a24a984085afae008439e801d19962ebc124824f01920b9c037901b059a0fda040c0e329d901e622585e1021205a4790407380921c2c038c0212849016633f841880a3021c572401d809200740099553009f368c5d982491a9236b40278bb304925f046d6404f8d2635ca00ec03900a2004c0278c7d009e007427f8a43008609440af401d809e1ce46ca96911b2a290c00792512b021c042b28d9f1ada0074a37404f801e013cb058b5e809f003cb05804e80a3004c0218717000e0ecc19c82512a26472cb0b86b9030201646a191571b3e1c0492885ad00a2365202cc007283d014610d81a6809f2ec45c7804f03ea046a027c6130b5a09a405880708093013c6d880492aa63452027cda503d62ed2024c04f009236c4343872911620f646d24049a322014403b80491651014e12f867f07c209141174051976a36946d5867f0486499c44087cb0fd23e74614828f05ce3344b3f8f631901013e02780499b4a01248d68d74809f2ca403b85751b6200846d291530ce633440648bb48093148c02789190091013ea438db08093554c68a840f0d0a02140928b290092442c6144049882e352a01fcdb304be30aa01bd147006e0cc401f40419ba2047c6db402d8256441c8c5964f0af20bb428281c6801b2c3c0068041048e2ce45878b43005a01240c881a3008e01cc5584049a5d200b65a18b390c2600b4577820f161e1e941be8049036e02741b394d080932ce40168aef041e2d0c0c8804910ba21ec1b3943080930df43d28b272766163a020c041023a2ce40168aef041e2c3c5a18b1b0822012404e81b70322013c5938209232a5d7a027c02d15de0104af385c326a25884a8840498082579c02c8b39161e2c6c208811d049e012416a97bb048a3bf2024cb0f0b5e2c9c1be8119041101060168aef041e06d40c893c3013a2d0c59c8613161e2ac41b38073073a550c3d2837d29a20abc9e48318806748dc023402d805a1e945878b4315622c9c39b8b3906ce184c1fc90f925b6359c58d402f8cf2588a016cb0f005a2d1c08f8b310b5a5d5c1b380b2805b2ac459c802d073a1ccc124802f0626047459c8249161e2d0c34993d7163500be58787e92616011458d402d87120bdc5398ab0801b2ce45a1802d001a2c6a016cb3916862cc458785ad0e6a1cec3f4861306ce0c4c6b392da801b0914349400b84860b9c40887dd0f160f2c15693ff008d000e631878b194d00060058003000207ac4a2400380160004007937b111a21eca6f840100064d0c00640038002003c005937b111a21eca6f840100060f1c02188b3027a2244430808f012601449a1824d00910036049809100f648aa005ca710016000400183c70086003444688b3027a29f2006c00100060f1c021800b001a10a438d8735011e024c0488a7d140e04f4458869f0fea216c30786e7279e44644cd8a41060200cc0638a20801b024c048883a80170034214800b1162222c3fa800100060f1c0218093012229c402086190766013c350400d8002000c1e3804313da002c45887f50081002e0008003078e010c00783050e521c042148051001a27b4005400da9fe08ccafe400b8002000c1e38043060a1c04214871f014a003405780ab015a023c0488053005a04cc03c800b010200bc7d78fb5066a0d8c21b8f6d02b2535a040c001001e024c048916f1c324272005c00100060f1c02183050e0200bc0008003078e010c18a800b015a023c04980911f6e3ea4b70916f2d6609847d98fb51f7205243e140798002000c1e38043060a1c042148717011e024c04880cd01a20edc35f826700f202047db402d8002000c1e380430e2e19ac045802d019a0edc03c402d835219ac14d847d005a3e5c1a7408b8cd6014c14f800100060f1c02183050e0210a4047809301a20b2c35f80811f4e3ef41398faa80a708a40294081a2de5754ae840538002000c1e38043060a1c04214808f012602440df802f1f6e474c253402f8002000c1e38043001e0c143808429037e1c5c0498091035212fc08b9067005e147c8b7843d22ba4272028c08b057d0126528936d146d000e001803900010106524899a8007000c12289be800700044e4800f137e52b49f4937a800309bc028800301b6)))) (q (q (ReplayFast.packedGroup 6 0x2e7204ec0e327f9024e0158c2080e7001c0248051005601ca005c00701262c845538b07000e092417382a92b36011c55e83010016220401797cd16464714001409380920144590409180f60bd41c68091013a2c4c05587ed1016234c861917707960f3477282b90b7217bc049810b020650ea055c73310e902761c6841d2366049440587e12a5235b2048c38d1472099458f93fd024a1f7c3f08207221e202caed8ee507960f3416381c509a2039404e407380e6001a015c02b17590176aa980068057001c12082e7049e1c44015804906be0aa463e8301009e595c0a182390f0a1cac5908003029e1b441f6404f84820b9c1ff91328057001c6d0840522fe31f2003c04f000e012402e802b0122308401388b322ae229c19e965681230244003801d009e19ec024960b01f1024602794870056001c024804f01de33246108bad1b3e009c8e588b111760e041d987e10fea20441e592ab18f900ae02780ef062a010a003c0ef009e010c02780af080602bc048802b0526013c00380ef2b9a3322015c04f01221cf40158027115e443c458888b18fa290c0a183012e1a02ac6cf40af809e02bc5d640918122013c39e8d71106a00aa048cda101220c040278027116221e4003816e8123013c6d086ff012203845af40918122013a07fd23f000503e65d8804f01de010c01388b110f2003c5d686130e7a0074aa28b8e815f009c4588879000e0914a5680ae81df00e402740eb8e66039e96d84410e75038e1c687df0fc2443c405930f1dc90366207800281af01dc06440af976202462018da0811f09143764063848645d201dc80710d2023c0488063063900c622d8002804b02bc39d4013805e0914abb40038076004c0128b8b00622ffcb2287e510fa0914001814d1a5e41dc10b8d088063009406b832300061c44bd18013171634bc001840518ca0914a5680c9110200f43f4910b062605ac080402581ae009464d8025000633dc01886a5232233d2018c02519ee2df41248a3318ae24cc5f8830105ce00c436f954707020ddc14883af2fa100c61738a73061a0e043f2911f06ed009606c8245049e035c01288a9114e08ac87c82050fb246143398679023a0c3437482f325b6104407380e30da6456407582b3096612bc82184a109461f6c018826318b103ae075800281cf104406b8003042e2dfc17380a281c7000c071901901ce405c25782b301d714845bf40e7873e134c3ed870d0e220d4a071c4e7095212cc36b90170566137c3ed8b7e81b316a42d782450006085c06b8b7f014633f468282e71466566c62c810517e5035e0108002818303041ef40038006521c01d40d38abe07a41c481e2806b0cf402e400381b200ec06b8b890492034c18080031a26009401a85b101c6341c2d390f91e065d9a071d4e726860fd42664035971200ec0018d13004a00d46838cf91a5a16a48968509225500d606c803b171209240018d13004a169c01a90f90322047427c976681b3036c06940d797122ff40018d13004a33e42d489e881a72e2463180031a2600ec12482050b5233e2001c853171200ec1248c63040a11dc5c4803b0492318c10292370fc2202c3ef87f305ee004c6988003171227d410781410a2a04541518d2d039e0e048dd406981a201746c28a2300d1034602e8d8501ae028c06880d3182a46446c080591741035e02e80211b09034e02e8d852aa6004a068c05d1b0a442c02e8d8501a246e405140d1962a360c39a826500f659b45d040cd848a0bf202ec05d07bd031e0c6887480bb017403d80271162036c43a826b03d6063202ec3df004e22c408f805d044a0ce41cb88748183493c01340b5836e53f40dd40b3acb60ed2058d643246e2f5a057c38d05ea20443f4876f24fd02b639b9324814732fc5b78249011a33140518cc1049e499c0568881193a1fa4b778be722162b8c03b841f029e0b4c72240ad811a554c66240a3a3223314046ccbf1986010c0078027116221e41ae407d8c2219fc38483e10fda22148cf953712b9019617a8a728097229cadc87350332092a015c0271162001c43a95b90e6e0122013c027290e01940038729248e00ec2b485751b0e2cec9e0934302da5802013c07d087a009c0159601009500ae27f868b0c0a172c494843d011a5e0c31d802b08d5012e27f868b2f06012c9e0407d80ca0c143808007248e372c1828701000e491cb058bcc80cb009c0038729060a1c0437e86d90db6174408f890904460cf41b98013028a15d4051813728f9009e0038729060a1c04032802707520dac1288309025a01f42b98171060a1c0436f8007167a2cd49188aac80fb296c1054065815a009e03e80070e520c14380924700ca15bc0578027179a07ac6e540af807607ac5c540659b7207ac5df40278a260b04345843d12d208b4046802702aa019406294990bc50196345851300ca064c1d087a680fb001c39483050e021bf4923871f184e07e416f81510d1610f44b4822d2bba12f428d8011245a0b0c060839900fa32940ff848a815b001c39483050e0202b405782650ad2004c0588db303d62ee2057c0070e520c1438092470aca15bc18380af01631acc8e594ed0d1610f42db801106820a62057c71f2a8207ac5d140ad800e1ca418286d90e3e144c0568573235a036c9a18541073a100408e834d028d02b618280ad0e02) (q (ReplayFast.packedGroup 6 0x2f8202cc00f18f1014e00789aa8097003c6ec4043801e2f3c01182490086325491b87e510fa012c1078d652f9a03fa025c00f179e008c1248043192a370430b82048087003c127802308aa37040958d65231648fc02840418cee000a01fc00f179e01046e08d650b5a00fc64a83ad004501060078d65001e00fc64a8bcf0046092491b87e510fa010c02081fd2912020427f80150bba000a021c20d0a0a5312020c00f15220c5a01fc00f01b62a4404340398a2a001a01acd5d18da2e4c09f8cb0804f4d74003401b864e001a007d48700360f7c01388b3001e001c01a818b18d900d601c83df003600fc01a9487004e22ec40888af221e22c43f08043008242a4292957e8087373c5e38c8d080a337a007c03f08fe003a020d4871ec62dd2007c3df004e22c43fa87e1003600d4a43824b001e00e443a813b066601042d780d319610106069808c8037006c003800f0082491c4598035290e00e4025818b196201fc5c9401b801e010492388af221e068c01c804300365282020c03f0082012605080068083521c01a8d5d049616a4060401b87024ef400d403f87be036c01c802711621f8405988af221e00d4a43824b10ea16b435482bb03e632c201ac3df004e22c43f0803f006a036c059403f8bca036c2f283df004e22c43f09487018e16b415d8f63172500de0b983110042464401b803f1b662edc6698b2b00b2442c615403fa32200dc0b982652a6219cc010914700820c441278445007e0d5420f8048807f54c4339817304ca103c1d587c50082093c222803f06ea0a241458ff305c201bc22b85bf031d00de0108563014601a48c8953102e60104188807b049e00dc8858053174601f45a640538ce60b9ca2d87c51016018c0748052806f008403491910e1650945528b17006e499c003887b015900fe132803f081e037412f808900d501262228aa915ce2cac0648221081e01bc2348825009201748194041acb6158c020406b9772158c5d14041848a01a2016c4090005008e016802319b900b60168041078e0dfc64590a1178901060208c8b005b00b406d404180d61cf419e804080d701ac6db4023804636dc03580848047008c0168c8a808337446c285e50082001c2d394c1178a3f0c6e6406b9ab616b421782048047008c6e68bc50526356c05d81610786001c1d3819104fd008e1078dcd178a0a4c1b283c700461cf453c806b017a02fc177809b2e120a7c14683d507020cc4217824f16723f2c7ba815b084901ae5e2829307860644048402399ba29e46e8808f041e008c0358093191501ae1d1806b2a65024e6e88cdd011e008c6ad811f000e16a46e68bc506ca0724177970907023f0a048c43926fd023e06d8345191629e4011844b01be06f4b84838107524c1c61c87f7230a10e4b214073aa86001a016c02d0142001c53c80871ba201cc66e40878e2a173408480ec810b036c6454073978a10bc173959b18720c043998d5b0b52013a030c53d0841014612280030d0a102c319887f104e014412280030d0a102c31988810f9601cc811806100de054c0c1817d030a03dc14781591e8a15647bd8fd31b3a070407285e5085901ce89e806080a3139c001842b00ba11bc0288275083d014681c86d50cae01448094061848a000c205824f0092091412780030d0a102c319887d116e01848c88719083e562428991ad11b2009c006807702ee3902030c24500061a14205863310fe209c127805d000601843489041209501860018049042e107a02ec4e7000610ac9a2913f08de0fec81190390d221b5412e90130462014613c8ff2809339148188457206900ae0c194e2804b074c11f818f070e058c2248450803b092413e400ba942001e012800b19920074005802517d2001c8c8825b199500960108006803b00748dc8006803b0094005801d19960174001867f26864f042008b71023a3d84664402580160174001802515ca028c2b5808f199100968858006803b4644003400b800e00740288049005600940158007003a0144024800b02b2091405589332b36594c7c880e50bd6071426882bd00c20002012c733004900ae003800b2216001c005801d00a200ac8d68c11009209145a88121014e03aa015c01d0016001c0288049048a300c0d280eb08021044b6a8c10803b024c00e838d05ea29cc5d6401d8092007404982f5175a016453994cd1b3d002e03980870bca0214015800b01223082005c08500563084005808700e61e5420e40858016021c0f6808500e6027412491a705fe203204ec5e50e6601ecb364087810e00ac610809d010e01cc6ca80e321d10276043802b015e308404e8d6c815f021c01580730122307a04ec00b013a01ca043c0af000e46440058073010a092400380cb01de1ccc07080f90fd21cec080808700061e140534101a4ce35ba07cc007061a0c4c37481250c5a304433997ca81df21dc440910f11121fa491b830d06260bcc09283c51ade5c346b840cb800e0214124807301c203bc388872b0ce6032c123955681df001c8c8807118461bc430885410a7e047420087ad062503860719644815f021403980db027e0ff2055c2f5071a1f8a042c0ab078e02145d5800b000e2eb4aa98003048a093c2b880771fae5ac472640ab878e001ca13800b000e1c445d6918d00060914127807722a60e4c726856b042e) (ReplayFast.packedGroup 6 0x57e4a2d85a2807f01ec63a8c7716ba014c933402980222444487852300f6007c38580250052104c88582768053007c48780110a4601ec48880250e16104c102910b008d004648780db006e00fc00880cb00120054339809b0252003a008c037121e036c008871704a20ea4946836b00521b2c089403f806e1a3c004890f00ae24448dc805f00c20e041f5867300ca4fbc44087e9016619cc1f593ef11021fa443f8851000600fc18686eb08ce5f040514065989e2dd466d82f7046d018602b89112372017ca8986a300c2313c5ba834b19b5018601b80571222243c33991b907d6017c9f788810fd202cc43f88510d1e000c18686eb08ce085c051405f922200dc339800919b231442778ce080af243c06d801080a722043f480cc809730d45e0806519b1010e2058002807f2de467080c318a5007e09c80070e6e244400887170012243c00a8023001e00fc1fe80630b4a08f446086eb1112007c22991df225900fe00780090be2005200fc0c1003e01aa01bd5311222004438b802907622444a98800f0012005409c80070e6e243c07b80f90b4a010a014c023001e023c00f8052804b0ff4b2d82048023004438580710022554c0018057006e1c2c0049153259e0dd401f80790296012c012855d02fa093c0144025804a0044aa9870b001201e401b814b259e165402f8185106606ca02fc0112aa60024001824f22a600fc1ba80570051009600895530e16002403c80370296012c8a9803f06ea4b3c02b8183021a12f42ae8003049e04c498685490049015e01b80110e16144c8d59424809709c4865403f806e07bc008403780420042014c037047d007e12492370fca1f7c44787f305ee103200bc2f705ea0172008c0f7001e002400a85ed001e54a491b805c8013243c35994ed0102472c025800907460ea41a4965f0246000c045800f049e03dc00886732cd200fc00380dd2f5e184ca56887710fe220444488390fd202c42058493291e405c25d82a5082e02e2008c08b0d66012c07b824f23960024b2f834907520e8c38994ed0dae015c01f82571eb60e7c0cd87130022583410e400980961acc487805f003e041c00486d70d1203a40079609007d002602f8029002e095400f80c5016e025404c804b121e141c34580092322023a02fc04b23960204359824f00be01841cd868b05b24152030c05f1a82093c02580f720221acc816800f239653b431a890f0e7a000c030806f10663be403e86d7204e00fc33984c50d6252b440388810f960a2c7d2809301e601b4077902281273f3c0e08f791066053c0ba81ba80fb0e2c7ad40618006350407b800f049e012c8e594ed0d6601f407d80610d0a40aa030ce4100061c4c5dd80770c96195c006867106e20fcc030912e80fb000c36b82030cae2eea02fc24f239653b403e86890d1603dc1b1835b00060ca402f8093030a08542a486528127093c03e868906b6472c07b868b065e0d8c0498833005606ea049c04b0d121a2c190809280bf01f434480f70d16472c1ad832f06620ca4128824f00961c4ca7686b30c6a243c39e8d9d01f63d6c06a80fd014238fc7f78f772042017c16381c129260e7c80b40a18096093c03e86890d1603dc1ad91cb06620cbca7680fb04a23d6c049890f1b3a03541948363001e1c4c359863501424bd4954838503c1028600186730e7a0284722840b0182032405e40a1814209e47b940a180be000c0e0827920023fcc15e9493089a3fdc0c78e1f22bd024e001841f01de404c7f982791c8901f602591cb010253b4359890f0dae01f40458d9d01f60d6c07883b32cd202d203ec15d2a620d6a025c04b2aa60b848e58381121e01f408380230e6a597c89980d280fb012c34591cb0d6601f41d482ef05c65decb3c83a480fb012c34591cb29da074416782f101ea5e0a025c6b32cd201f400182e123960e04040890f000e1cdc22581bd011600fc07b80dd001e184c192804a80fb243c083801f0116008c00780e92c1101562758002809744cc05e4045810e015403f40438cf2087a011c043000e008c0078093007e012c05f85a90316461412483131ace03aa021c0230126010c022807c808702fc01181010b5a11fc05040238046010c05d8093015e029c081807d020201ec173803f0096010c05d838d000e0f2c265880a8207008c4298006815f024c0118007007e010c05d80df015e040403e877f2941040601f804301be02ec43a880b0f16012a057c0af0b5e02fa011c0af0046169c01f80430176012c06f809311821fcc06d807d07120814947960e804700fc06f8043015e169c05d88a710f61cec3f4804b00460e2403e800f01260924b2a8093015e0924b1d86310a5e00f2011c043017600fc06f80930e761fa4025825303d2003c124830d0dbe0cea007c00f00450036007800c81ff003c09a40f9801e0a5200ac00f002903de007843880cf003c03340ef801e0caa076c00f08f503a600794c881c3003c79440df801e5e3206ec00f2d99034e00789cc8197003c62a40c7801e34f2060c00f173102fe0078d64817b003c65b40bb801e339a057c00f1b1d029e0078c428143003c6e0409d801e2e9a04dc00f16f5024e0078bce8123003c5e9408f801e2532046c00f19d5021e0078d68810b003c64c407f801e364a03ec00f192901ae0078c6e80c7003c5b4405d801e))) (q (ReplayFast.packedGroup 6 0xac4994017800a000400b802080570e3400082f52a52091421187df0156566c26887eb038a0af40729177007609ec05486ae802f005400b802b00be00c4aec808e8063038ca94402b80ce106c5e040178056019c1c6801680571ccc02f822b05ea02a46dd85ad1abd00860008021004f001461a4021800200140298733002a01c4604822b0b5e16a460b803923550006352802b003e00043398733186e01e460c817f1815007603c819e8003007c01080008007032416e8167004d000600e86a5003e18d400080310006093c0328e6f00d100c600086a5003a007c33980690c22016c01b87b3024a00c202dc7330712016a034c24f00f2029202dc06501922d9c1808007172e16a411540018d4a016400f86730d561ab4037890d155e0b9c1208b3701320aa4064926705ba009c1c8804700d221ec00081e9023a02b4039400380b242642a7805b0005007600f86a5070201e401080590ce6093c04c80a5014200dc00e8086814b01946c18bc300ae04941208f47001e3932050c611032e02845d2409980de026459b40a181b204940884099832e2aba015c0990142097c01540a18062028404c861100420364339809d0147033cb2140a1862a01b204cc6a50122106c3528bc280570bd41c68705063e0f843f6400f8056003a036c0a1001d016604c800e80a70164007404b9e860a5c6fb401d81b20072018c079010d000e01890d721b6000c86940318062435402990d0806300c403690ce802f005c0254035802e00d2050c0170399027600b83ea800b4644002409ba31a001204cc3550009025e3888004812b005c65c4093802e3352048c01719b5023e00b8ce0811b005c625408b802e2f92043c0170145021600b8cb48103005c659407f802e32c203bc01715c101d600b8ae880df005c576406b802e2baa033c01719b1018e00b8bec80bb005c5f54059802e0d62026c01716e9012600b8a9e808b005c5bb403f802e2db201bc01716f1009600b8cde8047005c62740218d1e001200fd153000900663448004802f00840024015aaa60012003c00706f1003e9678004801b0194147400580f2001403d80db001a007c02c400d801e0494006800501b600940118351002e0024076807b114e461407b830c801f002406f8015000a01ec07f4005802a008c1078025049e03dc0078005006e4f0c0da92211bee00647a486cf0da2182491c804d0b2a51cc32a82b68033083c002805f050a13fc7a180190c1100de011820f004a093c07b918b247e0f8c033841f206a391436780372071009612780f71bb600fc03d8015040a012402c802500c500fe2768022804b003c120807680470094011807b007d008e012807b0046002400a80ed00c60904073800e804b011404e8009008a01fc012801500b2038485040458046002402e87e900de0114399930b002a01aa037c00f0e724c2c03a80c080bb003caac8025001e008c0048045002a018c124805d061a22049f2405d8fba2044399800f0bca0924b1d80e7024a049c2d782e70149011600a8084804b028c01285af01790096004808d0e661cec3f4800f002a556406540238046026c0048023011a1ccc051801501963d8c3f4930b0179008e00480150046016403f82f7071229cc04e4023802a017407b800f01b210440128b51001a049401180c100120114519806a804b01ec012405d8bca16ac06d805d007e018a02ec0090bca036c07681d5001a16ac43a880b0f8a03fc08e80f727c6263c102805d05e60b9c44a91a7070207a40a8976304b20a1c037818680fb097c18d401f803e081203cc32d278204749a184010046003c07b95a480eb092417b880f00450126035803f81ee081200ac01501b50076092801c802b0054004800f00f20924043802301be1a4c03f82472b4a01d40734015809201e4007803d002a008c3998249007d010e87c852f01cd00fe01f85a72f82031a01fd0f901ce047429793c1018d0056011800f007a01e424985a90e665ee404188a7245620e400a887b007e0a9c25d84011252010a01fc6130c5a50c42008929007d01e60608023001e002404880f70d26027412380eb2b4a01d62d4807480ef1044073402d8b5e015c016853a804f18443d9401f84820272002c11d041e06d488393c3000a077c00c92392442462c97c81f10d9e0b643c14019a20e0bb2002c20f0c121b4c1078609023a4f0c96a8019000a13f428281b5220e48e40ee82e5003e009a03ac039239101c6030805f1869000e223800280db113c001406980ea000a032c0770005018633f800280bf1a1400140578ad6000a029c449000500fe2308002806f11b400140298ac6000a00fc57d2225001e0d18006802301a46c3400980ae00dc00f868f000600443398009121e00a406d910b07fa596c05982f70fca21f401f8bb716560b9c03b843a807f4fbc5dc80d7165900a600f890f00a6442c008803f0e7200dc34780030e1600a413b82410ae20b142194029803e014c88580370d1e00a484c80090b7e093c01f80110006081410a85ad0d92544c1c090a1172500a6014890f00a64d0c0684053806e00fc39c8673121e091411581cb048e01ea01fc037003e1a3c00180290022244448780090ce600fc88580470e1615c402f80530b4a001c28a82451e0a203420391b280bf2d8c120809680a7014c11085a280a7) (q (ReplayFast.packedGroup 5 0x2c5a009c079182d004603c8ba2801b01e46c0400b80f23632003c001004d000e00a800d000600440058006802301e404380d90002015c002806b003e0164339806301120112005c079010e0004273800b00ae001404f806a8017000c004807909ce021c06c809f007a004403c84e7013e00f404385af01b2325c005401180f2021c03b808d024a0bdc04288cf007d003603c8003010e0364004807b001a004402a80950e6600ac01f401180020042006c001001a00460028092801b01e40438029000f001c00f400b80f2021c0bd8030800f01e420f8003010e0364000801921ce02041278050800700040028066800301e40018001000e025c02c8009178e2cec0088025053a049417383130fca1f2404d80610019001e000800300122f1c0128c3b04be1054339806c8003008c00d80010e0a000c00595c116a64d9c1738bdd06860e04009830d05e60ddc0038291223a301a009c00105ce1c1439987df0fc24614887880b0e820f3c2d881e9006e229a005c0230006004c02c802f07120e040198125001500ce02c800304ee2aac02382e70602001c1bb84271611002e0118003002601640178381012e1cf4020803306261f9c428905b0016026c01680348067008c001801300b200bc1c48381048257e418080071726020c5e1402f80021c141a1874305ce234c46a8aab0fc2221c092830f06261ba414095aa8047006c00980010e0a000c0118381013a017402c8075024a3daa011c003013a004c00d805d00b201d409283130fce214404b804d0002010482d800b00460d2c048401b80260004399800305ea097c4f2804d2dde1fa4985807e802701e4000808700260bd41c6807c8027000c009801b00f2000c1f3401b80f2021c00087050e664d9c5d08c1518ea0b9c18083430036013a009c0791a6d000e03c8033010e00ec38280010cf2091401c9367000600bc43b8013221e222417980432e1a34ea021c001060605e400dc5a90035000e03c8679010e2f645ae80590006011a01dc079006619e404380091752096c0648c1d012e016458e809b00c900ce02980090076049402c803315660164122867924ce22043f4830d07a22c42019c03b00b2014c09286790e6600cc180802f10ee443c444817f2e1a2c32019c0010e0a00ec02c8053024a0914023803326ce1f949c68048807701e4004803b0086091433c833f0605010e33c873302fe0004382873300a6091401d808b26ce2f5c01e852d0085014e00a86790c22036408840418136015a01dc01501b201043088245014500e6000825f071a576c18d88d50dd2089a01bc0790c0e01ea018c049005709240734021848a) (ReplayFast.packedGroup 3 0xa800500060004003800d0012002c007801900b20084009400f80060004003800d00be01940648010800f00240008007001e005c5a082450e66017c00081f7043d005e00780d900ae049401e8017247a1f943f3887d10a214dc37382450c61005e0008b6500be3d82007c001000e2cd409280650006093c5e0824105ce0c4c02587e7001e00744288e45005a006a003c00100b2001c6e58c4105ea017c0548dd4800f01640018017003e001c17a96ff126609cc4f2401f80b2000c000824500be008400f85af1811007e399821e803701e4326401980f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40791 : (runProg 6 (evenMask 217) (s40791,get4 s40791 0) p40791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40791 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z7500,(R u1 Z4 1)⟩,⟨Z791,(R Z4524 u102 102),Z791,Z791⟩,⟨Z1712,(R Z5454 u102 102),Z1712,Z1712⟩,⟨(R Z2480 u64 64),Z6741,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3783,Z7636,(R Z188 u84 84)⟩,⟨(R u20 Z983 20),(R Z4695 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1860,Z5565,Z1860,Z1860⟩,⟨Z2680,Z6833,Z2680,Z2680⟩⟩,⟨⟨Z387,Z4020,Z387,Z387⟩,⟨(R u121 Z1274 121),Z4847,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2074,(R Z5666 u114 114),Z2074,Z2074⟩,⟨(R u57 Z3020 57),Z6953,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z584,Z4366,Z584,Z584⟩,⟨Z1553,(R Z5250 u86 86),Z1553,Z1553⟩,⟨Z2300,(R Z5774 u114 114),Z2300,Z2300⟩,⟨Z3378,Z7218,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7521,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4567 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u102 102),(R Z5482 u114 114),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2547 121),Z6762,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3833,(R (R Z7693 u28 28) u108 108),(R Z269 u14 14)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z4772 u86 86),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5591,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2745,(R Z6859 u108 108),Z2745,Z2745⟩⟩,⟨⟨(R u26 Z450 26),(R Z4203 u86 86),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1364 u28 28),(R Z4877 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5693 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3079,(R (R Z6997 u28 28) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u78 Z632 78),Z4404,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1582,(R (R Z5271 u86 86) u114 114),Z1582,Z1582⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5824 u114 114) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7550,(R u1 Z42 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4627 u114 114),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u107 Z1808 107),Z5502,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2634,(R Z6796 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R (R Z7750 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4807 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5612,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),Z6885,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4236 u86 86),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,Z4897,Z1384,Z1384⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5725 u102 102),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),Z7082,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4448 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,(R (R Z5298 u86 86) u114 114),Z1603,Z1603⟩,⟨(R Z2427 u43 43),(R Z5848 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4660 u117 117),Z943,Z943⟩,⟨Z1832,(R Z5528 u117 117),Z1832,Z1832⟩,⟨Z2657,Z6812,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z3971,Z7801,(R u7 Z340 7)⟩,⟨Z1182,(R Z4827 u102 102),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5643 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z6917,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z551,Z4330,Z551,Z551⟩,⟨(R Z1445 u84 84),(R Z5228 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2241 107),(R Z5745 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4482,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5429,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u107 Z2446 107),Z6713,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3564,(R Z7419 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7506,(R u1 Z12 1)⟩,⟨(R u78 Z797 78),(R Z4534 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1723,(R Z5459 u102 102),Z1723,Z1723⟩,⟨(R (R Z2504 u110 110) u128 128),Z6749,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3801,(R (R Z7648 u28 28) u108 108),(R Z192 u84 84)⟩,⟨(R (R u20 Z992 20) u28 28),Z4706,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1867,(R (R Z5573 u114 114) u117 117),Z1867,Z1867⟩,⟨(R u120 Z2697 120),(R Z6841 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4028 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z4853 u102 102) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6958,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4376,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1557,(R Z5256 u86 86),Z1557,Z1557⟩,⟨Z2313,(R Z5779 u117 117),Z2313,Z2313⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7527 u28 28) u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4576 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5487,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2576,Z6768,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R Z7708 u108 108),(R u7 Z306 7)⟩,⟨Z1088,(R Z4777 u86 86),Z1088,Z1088⟩,⟨Z1925,Z5597,Z1925,Z1925⟩,⟨Z2840,Z6864,Z2840,Z2840⟩⟩,⟨⟨(R Z462 u14 14),(R Z4214 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1368,Z4882,Z1368,Z1368⟩,⟨Z2145,(R Z5698 u117 117),Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7012 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4415,Z651,Z651⟩,⟨Z1586,(R Z5276 u86 86),Z1586,Z1586⟩,⟨(R u62 Z2356 62),Z5830,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,Z7320,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7561 u108 108),(R u65 Z62 65)⟩,⟨(R u26 Z882 26),(R Z4635 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨Z2642,Z6800,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R (R Z7759 u28 28) u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z4813,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5626 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2910 120),Z6889,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z522,(R Z4246 u86 86),Z522,Z522⟩,⟨Z1390,(R Z5210 u86 86),Z1390,Z1390⟩,⟨(R u107 Z2226 107),(R Z5730 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3254,Z7093,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z719 7),(R Z4455 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R Z5303 u86 86) u117 117),Z1614,Z1614⟩,⟨Z2431,(R Z5855 u114 114),Z2431,Z2431⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R Z7595 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),Z4671,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1836,(R Z5534 u102 102),Z1836,Z1836⟩,⟨Z2661,Z6816,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),Z3990,Z7811,(R u7 Z344 7)⟩,⟨Z1196,(R Z4832 u114 114),Z1196,Z1196⟩,⟨Z2032,(R Z5649 u117 117),Z2032,Z2032⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z559,Z4340,Z559,Z559⟩,⟨Z1464,(R Z5233 u86 86),Z1464,Z1464⟩,⟨Z2256,(R Z5752 u102 102),Z2256,Z2256⟩,⟨Z3328,Z7158,Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4489 u114 114),Z758,Z758⟩,⟨(R u1 Z1668 1),Z5435,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2456,Z6718,Z2456,Z2456⟩,⟨Z3570,(R (R Z7449 u28 28) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7512 u28 28),(R u1 Z16 1)⟩,⟨Z801,Z4558,Z801,Z801⟩,⟨Z1729,Z5465,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,Z7655,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4716 u117 117),Z1023,Z1023⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6846 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4036 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4858 u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2105 u43 43),(R Z5683 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4390,Z599,Z599⟩,⟨Z1563,(R (R Z5261 u86 86) u102 102),Z1563,Z1563⟩,⟨Z2320,(R Z5785 u117 117),Z2320,Z2320⟩,⟨Z3412,Z7264,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7539,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4584,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),Z6782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3859,Z7720,(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4782 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1935,(R (R Z5602 u102 102) u114 114),Z1935,Z1935⟩,⟨(R Z2850 u56 56),Z6868,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4223 u86 86),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1373,Z4887,Z1373,Z1373⟩,⟨Z2154,Z5707,Z2154,Z2154⟩,⟨(R (R Z3121 u108 108) u122 122),Z7025,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u78 Z689 78),Z4422,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1591,(R (R Z5288 u86 86) u117 117),Z1591,Z1591⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3447,Z7334,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7565,(R u65 Z66 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z4647,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨Z2646,Z6804,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),Z3881,Z7771,(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z4818,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5631,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u118 Z2917 118) 120),Z6893,(R u120 (R u118 Z2917 118) 120),(R u120 (R u118 Z2917 118) 120)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4251 u86 86),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1426,(R Z5215 u86 86),Z1426,Z1426⟩,⟨(R u107 Z2233 107),(R (R Z5734 u102 102) u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7100,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R (R Z5309 u86 86) u117 117),Z1637,Z1637⟩,⟨Z2435,(R Z5862 u114 114),Z2435,Z2435⟩,⟨Z3524,Z7402,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3760,Z7612,(R u20 Z153 20)⟩,⟨Z969,(R (R Z4679 u114 114) u117 117),Z969,Z969⟩,⟨Z1845,Z5543,Z1845,Z1845⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z3998,Z7817,(R u71 Z364 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z4837,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2053 u56 56),(R Z5656 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),Z6934,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4346 u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1472 u30 30),(R Z5239 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2260,(R Z5764 u117 117),Z2260,Z2260⟩,⟨Z3341,(R Z7198 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z779 u14 14),Z4494,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5443 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6724,Z2463,Z2463⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7517,(R u65 Z21 65)⟩,⟨Z809,Z4563,Z809,Z809⟩,⟨Z1735,(R Z5469 u117 117),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6758,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,Z7673,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z4732,Z1049,Z1049⟩,⟨Z1894,Z5586,Z1894,Z1894⟩,⟨(R Z2740 u54 54),(R Z6852 u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4194 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z4864 u117 117),Z1358,Z1358⟩,⟨(R u121 Z2119 121),Z5688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6986,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z625,Z4396,Z625,Z625⟩,⟨Z1574,(R (R Z5266 u86 86) u102 102),Z1574,Z1574⟩,⟨Z2339,(R Z5819 u117 117),Z2339,Z2339⟩,⟨Z3422,(R Z7274 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7544,(R u1 Z38 1)⟩,⟨Z859,Z4621,Z859,Z859⟩,⟨(R u107 Z1796 107),(R Z5497 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2619,(R Z6789 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R Z7736 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4802 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1948 u54 54),(R Z5607 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u120 Z2859 120),(R Z6878 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4228 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1377,(R Z4892 u114 114),Z1377,Z1377⟩,⟨(R Z2161 u58 58),(R Z5712 u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7040,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4439,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1598,(R Z5293 u86 86),Z1598,Z1598⟩,⟨Z2409,(R Z5842 u114 114),Z2409,Z2409⟩,⟨Z3471,Z7338,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7582,(R u65 Z70 65)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z3885,Z7784,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z4822 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5638 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),(R Z6897 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z546,Z4318,Z546,Z546⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5221 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R (R Z5739 u102 102) u114 114) u117 117),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),Z4473,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5421,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u107 Z2440 107),(R Z5871 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,Z7408,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z163,Z3776,Z7622,Z163⟩,⟨(R u20 Z976 20),(R Z4688 u114 114),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R u20 Z2670 20),(R Z6829 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4006 u102 102),(R Z7828 u108 108),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4842,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2061,(R Z5661 u102 102),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z6949 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,(R Z4354 u117 117),Z577,Z577⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5243 u86 86) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2264 u43 43),Z5769,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,(R Z7205 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z785 78),Z4511,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1700 65),(R Z5448 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),Z6735,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,Z7496,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z7501,(R u1 Z5 1)⟩,⟨Z794,(R Z4528 u102 102),Z794,Z794⟩,⟨Z1713,(R Z5456 u102 102),Z1713,Z1713⟩,⟨Z2489,Z6743,Z2489,Z2489⟩⟩,⟨⟨Z189,Z3784,Z7637,Z189⟩,⟨(R u20 Z986 20),(R Z4696 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1863,(R Z5566 u114 114),Z1863,Z1863⟩,⟨(R u20 Z2681 20),(R Z6835 u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4022,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z4848,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2075 120),Z5667,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3022 57),Z6954,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z586,Z4367,Z586,Z586⟩,⟨Z1554,(R Z5251 u86 86),Z1554,Z1554⟩,⟨Z2302,(R (R Z5775 u114 114) u117 117),Z2302,Z2302⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7523 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4568 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5483,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u121 Z2548 121),Z6765,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3835,(R Z7694 u28 28),(R (R Z296 u86 86) u102 102)⟩,⟨Z1077,(R (R Z4773 u86 86) u102 102),Z1077,Z1077⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5592 u114 114),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2825,Z6861,Z2825,Z2825⟩⟩,⟨⟨Z455,(R Z4206 u86 86),Z455,Z455⟩,⟨(R Z1365 u28 28),Z4878,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,(R (R Z5694 u114 114) u117 117),Z2136,Z2136⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6998 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4407 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1583,(R Z5272 u86 86),Z1583,Z1583⟩,⟨(R Z2347 u125 125),(R Z5826 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,Z7552,(R u1 Z43 1)⟩,⟨(R u20 Z877 20),(R Z4628 u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1814,(R Z5504 u117 117),Z1814,Z1814⟩,⟨Z2635,Z6797,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R (R Z7755 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z4808,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z5613 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u118 Z2905 118) 120),Z6886,(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4237 u86 86) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1387,(R Z4899 u117 117),Z1387,Z1387⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5726 u102 102) u114 114),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4450,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,(R (R (R Z5299 u86 86) u114 114) u117 117),Z1604,Z1604⟩,⟨(R u107 Z2428 107),(R Z5849 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3506,(R (R Z7358 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7590 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z4666,Z956,Z956⟩,⟨Z1833,Z5530,Z1833,Z1833⟩,⟨Z2658,Z6813,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),(R Z3982 u86 86),(R Z7804 u108 108),(R u7 Z341 7)⟩,⟨Z1184,Z4828,Z1184,Z1184⟩,⟨(R u71 Z2022 71),Z5645,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),Z6918,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z553,Z4332,Z553,Z553⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5229 u86 86) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,(R Z5746 u102 102),Z2253,Z2253⟩,⟨Z3325,(R Z7148 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),Z4484,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨Z2451,Z6714,Z2451,Z2451⟩,⟨Z3566,Z7428,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7507,(R u1 Z13 1)⟩,⟨(R u78 Z798 78),(R (R Z4539 u102 102) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1724,(R (R Z5460 u102 102) u117 117),Z1724,Z1724⟩,⟨(R (R Z2505 u108 108) u128 128),Z6750,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z194,Z3803,(R Z7649 u28 28),Z194⟩,⟨(R (R u20 Z994 20) u28 28),Z4708,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1868 u108 108),(R Z5575 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2698 120),(R Z6842 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4030,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u90 90),(R Z4854 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6965,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4379 u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1558,(R Z5257 u86 86),Z1558,Z1558⟩,⟨Z2316,Z5781,Z2316,Z2316⟩,⟨Z3386,(R Z7251 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7529 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4581,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5488 u114 114),Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z6772,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3841,Z7713,(R u7 Z308 7)⟩,⟨(R Z1097 u30 30),(R (R Z4778 u86 86) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R Z5598 u102 102),Z1928,Z1928⟩,⟨Z2842,(R Z6865 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z467 78),(R Z4215 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1369,(R Z4883 u114 114),Z1369,Z1369⟩,⟨Z2147,Z5700,Z2147,Z2147⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7017,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4416,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1588,(R Z5285 u86 86),Z1588,Z1588⟩,⟨(R u62 Z2360 62),Z5831,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z7326,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z7562 u108 108),(R u65 Z63 65)⟩,⟨(R u26 Z884 26),Z4642,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1821,(R Z5510 u102 102),Z1821,Z1821⟩,⟨Z2643,Z6801,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R (R Z7764 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z4814,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5627,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2911 120),Z6890,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4247 u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1391,(R (R Z5211 u86 86) u102 102),Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R Z5731 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3256,Z7096,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5305 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z5856 u114 114),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3515,Z7399,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z4674 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,(R Z5535 u102 102),Z1837,Z1837⟩,⟨Z2662,Z6817,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z3992,(R Z7812 u108 108),(R u71 Z361 71)⟩,⟨(R u20 Z1199 20),Z4833,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2041,Z5652,Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z6925,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,Z4342,Z561,Z561⟩,⟨(R Z1469 u30 30),(R Z5235 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,Z5761,Z2257,Z2257⟩,⟨Z3333,(R Z7163 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z768,(R Z4490 u114 114),Z768,Z768⟩,⟨(R u1 Z1669 1),(R Z5437 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2458,Z6719,Z2458,Z2458⟩,⟨Z3572,Z7455,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7514,(R u1 Z18 1)⟩,⟨Z802,Z4559,Z802,Z802⟩,⟨Z1731,Z5466,Z1731,Z1731⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7657,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z4719 u117 117),Z1032,Z1032⟩,⟨Z1879,Z5580,Z1879,Z1879⟩,⟨Z2731,(R Z6847 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z427 65),Z4042,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4860,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3055 121),Z6976,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z615,Z4391,Z615,Z615⟩,⟨Z1564,(R (R (R Z5262 u86 86) u102 102) u114 114),Z1564,Z1564⟩,⟨Z2332,Z5788,Z2332,Z2332⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7541,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4585,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),Z5493,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R Z7723 u108 108),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4783 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,(R Z5603 u102 102),Z1937,Z1937⟩,⟨(R u120 Z2856 120),(R Z6870 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4224 u86 86),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1374,Z4888,Z1374,Z1374⟩,⟨(R Z2157 u58 58),(R Z5709 u102 102),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7026,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4426 u102 102),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1592,(R Z5290 u86 86),Z1592,Z1592⟩,⟨Z2403,(R Z5838 u114 114),Z2403,Z2403⟩,⟨Z3449,Z7335,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7567,(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4650 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1825,(R Z5517 u117 117),Z1825,Z1825⟩,⟨Z2647,Z6805,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z333 71),Z3882,(R Z7772 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z4819,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5632 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u118 Z2920 118) 120),Z6894,(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩⟩,⟨⟨(R u107 Z535 107),Z4314,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1427,(R (R Z5216 u86 86) u114 114),Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R Z5736 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7103 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4469 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z5312 u86 86),Z1638,Z1638⟩,⟨Z2437,(R Z5864 u117 117),Z2437,Z2437⟩,⟨Z3527,Z7403,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3762,Z7613,(R u20 Z158 20)⟩,⟨(R u20 Z971 20),(R (R Z4680 u114 114) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1847,Z5544,Z1847,Z1847⟩,⟨Z2666,Z6822,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),Z3999,Z7822,(R u71 Z365 71)⟩,⟨Z1235,(R Z4838 u102 102),Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R (R Z5657 u102 102) u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),Z6946,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z573,(R Z4348 u114 114),Z573,Z573⟩,⟨Z1485,(R Z5240 u86 86),Z1485,Z1485⟩,⟨Z2261,Z5766,Z2261,Z2261⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨(R Z780 u14 14),Z4506,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,(R Z6727 u108 108),Z2467,Z2467⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7518 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z5471,Z1740,Z1740⟩,⟨(R u57 Z2522 57),Z6759,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,Z7675,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u86 86),(R Z4769 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1897,(R Z5587 u102 102),Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z6855,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z436,(R Z4195 u86 86),Z436,Z436⟩,⟨Z1359,Z4866,Z1359,Z1359⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),Z6990,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4399 u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1579,(R (R Z5267 u86 86) u102 102),Z1579,Z1579⟩,⟨(R (R Z2342 u110 110) u125 125),Z5821,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3424,Z7276,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7545,(R u1 Z39 1)⟩,⟨Z864,Z4624,Z864,Z864⟩,⟨Z1797,(R Z5498 u114 114),Z1797,Z1797⟩,⟨Z2620,Z6793,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R (R Z7737 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z4803,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1949 u54 54),Z5609,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u120 Z2860 120),(R Z6879 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z493,(R (R Z4231 u86 86) u114 114),Z493,Z493⟩,⟨Z1378,(R Z4893 u114 114),Z1378,Z1378⟩,⟨(R Z2162 u58 58),(R (R Z5713 u102 102) u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7043 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4443,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1600,(R (R Z5294 u86 86) u117 117),Z1600,Z1600⟩,⟨Z2417,(R Z5843 u117 117),Z2417,Z2417⟩,⟨Z3472,Z7340,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7583,(R u65 Z71 65)⟩,⟨(R u20 Z922 20),Z4656,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1829,Z5524,Z1829,Z1829⟩,⟨Z2652,Z6809,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z3886,(R Z7787 u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z4824,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R (R Z5639 u114 114) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4319,Z547,Z547⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5223 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5741 u102 102) u114 114),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3318,(R (R Z7133 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z4474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5424,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2441,(R Z6363 u28 28),Z2441,Z2441⟩,⟨Z3533,Z7410,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z180,Z3778,(R Z7623 u108 108),Z180⟩,⟨(R u20 Z977 20),(R Z4690 u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1854,Z5559,Z1854,Z1854⟩,⟨Z2674,Z6830,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),Z4010,(R Z7833 u108 108),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z4843 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2062 120),(R Z5662 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6950,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z578,(R Z4356 u117 117),Z578,Z578⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5245 u86 86),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2266 u43 43),(R Z5770 u117 117),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3372,Z7207,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z787 78),(R Z4514 u102 102),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1701 65),(R Z5450 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6737,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,(R Z7497 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R Z7502 u28 28),(R u1 Z6 1)⟩,⟨(R u78 Z795 78),(R (R Z4530 u102 102) u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1718,(R Z5457 u102 102),Z1718,Z1718⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6744 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3786,Z7641,(R Z190 u84 84)⟩,⟨(R u20 Z989 20),Z4702,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1865 u108 108),Z5570,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u20 Z2682 20),Z6837,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z4849 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2076 120),(R Z5668 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3029 57),Z6956,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z589,Z4370,Z589,Z589⟩,⟨Z1555,(R (R Z5252 u86 86) u114 114),Z1555,Z1555⟩,⟨Z2304,(R Z5777 u114 114),Z2304,Z2304⟩,⟨Z3382,(R Z7223 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z830 1),Z4570,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1762 u114 114),(R Z5484 u117 117),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6766,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩⟩,⟨⟨(R u7 Z302 7),Z3837,(R Z7695 u28 28),(R u7 Z302 7)⟩,⟨Z1079,(R Z4774 u86 86),Z1079,Z1079⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5594 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2836,Z6862,Z2836,Z2836⟩⟩,⟨⟨(R u26 Z456 26),(R Z4208 u86 86),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1366 u28 28),(R Z4879 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2140,(R Z5696 u114 114),Z2140,Z2140⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7003,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R Z4408 u117 117),Z641,Z641⟩,⟨Z1584,(R (R Z5273 u86 86) u117 117),Z1584,Z1584⟩,⟨(R u62 Z2351 62),(R Z5827 u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,Z7308,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R Z7557 u108 108),(R u1 Z44 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4630,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1818,(R Z5505 u117 117),Z1818,Z1818⟩,⟨Z2637,Z6798,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R Z7756 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z4809 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u118 Z2907 118) 120),Z6887,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4239 u86 86) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1388,(R Z4900 u117 117),Z1388,Z1388⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5727 u102 102),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),Z7087,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4452,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1605,(R (R Z5301 u86 86) u114 114),Z1605,Z1605⟩,⟨Z2429,Z5852,Z2429,Z2429⟩,⟨Z3509,(R Z7359 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,(R Z7591 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4668,Z958,Z958⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨Z2659,(R Z6814 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),(R Z3983 u86 86),Z7806,(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),Z4830,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2023 71),Z5646,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z6919,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z555,Z4338,Z555,Z555⟩,⟨Z1447,(R Z5230 u86 86),Z1447,Z1447⟩,⟨Z2254,(R (R Z5748 u102 102) u117 117),Z2254,Z2254⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),Z4486,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5432 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3568,Z7431,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7509,(R u1 Z14 1)⟩,⟨(R u78 Z799 78),(R Z4546 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1725,(R Z5462 u102 102),Z1725,Z1725⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6751,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R Z7650 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4714 u117 117),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1869 u108 108),(R Z5576 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2700,(R (R Z6844 u28 28) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z415 65),(R Z4033 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z4855 u102 102) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),(R Z5681 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6971,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4382,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1560,(R (R Z5258 u86 86) u102 102),Z1560,Z1560⟩,⟨Z2318,Z5782,Z2318,Z2318⟩,⟨Z3388,(R (R Z7253 u28 28) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7530 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4582,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R (R Z2582 u54 54) u58 58),Z6779,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R Z7714 u108 108),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4779 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1929,(R Z5600 u102 102),Z1929,Z1929⟩,⟨Z2843,Z6866,Z2843,Z2843⟩⟩,⟨⟨Z470,(R Z4216 u86 86),Z470,Z470⟩,⟨Z1370,Z4884,Z1370,Z1370⟩,⟨Z2149,(R Z5703 u117 117),Z2149,Z2149⟩,⟨(R (R Z3119 u122 122) u128 128),Z7022,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1589,(R (R Z5286 u86 86) u114 114),Z1589,Z1589⟩,⟨(R u62 Z2362 62),(R Z5833 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z7332,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7563 u108 108),(R u65 Z64 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4644,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1822,Z5514,Z1822,Z1822⟩,⟨Z2644,(R Z6802 u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R Z7768 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z4815 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5628 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2914 120),(R Z6891 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z525,(R Z4248 u86 86),Z525,Z525⟩,⟨Z1392,(R Z5212 u86 86),Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R (R Z5732 u102 102) u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3257,(R Z7097 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5306 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R (R Z5858 u114 114) u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3519,Z7400,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z4675 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,(R (R Z5536 u102 102) u114 114),Z1838,Z1838⟩,⟨Z2663,Z6818,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z3995,(R Z7813 u108 108),(R u71 Z362 71)⟩,⟨(R u120 Z1217 120),(R Z4834 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2045,(R Z5653 u102 102),Z2045,Z2045⟩,⟨(R (R u57 Z2948 57) u58 58),Z6926,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z564,Z4343,Z564,Z564⟩,⟨(R Z1470 u30 30),(R (R Z5236 u86 86) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,(R Z5762 u114 114),Z2258,Z2258⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩,⟨⟨Z777,(R Z4491 u114 114),Z777,Z777⟩,⟨(R u1 Z1672 1),Z5438,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z6720,Z2459,Z2459⟩,⟨Z3574,Z7474,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7515,(R u65 Z19 65)⟩,⟨Z803,Z4560,Z803,Z803⟩,⟨Z1732,(R Z5467 u114 114),Z1732,Z1732⟩,⟨(R u57 Z2515 57),Z6756,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3820,(R Z7663 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z4720 u117 117),Z1044,Z1044⟩,⟨Z1885,(R Z5582 u117 117),Z1885,Z1885⟩,⟨Z2735,Z6849,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4044,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z4862 u114 114),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5686,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6979,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4392,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1566,(R (R Z5263 u86 86) u102 102),Z1566,Z1566⟩,⟨Z2334,(R Z5817 u114 114),Z2334,Z2334⟩,⟨Z3415,Z7270,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7542 u108 108),Z35⟩,⟨(R u65 Z854 65),Z4586,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5494 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,Z6785,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7734 u28 28),(R u7 Z317 7)⟩,⟨Z1129,Z4800,Z1129,Z1129⟩,⟨Z1939,(R (R Z5604 u102 102) u117 117),Z1939,Z1939⟩,⟨(R u120 Z2857 120),(R Z6874 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z481,(R Z4226 u86 86),Z481,Z481⟩,⟨Z1375,(R Z4889 u114 114),Z1375,Z1375⟩,⟨(R Z2159 u58 58),(R Z5710 u102 102),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7038,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4430,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1595,(R Z5291 u86 86),Z1595,Z1595⟩,⟨Z2404,(R (R Z5839 u114 114) u117 117),Z2404,Z2404⟩,⟨Z3469,Z7336,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4651 u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1826,Z5519,Z1826,Z1826⟩,⟨Z2648,Z6806,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3883,Z7777,Z334⟩,⟨(R u71 Z1169 71),(R Z4820 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5633,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2923 120),Z6895,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u107 Z538 107),Z4315,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1430,(R (R Z5218 u86 86) u117 117),Z1430,Z1430⟩,⟨(R u107 Z2235 107),(R Z5737 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7115,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4471 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5419,Z1640,Z1640⟩,⟨(R u107 Z2438 107),(R Z5865 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,Z7404,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3763,(R Z7614 u108 108),(R u20 Z160 20)⟩,⟨(R u20 Z973 20),(R Z4686 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1848,(R Z5545 u114 114),Z1848,Z1848⟩,⟨Z2668,Z6823,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z4000,(R Z7823 u108 108),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4839,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2055 u56 56),(R Z5658 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6947,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,Z4350,Z574,Z574⟩,⟨Z1487,(R (R Z5241 u86 86) u114 114),Z1487,Z1487⟩,⟨Z2262,Z5767,Z2262,Z2262⟩,⟨Z3353,Z7203,Z3353,Z3353⟩⟩,⟨⟨(R Z782 u14 14),Z4508,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2469,Z6733,Z2469,Z2469⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7519,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z4565 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z5472,Z1753,Z1753⟩,⟨(R u57 Z2524 57),(R Z6760 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,Z3825,Z7676,Z247⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z4770 u86 86),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1908,Z5588,Z1908,Z1908⟩,⟨(R Z2743 u54 54),Z6856,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z440,(R Z4196 u86 86),Z440,Z440⟩,⟨(R Z1362 u28 28),Z4867,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5691,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4400 u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1580,(R Z5269 u86 86),Z1580,Z1580⟩,⟨(R (R Z2344 u110 110) u125 125),Z5822,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3425,(R Z7279 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7547,(R u1 Z40 1)⟩,⟨(R u26 Z869 26),(R Z4625 u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u107 Z1799 107),(R Z5499 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2623,Z6794,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7739 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z4805,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5610,Z1977,Z1977⟩,⟨Z2868,(R Z6880 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z499,(R (R Z4232 u86 86) u114 114),Z499,Z499⟩,⟨Z1379,(R Z4894 u117 117),Z1379,Z1379⟩,⟨Z2171,(R Z5715 u102 102),Z2171,Z2171⟩,⟨Z3211,(R Z7049 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4446 u114 114),Z705,Z705⟩,⟨Z1601,(R Z5296 u86 86),Z1601,Z1601⟩,⟨(R Z2423 u43 43),Z5845,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7584 u108 108),Z88⟩,⟨(R u20 Z924 20),(R Z4658 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨Z2655,Z6810,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),Z3895,Z7798,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z4825,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z5641 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6899,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,Z4321,Z548,Z548⟩,⟨(R Z1443 u90 90),(R Z5225 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5742 u102 102) u114 114),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),Z4475,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5425 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2443,Z6371,Z2443,Z2443⟩,⟨Z3534,Z7412,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z182,Z3780,(R Z7633 u28 28),Z182⟩,⟨(R u20 Z980 20),(R Z4691 u114 114),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1856,(R Z5560 u114 114),Z1856,Z1856⟩,⟨(R u20 Z2675 20),Z6831,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4012,(R Z7844 u108 108),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z4844,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2064 120),Z5664,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨Z580,Z4362,Z580,Z580⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5247 u86 86) u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z5772,Z2295,Z2295⟩,⟨Z3373,(R Z7211 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z788 78),(R Z4515 u102 102),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2478 u64 64),(R Z6738 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3596,Z7498,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7504,(R u1 Z7 1)⟩,⟨(R u78 Z796 78),(R (R Z4531 u102 102) u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1720,(R (R Z5458 u102 102) u114 114),Z1720,Z1720⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6748,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3787,(R Z7646 u28 28),(R Z191 u84 84)⟩,⟨(R (R u20 Z991 20) u28 28),Z4704,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1866 u108 108),(R Z5572 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u20 Z2686 20),(R Z6839 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4027 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z4851 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u102 102),Z5670,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),Z6957,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4371,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1556,(R (R Z5254 u86 86) u117 117),Z1556,Z1556⟩,⟨Z2310,(R Z5778 u114 114),Z2310,Z2310⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,(R Z7526 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4575 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5486,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2564,Z6767,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z304 7),Z3839,Z7705,(R u7 Z304 7)⟩,⟨Z1082,(R Z4776 u86 86),Z1082,Z1082⟩,⟨(R Z1923 u117 117),Z5596,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6863,Z2839,Z2839⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4211 u86 86) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1367,Z4881,Z1367,Z1367⟩,⟨Z2141,(R Z5697 u114 114),Z2141,Z2141⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7010,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨Z1585,(R Z5275 u86 86),Z1585,Z1585⟩,⟨(R u62 Z2354 62),(R Z5828 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z7314,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7558,(R u1 Z45 1)⟩,⟨(R u26 Z881 26),Z4632,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨Z2640,Z6799,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R Z7757 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z4812,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5616,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u118 Z2908 118) 120),Z6888,(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4240 u86 86) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5728 u102 102) u117 117),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7091 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4454 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R Z5302 u86 86) u114 114),Z1606,Z1606⟩,⟨Z2430,(R (R Z5853 u114 114) u117 117),Z2430,Z2430⟩,⟨Z3510,Z7364,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z4670,Z961,Z961⟩,⟨Z1835,(R Z5532 u102 102),Z1835,Z1835⟩,⟨Z2660,Z6815,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z343 7),(R Z3984 u86 86),(R Z7808 u108 108),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),Z4831,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2030,(R Z5648 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,Z4339,Z557,Z557⟩,⟨Z1461,(R (R Z5231 u86 86) u117 117),Z1461,Z1461⟩,⟨Z2255,(R (R Z5749 u102 102) u117 117),Z2255,Z2255⟩,⟨Z3327,(R Z7154 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z754,Z4487,Z754,Z754⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z6717,Z2455,Z2455⟩,⟨Z3569,(R Z7447 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7510,(R u1 Z15 1)⟩,⟨(R u78 Z800 78),(R Z4548 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1726,(R Z5463 u102 102),Z1726,Z1726⟩,⟨Z2507,Z6752,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,Z7654,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4715 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1870 u108 108),(R Z5577 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2709 120),(R Z6845 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4034 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4857 u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z5682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6972 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4384,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1562,(R (R Z5260 u86 86) u102 102),Z1562,Z1562⟩,⟨Z2319,(R Z5784 u117 117),Z2319,Z2319⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R Z7535 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4583,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R Z5490 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2584 u58 58),Z6780,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3858,(R Z7719 u108 108),(R u7 Z310 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4780 u86 86) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,(R Z5601 u102 102),Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6867,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4222 u86 86),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1372,(R Z4885 u117 117),Z1372,Z1372⟩,⟨Z2151,(R Z5704 u117 117),Z2151,Z2151⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7023 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4419,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,(R Z5287 u86 86),Z1590,Z1590⟩,⟨(R u62 Z2365 62),(R Z5834 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7333 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z7564,(R u65 Z65 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z4646,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1823,(R Z5515 u114 114),Z1823,Z1823⟩,⟨Z2645,Z6803,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),Z3880,Z7769,(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z4816,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u118 Z2916 118) 120),Z6892,(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4250 u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1393,(R Z5214 u86 86),Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R Z5733 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7098,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5308 u86 86) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R (R Z5859 u114 114) u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3522,(R Z7401 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7608 u108 108),Z141⟩,⟨(R Z968 u84 84),(R Z4676 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1841,(R Z5540 u102 102),Z1841,Z1841⟩,⟨Z2664,(R Z6819 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z3996,(R Z7814 u108 108),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z4836,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2052,(R Z5655 u102 102),Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4344,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1471 u30 30),(R Z5237 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2259,Z5763,Z2259,Z2259⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z778,(R Z4492 u114 114),Z778,Z778⟩,⟨(R u65 Z1689 65),(R Z5439 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6723,Z2461,Z2461⟩,⟨Z3575,Z7490,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7516,(R u65 Z20 65)⟩,⟨Z804,Z4562,Z804,Z804⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨(R u57 Z2516 57),Z6757,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,Z7665,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1048,Z4730,Z1048,Z1048⟩,⟨Z1893,(R Z5583 u117 117),Z1893,Z1893⟩,⟨Z2738,Z6850,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z430 65),Z4046,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z4863,Z1352,Z1352⟩,⟨(R u121 Z2117 121),(R Z5687 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z6980,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4394,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1568,(R (R (R Z5264 u86 86) u102 102) u117 117),Z1568,Z1568⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3417,Z7273,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7543,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4587,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R (R Z5495 u114 114) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2618,Z6786,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R Z7735 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z4801,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1945 u54 54),(R Z5606 u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u120 Z2858 120),Z6876,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4227 u86 86),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1376,(R (R Z4890 u114 114) u117 117),Z1376,Z1376⟩,⟨(R Z2160 u58 58),(R (R Z5711 u102 102) u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7039,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4431,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1597,(R (R Z5292 u86 86) u114 114),Z1597,Z1597⟩,⟨Z2405,(R Z5841 u114 114),Z2405,Z2405⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,Z7581,(R u65 Z69 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z4652 u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1827,(R Z5521 u102 102),Z1827,Z1827⟩,⟨Z2649,Z6807,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z335 7),Z3884,(R Z7778 u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z4821,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 Z2929 120) u128 128),Z6896,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨Z540,Z4316,Z540,Z540⟩,⟨Z1439,(R Z5220 u86 86),Z1439,Z1439⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5738 u102 102) u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3263 u125 125),(R Z7128 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4472 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5420 u102 102),Z1649,Z1649⟩,⟨(R u107 Z2439 107),Z5868,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3530,(R Z7407 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3775,Z7616,(R u20 Z161 20)⟩,⟨(R u20 Z974 20),(R Z4687 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1850,Z5546,Z1850,Z1850⟩,⟨Z2669,Z6826,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),Z4002,Z7825,(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4841,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2056 u56 56),(R (R Z5659 u102 102) u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),Z6948,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,Z4352,Z575,Z575⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5242 u86 86),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2263 u43 43),(R Z5768 u114 114),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3355,Z7204,Z3355,Z3355⟩⟩,⟨⟨Z783,Z4510,Z783,Z783⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6734,Z2472,Z2472⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7520,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4566 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5481,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u57 Z2525 57),Z6761,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z7691 u28 28),(R Z268 u14 14)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z4771 u86 86),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R Z1919 u102 102),Z5590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2744 u54 54),Z6858,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z444,(R Z4199 u86 86),Z444,Z444⟩,⟨(R Z1363 u28 28),Z4876,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5692,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z6995 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z631 78),Z4402,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1581,(R Z5270 u86 86),Z1581,Z1581⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5823 u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3427,(R Z7283 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7548 u108 108),(R u1 Z41 1)⟩,⟨(R u26 Z873 26),(R Z4626 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1805 107),Z5501,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z4806,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z5611 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z6884,Z2869,Z2869⟩⟩,⟨⟨Z514,(R Z4235 u86 86),Z514,Z514⟩,⟨Z1381,Z4896,Z1381,Z1381⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5716 u102 102),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3231,(R Z7078 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R Z4447 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1602,(R Z5297 u86 86),Z1602,Z1602⟩,⟨(R Z2426 u43 43),Z5846,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3503,(R Z7353 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7586,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z926 20),(R Z4659 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,(R Z5526 u114 114),Z1831,Z1831⟩,⟨Z2656,Z6811,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),Z3966,(R Z7799 u108 108),(R u7 Z339 7)⟩,⟨Z1177,Z4826,Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R Z5642 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,Z4322,Z550,Z550⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5227 u86 86),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5743 u102 102) u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),Z4476,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u128 128),Z5426,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u107 Z2444 107),Z6611,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3563,Z7416,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z185,Z3782,Z7634,Z185⟩,⟨(R u20 Z982 20),(R Z4692 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1857,(R Z5562 u117 117),Z1857,Z1857⟩,⟨(R u20 Z2676 20),Z6832,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z386,Z4018,Z386,Z386⟩,⟨(R u57 Z1254 57),(R Z4845 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2073 120),Z5665,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3019 57),Z6952,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z583,Z4364,Z583,Z583⟩,⟨(R Z1499 u125 125),(R Z5248 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2296,Z5773,Z2296,Z2296⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨Z790,(R Z4516 u102 102),Z790,Z790⟩,⟨(R u65 Z1704 65),Z5453,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2479 u64 64),Z6740,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3608,Z7499,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40791 ok40791)
