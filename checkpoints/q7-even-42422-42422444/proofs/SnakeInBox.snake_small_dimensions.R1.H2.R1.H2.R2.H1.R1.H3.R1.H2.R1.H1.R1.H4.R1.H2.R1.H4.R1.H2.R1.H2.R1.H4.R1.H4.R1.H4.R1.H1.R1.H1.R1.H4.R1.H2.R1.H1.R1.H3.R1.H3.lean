import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 131953475846196) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 1044957168468213768) (lf 13624729795) (lf 13624729795)) (lf 127558718603428)) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 15637733541) (lf 8855355991966666555450) (lf 15637733541) (lf 15637733541)) (node (lf 8634058123378647646346) (lf 891795194289242132) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140203907735787)) (node (node (lf 14027202705) (lf 8264843990133075312664) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 9371954907919625748556) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7674737332057157451802) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 5682227753418909384712) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 7305766433879904206896) (lf 122060489244826) (lf 122060489244826)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8855401024664405458996) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 127552744226828) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599)) (node (node (lf 7527046286980976582794) (lf 14630469643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637880969) (lf 123159530176596) (lf 15637880969) (lf 15637880969)) (node (lf 112713499443340) (lf 107764488110100) (lf 112713499443340) (lf 112713499443340)) (lf 1974385)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 9371954912317672259668) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1044943975939096608) (lf 1761367) (lf 1761367)) (lf 17114587327)) (node (node (lf 8043618172539877081226) (lf 6863008545114027376684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 5682272789415183171592) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 1071964475802632260) (lf 140202833862871) (lf 140202833862871)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9372026952319524274228) (lf 12148056227) (lf 12148056227)) (node (lf 963883583311200390) (lf 7674566187574735667212) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175145191)) (node (node (lf 1433745) (lf 1144026463994478603) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 828753600967917590) (lf 16040730831) (lf 16040730831)) (lf 974947)) (node (node (lf 118209782161559) (lf 8043744270026546003992) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 8855446079352376918102) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8781505953182282924068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 10738704524) (lf 7896125292435443646508) (lf 10738704524) (lf 10738704524)) (node (lf 483381) (lf 7305631303900850290696) (lf 483381) (lf 483381)) (node (lf 6510338129) (lf 8781532989073698357310) (lf 6510338129) (lf 6510338129)) (lf 3522871))) (node (node (node (lf 1368199) (lf 963853892201398296) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 8634040096878999814198) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1071957875780075532) (lf 58829979623499) (lf 58829979623499)) (lf 129207851638955)) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 3020251173) (lf 139653278580836) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353741) (lf 8191246163922941165590) (lf 132506252353741) (lf 132506252353741)) (lf 8523800663)) (node (node (lf 18143619751945) (lf 94568469331996) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 9372026976508780085344) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120868889) (lf 7674737338654227218470) (lf 8120868889) (lf 8120868889)) (lf 3326221)) (node (node (lf 10671579287) (lf 7896026217641687826484) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 7231979435594699227144) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 1044946177512521798) (lf 15369789635) (lf 15369789635)) (lf 3440973)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 1008894837821505688) (lf 8265060178308352278580) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15235375299) (lf 720652908340871180) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 81000834017453136196747268) (lf 12214255627) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416508041) (lf 9372062984415078187066) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 882790193923571732) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994831)) (node (node (lf 1812111379) (lf 8264916047727113371672) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 9150666036628746534988) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 7305658338692754096160) (lf 14430134419) (lf 14430134419)) (lf 16712016057)) (node (node (lf 87421711769747) (lf 139648446742556) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 7674476113383164837896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1044943977012838448) (lf 1826911) (lf 1826911)) (lf 3326235))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8412697181293080428596) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 6272586616372495335436) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726941351)) (node (node (lf 385041) (lf 15301640203) (lf 385041) (lf 385041)) (node (lf 1044936279761125512) (lf 131955623329876) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465223) (lf 130854232637460) (lf 5436465223) (lf 5436465223)) (lf 1657386792661942320)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 8855473099850629562452) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 7305658340891777351716) (lf 5839052823) (lf 5839052823)) (lf 140203773386943)) (node (node (lf 2214830107) (lf 112161729380396) (lf 2214830107) (lf 2214830107)) (node (lf 1116994424628740248) (lf 7305586267904576503816) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122610245099679) (lf 127556637884486) (lf 122610245099679) (lf 122610245099679)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 828755799320117260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712081641)) (node (node (lf 1695883) (lf 1144030862041055243) (lf 1695883) (lf 1695883)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 882806692101259286) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 6715326495144419672198) (lf 9150548914451132366872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 9371999949413457674326) (lf 12550840499) (lf 12550840499)) (node (lf 5839167513) (lf 7305703377987562766374) (lf 5839167513) (lf 5839167513)) (lf 3482023)) (node (node (lf 4228128799) (lf 9150539918246993887276) (lf 4228128799) (lf 4228128799)) (node (lf 434205) (lf 828753600028393480) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 8781541996272953114686) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178821))) (node (node (node (lf 10268778629) (lf 810733703893778460) (lf 10268778629) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 9372062982216054931510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 7453376395475658784780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 129207784521898)) (node (node (lf 3288604689) (lf 1117015860944044039) (lf 3288604689) (lf 3288604689)) (node (lf 3288702989) (lf 139653412798566) (lf 3288702989) (lf 3288702989)) (node (lf 1080987069898670284) (lf 7010483408616565243930) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7986667575)) (node (node (lf 88520954929289) (lf 8264952078723155656732) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148162724) (lf 9371981942711529554020) (lf 12148162724) (lf 12148162724)) (node (lf 991257) (lf 891813892698193962) (lf 991257) (lf 991257)) (lf 3260687)) (node (node (lf 14966579351) (lf 7822257255745224917044) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298398) (lf 8781505937789120135176) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504007331) (lf 1071984267951456326) (lf 15504007331) (lf 15504007331)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8412670159695316156468) (lf 1335331) (lf 1335331)) (node (lf 5704884293) (lf 792710503452540940) (lf 5704884293) (lf 5704884293)) (lf 131407277777123)) (node (node (lf 112711552868493) (lf 13690830859) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 123158993305676) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104460) (lf 855771894291628052) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140203773452495)) (node (node (lf 14161207443) (lf 7896017195049270280216) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8634040113371674230868) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 891813892027105312) (lf 1744981) (lf 1744981)) (lf 1720444884563640414)) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 747672307484491784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 936853188446388286) (lf 69825364451415) (lf 69825364451415)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8855446060660679245876) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 7305604284502109274124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394278)) (node (node (lf 385031) (lf 16107044875) (lf 385031) (lf 385031)) (node (lf 58826892337187) (lf 123159664394326) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 936857579513495572) (lf 6375989323) (lf 6375989323)) (lf 132507192074417)) (node (node (lf 84023517438318590189256710) (lf 8265060162915189489688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369155862660497424) (lf 9150639019429028773972) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122609976533143) (lf 882806693040783396) (lf 122609976533143) (lf 122609976533143)) (lf 2089185)) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1044917586049024008) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699579551) (lf 127557308973136) (lf 140202699579551) (lf 140202699579551)) (lf 3178801))) (node (node (node (lf 882795696314450053) (lf 3441023) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12148056197) (lf 128655075131446) (lf 12148056197) (lf 12148056197)) (node (lf 663623) (lf 8781415867995595816972) (lf 663623) (lf 663623)) (lf 1630363545429098570)) (node (node (lf 1433759) (lf 1080981567373705302) (lf 1433759) (lf 1433759)) (node (lf 8633859947400709554314) (lf 128657893703776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 127555698081814) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 7896026205551422750854) (lf 8634085116382599184408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 9150593986731289870426) (lf 12282388643) (lf 12282388643)) (node (lf 991319) (lf 909828290939273254) (lf 991319) (lf 991319)) (lf 3227913)) (node (node (lf 6375596059) (lf 8634040091381441675308) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 855785093397463048) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101206689) (lf 1071984267414585406) (lf 15101206689) (lf 15101206689)) (lf 3260743))) (node (node (node (lf 106507) (lf 10470121500) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 119859250413626) (lf 12282355879) (lf 12282355879)) (node (lf 120410282221763) (lf 7674755338759085572108) (lf 120410282221763) (lf 120410282221763)) (lf 69826572574827)) (node (node (lf 10805715085) (lf 1117021359777448042) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 136355548954736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 7305649328194964455450) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130743)) (node (node (lf 87971199107208) (lf 8264979100320919928860) (lf 87971199107208) (lf 87971199107208)) (node (lf 11437512784544503578646) (lf 9150639029324633423974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1044939578563608618) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 10625473221738958618640) (lf 112162266251316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 7453376393276635529224) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1071984269562069086) (lf 1876069) (lf 1876069)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9371900851529957670964) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943859833552900) (lf 891789696731086860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777095)) (node (node (lf 112711552966797) (lf 14228217940) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637717129) (lf 136353133035596) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 999887084514967572) (lf 112713566560397) (lf 112713566560397)) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 7896026202248525037592) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 9150566961834990714964) (lf 16040468655) (lf 16040468655)) (node (lf 1745106) (lf 7305793446681575456800) (lf 1745106) (lf 1745106)) (lf 17114783983)) (node (node (lf 120409073868947) (lf 8855446047466539712540) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 936823494652624904) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195735) (lf 909834889216999492) (lf 123710025195735) (lf 123710025195735)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 9150620987438333214772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912925767) (lf 828750301761896460) (lf 6912925767) (lf 6912925767)) (lf 9076870067985174806694)) (node (node (lf 81605370723245044590002182) (lf 981896874993221643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 131955757547606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 828750302432985110) (lf 7449862223) (lf 7449862223)) (lf 16175145169)) (node (node (lf 100615582834835) (lf 8634031073187070640152) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 9372062998708729348180) (lf 11879686289) (lf 11879686289)) (node (lf 999917328870719638) (lf 1071957877390688292) (lf 999917328870719638) (lf 999917328870719638)) (lf 139654621692128)) (node (node (lf 87971467575436) (lf 131952938975276) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 7674539163777948139528) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371954918371161129118) (lf 7305793463174249873470) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309873))) (node (node (node (lf 319495) (lf 112159246352395) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 8265096208204882935862) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383241) (lf 891813890684928012) (lf 5436383241) (lf 5436383241)) (lf 13355938164155175485482)) (node (node (lf 1187857) (lf 1008926169741606923) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 7305793441184017317910) (lf 7584096337) (lf 7584096337)) (lf 8121147495)) (node (node (lf 1677910037) (lf 9150611964845915668504) (lf 1677910037) (lf 1677910037)) (node (lf 6863008549520194945170) (lf 8855473106447699329120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967253) (lf 1071957877524906022) (lf 8120967253) (lf 8120967253)) (lf 3195149)) (node (node (lf 10805829787) (lf 9150611975841031946284) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 936849886690279432) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7674755369545411149892) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 1155211) (lf 11543830572) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 1071984264059142156) (lf 129207314768067) (lf 129207314768067)) (lf 110621361578709332567834670)) (node (node (lf 11879456905) (lf 1144050654123114616) (lf 11879456905) (lf 11879456905)) (node (lf 95119165653132) (lf 8265105227498765598796) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 891813891624452122) (lf 6107603027) (lf 6107603027)) (lf 16577781975)) (node (node (lf 101165808427144) (lf 117658213859356) (lf 101165808427144) (lf 101165808427144)) (node (lf 105015777091735) (lf 9150666053121420951658) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 891813893100847152) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 123705863954589) (lf 123157382692916) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 7674755336560062316552) (lf 13356277955) (lf 13356277955)) (lf 195719848296484) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 136351522422836) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 1071984263790706696) (lf 14161600707) (lf 14161600707)) (lf 1044961022799544484)) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 8265096210403906191418) (lf 12416589991) (lf 12416589991)) (node (lf 8634058124478159274122) (lf 127553415331860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192090831)) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 8634103159368411021388) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1044949473094664218) (lf 14295916691) (lf 14295916691)) (lf 25233924214)) (node (node (lf 85232590831888008332066826) (lf 128653330300956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 5903588682303826657288) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 1044939578966261808) (lf 122060489179290) (lf 122060489179290)) (lf 3195163))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9150548929844295155764) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1071933684510261260) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567)) (node (node (lf 7527046286980775231620) (lf 14630871130) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 828759099600830600) (lf 125358553464916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968211596) (lf 108863999754260) (lf 114362968211596) (lf 114362968211596)) (lf 62129856716849)) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 8634103163766457532500) (lf 16040452263) (lf 16040452263)) (node (lf 6376054867) (lf 1044949473497317408) (lf 6376054867) (lf 6376054867)) (lf 140204310388959)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 5903633718300100444168) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 909835988728627270) (lf 123710025162911) (lf 123710025162911)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 112162400469046) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 828753600296828940) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712016103)) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7305658333195195957270) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 118208171532435) (lf 8265105198911463276568) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 9150593984532266614870) (lf 3691421747) (lf 3691421747)) (node (lf 6510272597) (lf 7674737337554715590692) (lf 6510272597) (lf 6510272597)) (lf 3293443)) (node (node (lf 1302559) (lf 8855355984270085161004) (lf 1302559) (lf 1302559)) (node (lf 483373) (lf 7674566185375712411656) (lf 483373) (lf 483373)) (node (lf 6510338081) (lf 7674737351848366751806) (lf 6510338081) (lf 6510338081)) (lf 3244351))) (node (node (node (lf 1630343) (lf 1008889888475185176) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 9150548930943806783542) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 7231979437793722482700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857656139978)) (node (node (lf 2214731785) (lf 1053965465221333003) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 128658296356966) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 1044943975268007958) (lf 123709085556881) (lf 123709085556881)) (lf 8523800631)) (node (node (lf 2214797333) (lf 7822194192156302082076) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 9372063005305799114848) (lf 101716973740197) (lf 101716973740197)) (node (lf 991329) (lf 1044943976341749798) (lf 991329) (lf 991329)) (lf 3162383)) (node (node (lf 12819095707) (lf 8264961099116549947444) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 7305766411889671651336) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 8191291226307494019142) (lf 15369789603) (lf 15369789603)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 8855355988668131672116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 738667307118788620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231)) (node (node (lf 112709673787525) (lf 12482723851) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637880999) (lf 116561923440716) (lf 15637880999) (lf 15637880999)) (node (lf 42336231399437) (lf 891797393312530452) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994799)) (node (node (lf 1812127763) (lf 9150359763266782461976) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 9372062994310682837068) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 7305676353091263610912) (lf 14698569923) (lf 14698569923)) (lf 136905708339384)) (node (node (lf 102815008792731) (lf 8265060165114212745244) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 675614712372822024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1071984266475061296) (lf 53332690034775) (lf 53332690034775)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8855419039062914973748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 828747003226963980) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191)) (node (node (lf 647185) (lf 15301959780) (lf 647185) (lf 647185)) (node (lf 1044936280432230536) (lf 136353669906516) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6376005711) (lf 882809985133166612) (lf 6376005711) (lf 6376005711)) (lf 202317723467824)) (node (node (lf 30238650343447) (lf 136349643374616) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672337) (lf 9150621005030519259220) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 7305676355290286866468) (lf 52232641372183) (lf 52232641372183)) (lf 1148553160883421374)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 7453160220494521352200) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 1071965575314260038) (lf 140202699612367) (lf 140202699612367)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 123157516910646) (lf 12148121765) (lf 12148121765)) (node (lf 5436399685) (lf 7010528436916257636364) (lf 5436399685) (lf 5436399685)) (lf 1117024664621465828)) (node (node (lf 1302663) (lf 981902375571374166) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 139652607492186) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 891813891356016662) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 9371909843336049639448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 9372026971011221946454) (lf 12148170915) (lf 12148170915)) (node (lf 794711) (lf 855785095410728998) (lf 794711) (lf 794711)) (lf 3547567)) (node (node (lf 6375612447) (lf 9371900847131911159852) (lf 6375612447) (lf 6375612447)) (node (lf 368669) (lf 7305658325498614562824) (lf 368669) (lf 368669)) (node (lf 15101321425) (lf 1044946176975650878) (lf 15101321425) (lf 15101321425)) (lf 3293509))) (node (node (node (lf 10268844169) (lf 837755301926486044) (lf 10268844169) (lf 10268844169)) (node (lf 11745419427) (lf 112162668904506) (lf 11745419427) (lf 11745419427)) (node (lf 113813212455107) (lf 7674737324360576057356) (lf 113813212455107) (lf 113813212455107)) (lf 1071985919098699946)) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 131957099724906) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 7231844337501482516506) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114800375)) (node (node (lf 101715631349911) (lf 100066027552796) (lf 101715631349911) (lf 101715631349911)) (node (lf 12349513892) (lf 8855491123045232099428) (lf 12349513892) (lf 12349513892)) (node (lf 1794139) (lf 936849888971980842) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 14966841503) (lf 7896044232040197341236) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196232862) (lf 7305793433487435923464) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772442819) (lf 8191291228506517274698) (lf 15772442819) (lf 15772442819)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8634031088580233429044) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 101164465160204) (lf 6778626117) (lf 6778626117)) (lf 128108608643271)) (node (node (lf 95118293049477) (lf 14227767303) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815461) (lf 125358016593996) (lf 15637815461) (lf 15637815461)) (node (lf 1495237412451287052) (lf 882793492458504212) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773452463)) (node (node (lf 12013756563) (lf 8264952076524132401176) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 9150548947436481200212) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 936849888300892192) (lf 5704818709) (lf 5704818709)) (lf 1720444884563640382)) (node (node (lf 120409073885339) (lf 9371900838335818137628) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 101164196724744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 127556101013566) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326241))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 9150593965840568942644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 7453178237092054122508) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8781695141208057757862)) (node (node (lf 385055) (lf 16643981323) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 999907975236206612) (lf 7449731147) (lf 7449731147)) (lf 16175194321)) (node (node (lf 84023517546404981246148614) (lf 8855355973274968883224) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702701) (lf 9371999948313946046548) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 891813892295540772) (lf 135804653068439) (lf 135804653068439)) (lf 2040049)) (node (node (lf 2214830101) (lf 125355869110316) (lf 2214830101) (lf 2214830101)) (node (lf 105015911211163) (lf 5903651732698609958920) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161194702) (lf 1071971072872398928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 131953610063926) (lf 15369412773) (lf 15369412773)) (node (lf 5436399625) (lf 828759097855049740) (lf 5436399625) (lf 5436399625)) (lf 1630363545429098538)) (node (node (lf 1695903) (lf 1117010364392734806) (lf 1695903) (lf 1695903)) (node (lf 8633913991695816810634) (lf 131956428636256) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6510223437) (lf 7305766419586253045782) (lf 6510223437) (lf 6510223437)) (lf 1728691)) (node (node (lf 1253401) (lf 8855446045267516456984) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 9372026973210245202010) (lf 12282388627) (lf 12282388627)) (node (lf 712729) (lf 936849888703545382) (lf 712729) (lf 712729)) (lf 3260681)) (node (node (lf 4228112407) (lf 9371909854331165917228) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 882806691161735176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709957996704) (lf 7674737355146901635140) (lf 123709957996704) (lf 123709957996704)) (lf 3293511))) (node (node (node (lf 221195) (lf 954848891969896476) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 123157785346106) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 8191264172823892541452) (lf 129206375243971) (lf 129206375243971)) (lf 69826572574823)) (node (node (lf 11879456909) (lf 1144042956669141003) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 139654083887216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 828753601236353050) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114783975)) (node (node (lf 101165808427158) (lf 8486340029205837201436) (lf 101165808427158) (lf 101165808427158)) (node (lf 101717107957927) (lf 9371999958209550696550) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 8781505956480817807402) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925)) (node (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 7674737322161552801800) (lf 4765294659) (lf 4765294659)) (lf 195719848542276) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8043744285419708792884) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 909804095509004300) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777063)) (node (node (lf 6346382602072256233604) (lf 14362402902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 139651667968076) (lf 12416589961) (lf 12416589961)) (node (lf 114912724033677) (lf 127554086502420) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 9150404799263056248856) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 8412724220483030745172) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 7674728328156437577760) (lf 14295908548) (lf 14295908548)) (lf 17114783935)) (node (node (lf 6862900449933387776138) (lf 9371954881531346681884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639129) (lf 999873890375335944) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195727) (lf 936856486981271620) (lf 123710025195727) (lf 123710025195727)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 8855491096656953032756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 7010483400919983849484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506789404901)) (node (node (lf 1187979) (lf 1008918473160097799) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 136353804124246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7305631311597431685142) (lf 14027448523) (lf 14027448523)) (lf 132506789224625)) (node (node (lf 118207768879251) (lf 8855392002071987912728) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686381) (lf 8412697199984778100822) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951382) (lf 7231979450987862016036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 10738704538) (lf 136350985551916) (lf 10738704538) (lf 10738704538)) (node (lf 104466155389082) (lf 1044919785072312328) (lf 104466155389082) (lf 104466155389082)) (node (lf 9371954918370892693662) (lf 7453367415764194721854) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424565))) (node (node (node (lf 581639) (lf 702645113813434392) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 8634031089679745056822) (lf 125905692565637) (lf 125905692565637)) (node (lf 565257) (lf 909828289194442764) (lf 565257) (lf 565257)) (lf 131407411962059)) (node (node (lf 1140957193) (lf 1053962166686400523) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 128658162139236) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7674728322658879438870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147479)) (node (node (lf 18143619768329) (lf 9150638986443679940632) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 9371981940512506298464) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 7231979452087373643814) (lf 6510256153) (lf 6510256153)) (lf 3244301)) (node (node (lf 10805829783) (lf 9372062976718496792620) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 999900281473581064) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 1044946177378304068) (lf 7181492323) (lf 7181492323)) (lf 3342667))) (node (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 131953878499386) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 720658405899026452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422)) (node (node (lf 14026940553) (lf 85772107743256) (lf 14026940553) (lf 14026940553)) (node (lf 96768634421388) (lf 9150548943038434689100) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 936849887898239002) (lf 6107619411) (lf 6107619411)) (lf 16577781943)) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 9372063010803357253738) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 936849889374634032) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 1044946173351772168) (lf 13624713411) (lf 13624713411)) (lf 125909316706469) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 139650057355316) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235342531) (lf 675616911396077580) (lf 15235342531) (lf 15235342531)) (lf 125909249589412)) (node (node (lf 81000833945388945089052676) (lf 954862086109429812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 9150539925943575281722) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 101165404733460) (lf 1679437) (lf 1679437)) (lf 132507192090799)) (node (node (lf 1204243) (lf 7822194189957278826520) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7305649331493499338784) (lf 14698602707) (lf 14698602707)) (lf 16712130793)) (node (node (lf 85232590957988797898440714) (lf 131951865233436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135802505322647) (lf 828739306377019400) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 8781505959779352690736) (lf 120410617757850) (lf 120410617757850)) (lf 3244315))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 9371909858729212428340) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 6272568601973985820684) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631)) (node (node (lf 139275) (lf 15033171975) (lf 139275) (lf 139275)) (node (lf 1044936280432230564) (lf 126458065109076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695823) (lf 114361557975060) (lf 1695823) (lf 1695823)) (lf 202317723713616)) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 1044957170078826528) (lf 6376054855) (lf 6376054855)) (lf 140204310388927)) (node (node (lf 18143888236565) (lf 8633895976193365557292) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 828744803935240200) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245099727) (lf 936857586492899398) (lf 122610245099727) (lf 122610245099727)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 116560447045686) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 7305658327697637818380) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175145189)) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7305703369191469744150) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 118209782145171) (lf 8412679151501408124952) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 9371954913417183887446) (lf 3959873587) (lf 3959873587)) (node (lf 712789) (lf 828755801064947750) (lf 712789) (lf 712789)) (lf 3318163)) (node (node (lf 2214846491) (lf 9150503889449974857772) (lf 2214846491) (lf 2214846491)) (node (lf 483357) (lf 1044923083607244808) (lf 483357) (lf 483357)) (node (lf 53332689952801) (lf 8191246185913173721150) (lf 53332689952801) (lf 53332689952801)) (lf 3309887))) (node (node (node (lf 1122313) (lf 1026904286984699928) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 9150593966940080570422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 7453340366678639755276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139946)) (node (node (lf 3288473609) (lf 1080987063388209159) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (node (lf 132505178579089) (lf 1071984264730230806) (lf 132505178579089) (lf 132505178579089)) (lf 7986798679)) (node (node (lf 1677893641) (lf 98966515908636) (lf 1677893641) (lf 1677893641)) (node (lf 101167217918116) (lf 8634112179761805312100) (lf 101167217918116) (lf 101167217918116)) (node (lf 794649) (lf 1044957170481479718) (lf 794649) (lf 794649)) (lf 3211535)) (node (node (lf 14966579355) (lf 9371765743541136310324) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 7674701293364533772296) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 1044949476047454278) (lf 15772475619) (lf 15772475619)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 7896161325630509187124) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 747674506507747340) (lf 1613893) (lf 1613893)) (lf 13208400242012121219142)) (node (node (lf 95118293082253) (lf 12483387450) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637733513) (lf 117661435084876) (lf 15637733513) (lf 15637733513)) (node (lf 44535388872717) (lf 936833390257324052) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485263)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 8043744303011894837332) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7305703374689027883040) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 120407194837147) (lf 8855355975473992138780) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 693629111150739464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 882809992917844030) (lf 69825498701915) (lf 69825498701915)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9371927873127721943092) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 7010456379322219577356) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805189808295)) (node (node (lf 253963) (lf 15435874315) (lf 253963) (lf 253963)) (node (lf 1044936280432214152) (lf 139652204838996) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449747535) (lf 127556100014100) (lf 7449747535) (lf 7449747535)) (lf 16175194345)) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 9371981933915436531796) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122609976631495) (lf 7305703376888051138596) (lf 122609976631495) (lf 122609976631495)) (lf 2089209)) (node (node (lf 1946378261) (lf 117659287601196) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 7674521149379438624776) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 936859785516154954) (lf 140202699612319) (lf 140202699612319)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 125356540198966) (lf 11611185285) (lf 11611185285)) (node (lf 581701) (lf 7453250294686092181516) (lf 581701) (lf 581701)) (lf 1925227)) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 125359358771296) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 936849887629803542) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 7896026202252887867526) (lf 8265123213309972791320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 9372062999808240975958) (lf 12148170899) (lf 12148170899)) (node (lf 8120967255) (lf 882806693175001126) (lf 8120967255) (lf 8120967255)) (lf 3178761)) (node (node (lf 2080595991) (lf 8043744281021662281772) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 7305676339897124077576) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1044949475510583358) (lf 123710025113761) (lf 123710025113761)) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 10470088732) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282290339) (lf 116560715481146) (lf 12282290339) (lf 12282290339)) (node (lf 120410416455883) (lf 8191246158425383026700) (lf 120410416455883) (lf 120410416455883)) (lf 1957999)) (node (node (lf 5436219409) (lf 1144037459110920203) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 136355146301546) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 7305631313796454940698) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16712130791)) (node (node (lf 101715094462601) (lf 102265050841116) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499191) (lf 9371999957110039068772) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1071957877793341482) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 1318945) (lf 8264979113515059462196) (lf 1318945) (lf 1318945)) (node (lf 1144019320927797406) (lf 7674728314962298044424) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442787) (lf 1044949476315889738) (lf 15772442787) (lf 15772442787)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 6778691653) (lf 855760899175251980) (lf 6778691653) (lf 6778691653)) (lf 128108608643239)) (node (node (lf 112710479093893) (lf 14228185172) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491657) (lf 128656551526476) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082885) (lf 891800691847462932) (lf 114912724082885) (lf 114912724082885)) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 9371909876321398472788) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 7305766425083811184672) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884563509310)) (node (node (lf 102815008776339) (lf 8265105201110486532124) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 882780298318872584) (lf 12416639157) (lf 12416639157)) (node (lf 105785658228184424395685918) (lf 1071961177267748926) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 9371954894725486215220) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 7674539165976971395084) (lf 1630279) (lf 1630279)) (lf 9076843046387410583718)) (node (node (lf 647199) (lf 16644137080) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 126458199326806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 127556636950548) (lf 6375989319) (lf 6375989319)) (lf 16175194289)) (node (node (lf 84023517546408279848181766) (lf 7896161310237346398232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 9150666041026793046100) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 936849888569327652) (lf 135804116066455) (lf 135804116066455)) (lf 2040033)) (node (node (lf 1946329101) (lf 126455380754476) (lf 1946329101) (lf 1946329101)) (node (lf 102816351084699) (lf 828747002958528520) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265145767599913156766) (lf 1071978769453793374) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244337))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 136351656640566) (lf 15369281669) (lf 15369281669)) (node (lf 581641) (lf 7305703363693911605260) (lf 581641) (lf 581641)) (lf 1630363545428901930)) (node (node (lf 1695919) (lf 1144031961552699403) (lf 1695919) (lf 1695919)) (node (lf 8633913990596238000266) (lf 136354475212896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965261) (lf 8191210135125922136086) (lf 7583965261) (lf 7583965261)) (lf 135255098540210)) (node (node (lf 18143619768341) (lf 9150593950447406153752) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 9372063002007264231514) (lf 12550824099) (lf 12550824099)) (node (lf 8120885273) (lf 999900283486847014) (lf 8120885273) (lf 8120885273)) (lf 3293449)) (node (node (lf 6375596055) (lf 8486511174787770613804) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 891813890416492552) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 8191246189211708604484) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 352267) (lf 963856091224653852) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 125356808634426) (lf 15503646887) (lf 15503646887)) (node (lf 129207314784459) (lf 8781559983183671934988) (lf 129207314784459) (lf 129207314784459)) (lf 69826438324327)) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470564) (lf 139654620758136) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 7305703371390492999706) (lf 1728595) (lf 1728595)) (lf 17114783959)) (node (node (lf 101165338640520) (lf 112160655638556) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107957911) (lf 9150666050922397696102) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 7674737340853250474026) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293461)) (node (node (lf 10625756950164884619280) (lf 117659824472116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 8191246156226359771144) (lf 5033730115) (lf 5033730115)) (lf 195719848542244) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 936825693675880460) (lf 125907840311491) (lf 125907840311491)) (lf 135805324288199)) (node (node (lf 7526974222789667537028) (lf 14362001419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637881009) (lf 117661971955796) (lf 15637881009) (lf 15637881009)) (node (lf 114362968260804) (lf 101166210138132) (lf 114362968260804) (lf 114362968260804)) (lf 9372026984762097385646)) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 8634085149367948017748) (lf 12819226795) (lf 12819226795)) (node (lf 14295908548) (lf 7453376406470775062560) (lf 14295908548) (lf 14295908548)) (lf 17114718431)) (node (node (lf 8043492070650799079562) (lf 6715425585324827770924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 127552475791368) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 999906881764573252) (lf 123710025195679) (lf 123710025195679)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370608644) (lf 9150639001836842729524) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 118211393151171) (lf 7231844329804901122060) (lf 118211393151171) (lf 118211393151171)) (lf 136904835916005)) (node (node (lf 1187975) (lf 1008918473160097803) (lf 1187975) (lf 1187975)) (node (lf 96218878664867) (lf 139652339056726) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448519) (lf 1044923084546768918) (lf 14027448519) (lf 14027448519)) (lf 16174948529)) (node (node (lf 100615985504407) (lf 9150539907251877609496) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 8855419057754612645974) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108003719927611542) (lf 7305766427282834440228) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195139)) (node (node (lf 87971467575436) (lf 139649520484396) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 828750301493461000) (lf 102816283967642) (lf 102816283967642)) (node (lf 9371950412022486253726) (lf 7674728344649111994430) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359031))) (node (node (node (lf 1122439) (lf 810731504870522904) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 9150539923744552026166) (lf 125906229436549) (lf 125906229436549)) (node (lf 663561) (lf 936849886958714892) (lf 663561) (lf 663561)) (lf 131407411962027)) (node (node (lf 2214731789) (lf 1144034160575987723) (lf 2214731789) (lf 2214731789)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (node (lf 123709085573325) (lf 7453376400973216923670) (lf 123709085573325) (lf 123709085573325)) (lf 8121147447)) (node (node (lf 2214797335) (lf 9150666008041444212760) (lf 2214797335) (lf 2214797335)) (node (lf 3557187621) (lf 9150639026026098540640) (lf 3557187621) (lf 3557187621)) (node (lf 991317) (lf 1044939578295173158) (lf 991317) (lf 991317)) (lf 3260685)) (node (node (lf 12819112095) (lf 6863008549512073887796) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 127555697967112) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 1044949475913236548) (lf 15504023779) (lf 15504023779)) (lf 3375437))) (node (node (node (lf 1400971) (lf 11543863340) (lf 1400971) (lf 1400971)) (node (lf 12416508069) (lf 136351925076026) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 101165136265236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361574202983892762670)) (node (node (lf 11879587985) (lf 7822122132363240767512) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8265123241897275113548) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7305793443383040573466) (lf 14430150867) (lf 14430150867)) (lf 16577650871)) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669463) (lf 9372063014101892137072) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 127555698294832) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 88521223381137) (lf 126455917625396) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 8191291192222633558024) (lf 14161584323) (lf 14161584323)) (lf 128108474179749) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 8264866511433774596240) (lf 8043699249423435006004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161633475) (lf 693631310173995020) (lf 14161633475) (lf 14161633475)) (lf 127558718357668)) (node (node (lf 81000834017446539126980612) (lf 1008905281637974068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815463) (lf 9150611983537613340730) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921925) (lf 855768595756695572) (lf 44535388921925) (lf 44535388921925)) (lf 140203773485287)) (node (node (lf 1543675923) (lf 7895981166252251250712) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 9371972922318135263308) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 828753601639006240) (lf 14430134467) (lf 14430134467)) (lf 16712130745)) (node (node (lf 85232590957989897410068490) (lf 136349911810076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 7305541231908302716936) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 7674737344151785357360) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 8265123228703135580212) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 7305586270103599759372) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383)) (node (node (lf 253969) (lf 15033171979) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 128657088397396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 122058139484180) (lf 5436465227) (lf 5436465227)) (lf 202317723713584)) (node (node (lf 83418980840614172431630340) (lf 128653061865496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651750) (lf 8634112170965712289876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376054807) (lf 828753601907441700) (lf 6376054807) (lf 6376054807)) (lf 140204310257855)) (node (node (lf 18143888236557) (lf 102266124582956) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 7231799291609604079624) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 999907981276201030) (lf 140202699612375) (lf 140202699612375)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 8191102043237306908684) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712016101)) (node (node (lf 1433739) (lf 1117009264881107028) (lf 1433739) (lf 1433739)) (node (lf 129205167038635) (lf 131956025983066) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 855785094336987158) (lf 16040714443) (lf 16040714443)) (lf 1666396739890462770)) (node (node (lf 118209782210711) (lf 8855401009271242670104) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 9371981935014948159574) (lf 12282405043) (lf 12282405043)) (node (lf 8120885333) (lf 828759099599880230) (lf 8120885333) (lf 8120885333)) (lf 3350935)) (node (node (lf 2214846487) (lf 8265096202707324796972) (lf 2214846487) (lf 2214846487)) (node (lf 434221) (lf 7305649318299359805448) (lf 434221) (lf 434221)) (node (lf 6510223393) (lf 1044943977952362558) (lf 6510223393) (lf 6510223393)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 1116976279532273688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 9371981917422762115126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 1044939576550342668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 130857655943338)) (node (node (lf 5435957257) (lf 1080987063388209163) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 828750302701420570) (lf 132506252353681) (lf 132506252353681)) (lf 7986798647)) (node (node (lf 2214797321) (lf 7822230220953321111580) (lf 2214797321) (lf 2214797321)) (node (lf 12349513906) (lf 8855473108646722584676) (lf 12349513906) (lf 12349513906)) (node (lf 8120967193) (lf 7305703380186586021930) (lf 8120967193) (lf 8120967193)) (lf 3244303)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196298414) (lf 1044939576281907208) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504007363) (lf 1044957172628963398) (lf 15504007363) (lf 15504007363)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 8265096207105371308084) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5704818755) (lf 765688905285664780) (lf 5704818755) (lf 5704818755)) (lf 13208400242012121219110)) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 119860458373196) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104516) (lf 101165807435796) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 140203773485231)) (node (node (lf 12013723795) (lf 7822230218754297856024) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 8265105231896812109908) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 855785095008075808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 8412670146501176623132) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 720650709317615624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 891817192172601406) (lf 69825498701911) (lf 69825498701911)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 8634085131775761973300) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 7231817308207136849932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076870068535266394310)) (node (node (lf 385035) (lf 15704342539) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 891820483057057812) (lf 5302214727) (lf 5302214727)) (lf 132507192074449)) (node (node (lf 84022336846697872777953286) (lf 7822338305145354944536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 8855491114249139077204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 855785095276511268) (lf 118211661586583) (lf 118211661586583)) (lf 2089201)) (node (node (lf 1946378253) (lf 119858310889516) (lf 1946378253) (lf 1946378253)) (node (lf 105015911276715) (lf 8191029983444245594120) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579599) (lf 999913478834339920) (lf 140202699579599) (lf 140202699579599)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 126456051843126) (lf 15369347237) (lf 15369347237)) (node (lf 4765294601) (lf 8191120057635816423436) (lf 4765294601) (lf 4765294601)) (lf 61030076604459)) (node (node (lf 1695879) (lf 1053959967663112203) (lf 1695879) (lf 1695879)) (node (lf 6862972516324592599178) (lf 126458870415456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 999900282413105174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795)) (node (node (lf 7896026205551489900678) (lf 9371927857734559154200) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550856883) (lf 8855446081551400173658) (lf 12550856883) (lf 12550856883)) (node (lf 6510272537) (lf 891813892429758502) (lf 6510272537) (lf 6510272537)) (lf 3211529)) (node (node (lf 4228112411) (lf 8265105209906579554348) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 7305703361494888349704) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 8781587032269226901566) (lf 15101321377) (lf 15101321377)) (lf 3227975))) (node (node (node (lf 1138699) (lf 10469212171) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 117660227125306) (lf 15503515811) (lf 15503515811)) (node (lf 129206509478091) (lf 1044943974596919308) (lf 129206509478091) (lf 129206509478091)) (lf 62129856929895)) (node (node (lf 9731940489) (lf 1144039658134208523) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 139653681234026) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906966672) (lf 7674566195271317061658) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130775)) (node (node (lf 828750302635278472) (lf 7822257242551085383708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638307581975) (lf 9372026978707803340900) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 7231979454286396899370) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 53328528777241) (lf 9150422829054728552500) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 1044942874816839688) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8634112179769926238370) (lf 1044957173300052048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 9150539922645040398388) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 882782497342128140) (lf 55531042086981) (lf 55531042086981)) (lf 135805726957799)) (node (node (lf 112711552835717) (lf 14227767307) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637880997) (lf 131955086458956) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082829) (lf 936836688792256532) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017710)) (node (node (lf 945853788618670227) (lf 7822239225953552613400) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 8265123246295321624660) (lf 12819243183) (lf 12819243183)) (node (lf 14295908548) (lf 1044939577892519968) (lf 14295908548) (lf 14295908548)) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 8265123215508996046876) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974297) (lf 891787497707831304) (lf 101717107974297) (lf 101717107974297)) (node (lf 105785658223678075989245982) (lf 891820490707484740) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8855473082258443518004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912860231) (lf 6272613637970259607564) (lf 6912860231) (lf 6912860231)) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 17046683659) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 128657222615126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 130857453862932) (lf 7449731143) (lf 7449731143)) (lf 132507191877809)) (node (node (lf 84023517546408279781031942) (lf 8265096191712208519192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568553951430) (lf 999900283352629284) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1974497)) (node (node (lf 88521223397517) (lf 128654404042796) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 7305604282303086018568) (lf 104466155454634) (lf 104466155454634)) (node (lf 9371954918371161194654) (lf 130857454469230) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260721))) (node (node (node (lf 188423) (lf 85771235328007) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 7896161326730020814902) (lf 99517413499013) (lf 99517413499013)) (node (lf 663621) (lf 882806691430170636) (lf 663621) (lf 663621)) (lf 1630361895557480490)) (node (node (lf 7600842271574581133446) (lf 1144031962425442390) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695749628042) (lf 139653010145376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 1044939577221431318) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079)) (node (node (lf 13745439023113) (lf 9371954879332323426328) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 9150612004428334268512) (lf 12550824083) (lf 12550824083)) (node (lf 794709) (lf 127555698212902) (lf 794709) (lf 794709)) (lf 3178765)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 909828288926007304) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1044943978355015748) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 614411) (lf 1008892087498440732) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 8781650055176219508748) (lf 129207314800843) (lf 129207314800843)) (lf 69826438324303)) (node (node (lf 10805715081) (lf 1144046255204073483) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470540) (lf 9150539935839179931724) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 882806692369694746) (lf 5839167571) (lf 5839167571)) (lf 17114783927)) (node (node (lf 828750302635278472) (lf 116558702215196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091751) (lf 9372063008604333998182) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 1071984266072408106) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 88521357631641) (lf 119858847760436) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 1044943974328483848) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8634040095779488186420) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 999876089398591500) (lf 125908377182403) (lf 125908377182403)) (lf 128108608413863)) (node (node (lf 7527046280383705464964) (lf 14362435670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637815433) (lf 119860995244116) (lf 15637815433) (lf 15637815433)) (node (lf 114362968260748) (lf 104465953177620) (lf 114362968260748) (lf 114362968260748)) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 9150593983432754987092) (lf 16040452267) (lf 16040452267)) (node (lf 1745092) (lf 7674737335355692335136) (lf 1745092) (lf 1745092)) (lf 17114718399)) (node (node (lf 8043618172539944263818) (lf 98967589650476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136901614297241) (lf 1071931485487005704) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025162959) (lf 127556503666756) (lf 123710025162959) (lf 123710025162959)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 9150666023434607001652) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 7305631306099873546252) (lf 127008023044291) (lf 127008023044291)) (lf 15638257893)) (node (node (lf 1302673) (lf 1053954470104891403) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 7305649325995941199894) (lf 14966989007) (lf 14966989007)) (lf 1085498367650955440)) (node (node (lf 118208171548823) (lf 9371900836136794882072) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328720) (lf 9150566962934502342742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568553853078) (lf 1044939578160955428) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227907)) (node (node (lf 10537353356) (lf 7822338316140471222316) (lf 10537353356) (lf 10537353356)) (node (lf 855786745484361882) (lf 7231844327605877866504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1044942878440718398) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 1237127) (lf 954846692946640920) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 8265105215404137693238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 127555697999884) (lf 1663051) (lf 1663051)) (lf 131407411765419)) (node (node (lf 3288473613) (lf 1026943867054456839) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 7674737329858134196246) (lf 132505178595533) (lf 132505178595533)) (lf 8523800679)) (node (node (lf 1677910025) (lf 9372062965723380514840) (lf 1677910025) (lf 1677910025)) (node (lf 3557072917) (lf 9150666047623862812768) (lf 3557072917) (lf 3557072917)) (node (lf 696345) (lf 8781505954281794551846) (lf 696345) (lf 696345)) (lf 3293453)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866543) (lf 1071957875511640072) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 1044957172494745668) (lf 15772459235) (lf 15772459235)) (lf 3391821))) (node (node (node (lf 1663115) (lf 1116987274916986924) (lf 1663115) (lf 1663115)) (node (lf 11208532105) (lf 139650460008506) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478226456714) (lf 882787994900283412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192090855)) (node (node (lf 14027071633) (lf 7895909108658213191704) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 9150593979034708475980) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1044942876024799258) (lf 14698586323) (lf 14698586323)) (lf 9372063017957162926262)) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 630578715964833800) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 7231979457584931782704) (lf 122060489244874) (lf 122060489244874)) (lf 3293463)) (node (node (lf 123705863938201) (lf 128654940913716) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 1044949471886704648) (lf 15235326147) (lf 15235326147)) (lf 127558718603460) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p34774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f2240c07f090109e6030827885af01f416b42cf80fa0b3a168c07d05a10b4e03e82d285ab01f416a444380c6110a0a4c05f0291053e02f814e82a3017c0a8409d80f2027204dc0790135028603c80a0829b017c0a6414b80be052a6fec07b1bf9067603d819c833701ec0cd444580c61112223c063088d110603184409c7b100471e4df980c237e27a0c3251da93cfe0b381f29e7b017c0ed816b02911e9e3d382b69e7701cc08481a503013ce62f580309e6f126c2764ec381ca3b0a79ac05f03b605a40a447b3860603a419647a98f661ea2799c1531d07011402e8e829e63007c01684428893018c2244f2f81fe13c2796c77b0f853cae2dc85bb1e5314142c24f2781fe13b23e2c7fd0f8927362c789cc8fb71f1c3ed4781908a1e0276dc07101be0b9c01e80828f47004c76d87a29e4b01ec0f28f129e4700b400c842e9e43076c06b4f1f8272045a767cecf0575383e03e8e0e9e3b012470b4f1b863e1a7a78cc4c90c713c5e17380df1d0d099602c82648ed30f0c4b6406d80ba01b205cc76901713c5608084bd01ad3c4e0808f11897e035a787c0751d911f363c187cc9e1b0e6c1c54f0b80c2187c2234f0985b20cb2408c60d10662042778c3f71de13a9675280b89d130c1c7444f0782023c0a782c7cd0faf211c3eb4f0380fa0c4c06b447f80fe11fa780c33d01ad3bfe38785969d4f02e47538130890701fc2414efd80c20c5406b4efb86de3a5a77cc36f1d913bde01980869deb16fc2ca47ab8ea21eaa3b6c76d01710f5e38783d69de701540ad81309de3193c23447638ec602e2745ce8b04c920ce42488330d8d3bbe1e78a709ddb015477647b58ea21ed2776c03700cd3bae0ad80e306023a5a758c05510593a5e02a8eb10ffa1e8c131800f000a3a5a758c0550eaa1dfc7584ea59d4a099a774c77b0f093a6e00980b91d361cf23d6c7fd0f593b9e10d82f68fab1f1c3ea47658eca02e274ec3ad01723a740c04ee58ea21d6a15ac3ad05693b8e27d858b0ae13b8603a82b49dbf0f0453c4edd8ef61e3a760c7ad0ffa1d7a178c07901e60bc476047478e8e1fa276dc7fd0e853b6636b87029ca3213c3f8c8490fe120f641f883c8ed71dac05c47eb90921faa3d3c7a71ca20cb276bc6e10b1e1c52425c84d109639f276ac4c101ad3b4e26685b89d7303bc75c4ed180be079c1bc81489d9f02e474d87a89d9b21143d3479f906e1e7a765c78f0ea320dc3a84ec380b23b0a764c05701723a9c09b4ec787f6128a762c7a90f660cba761c03500cd1d6642387589d0b3a141974ec18096026a75ac07500b2085c75a82b70f3a3afe42387a89d4b3a943cf4ebd80b23ad23abc1c5034e02e40428763108a1d5a75dc0df05ce0cba75cc079008a026a75bc045037d1d1e05c87470ed91d9e3b380b88f9f20dc3e74eb5842e0992759c3f70a5610ea758c067000604ba757c083065a3ab63ac87b3908e1eca755c07f1d5312ec06b47b98f7202e23bdc8370ef53a9e3bd8ea5906e1d9a3dcc7691c9204ba3a2c7450f711dde4228776905b019c05c882d0e991e1e41087869d27394c196479b9d261e6a751c1cd025d3a86422879a8f07211c3c14e9f81723a763c18e9b908e1d9274cc78b03e5067e03d819e8efb1df441087a09d2f04bc0338e958eee3a4e422874c9d231e343b8c8470ee138ee03f8e3a9d1f1d143d14e8d909e206642488189d171e8c05c87450ed5068603d81a09d13085c13141a1821a0682743c32d1d0b02e43d8882d908a1d8a3a4c74910593a0e077806c9c0301ec0d043e98dae38021f3c3e901a20f9a3e0c0d307d51d2e3a587c0844b088c11286d49d0305041c74e7f811e128a73ec6d70e2939ee1a383669cf338fc0184e778dc61c523dec84d0f7939d61a483a5874a0d9a739c1fd037539c627d85709cdf13f428c4e6d874239ae1a483669cd304b41b84835906a1b1a3f6c83f0fd91fbe42687ee9ccf1fbc42688389ccb1b1c3f9883f1069398e1dc83bb06aa0b423ddc83f0f75398618e82ce9cbf0c6c16844f38e221a94425884d104d13a627480c309e5397600c802d0855396e10e821b077939661dc83bd00fa086c18e82d09caf14c429681169c4710047114e5580fe130c20084829ca71e6c728c8450f61393e2288bf69c9b018c22186f90881392e3e88e4990421df2723c4431c8b184c30e86d49c870d241b24e418192033c0184e3f843a087c36a45398df214e403184c3088538f603184c3088138ee26284829c7303dc0ed8169040938de26680d69c6b1b24367853a9c67077c2da4e318dda1c2a717c4a709b5081e07b81db02d2081a107c0bd0196082a104c20f017e0822716c5cd1c5712fc2784e2981a2082a713c0fd067d389618c869c9c4701fc261847a8a7f14fc36585389c4312fc27880bf0b71387e12986069c2b01fc1fd8e149c3b12f42dbc06307f2110a2d9c5b701a616ca70dc1df0b9a12fc2dc4e1980ba12f42214e1780ba03ec0364e15892a12ec23d4e13897a1102708c25d049200c2707c31f05a5383638185f51c1720ec403c849100d382636986cb073609d41c74e078da61b2c0f081e30719381623085749c0704540dd4e018e061c4c41c8dff909a212a6fec115033937ee2808503006137e6110831b04f137de2c584fb0add37d62a88563156137ce55d854b15a92bfe26a84d915fd) (ReplayFast.packedGroup 6 0x3b8283cc04f006141de2f390758df61b52839c0c301821ca434d507181220bda3d4c2ff065a1ea4770506f85fe085416d82b69d5b3ab4197506d83c204340a8506b8992111a823c4c3208d41a60f183b3063a0f92833c3b31cc141963299063879a0abc1db50618fee21543fa88170ce219443608710a0bf0fac1d88f94a0bb0acc3388d72a0b702640e05059a0b641741e086cd074a416282ec6cd074a416c1e086ef13ea1b2c28c854313e5416e82d86ef14de1b2c28c854314d9416e39a8a72a0b31cd44fc50578bae17d282ac3a306cd414e1258364a0a30e841b3504f8a0a1602826c6710e25412e18e83eca093133434e50478802110a822c5f30867200c40d442988520074219504381ea027a820c04d093240fe1fd842aa07b13fc28c503b88ea3f3281cc349077940de27f851ca06b09641b4503386920da2818c099205f064c0df502d8cda1c42815c4210a3940a637e8540a033406432a5027902e195a812c6cf0c0217fc02783fd0855408e2108604a0431bf40a0838ca03f0b1c1de46558ce2195280ec5df0cc5406e23a857ea033203c3ee50178dfa050429d501583261602809c5e3006140462c68572a01f0c741f5500d84960da2805c40d0be540262f185e10061401e27f857e9e030cd47805005840207e406b5003858e1992800c5df0c013ffe16383b69ffb1f8c3fa4ffb86920eda7fcc21b05a13fde03b807109213fd603b80751fdd3fce41e881a8923135c24847278e4e0ee27f8c4bf09ce035a7f7c5d90cad3fb627c85749fd71bd43954fe980b21f4c3e78e8f0ece002c1324fe780ee12cc3b14fe587f211027f1c04d01393b1e23f8ec709053e6607f8f989fc3077c07f8f109c97015c295883f1c9604da7efc1b101053f762f286629fb7011404e4fd98b4a3f5e282857e9fab0784086819a9fa7030c0608f550bca1a6a7c0c0831f0207ca7e8c39b02a13f3e0e9836f025d3f3628285990afd3f2e0bc81489f930fe42988f729f8f066c0cf81150afd3b1616d82151d893f160ed820c9f8707741064fc1813206f235bc6b709e13ce62f68f389f7f188431386d49f7b17bc36a4fbb880a100c36a4e9d80ea0c2474e4ecf80ea0c241d68ece9f730dbc0838e890efa04ba7dbceb508553ed625e84429f6713f428b4fb190261fcc2b74faf89f215ba7d6c35f02451e6e1098eed0f36098a7d5c34706c93ea626484489f4f07a40a44e998eee3a627d2c5df0bfd3d3e183821700ea01647a74f2180be3c827d1c48501093e8606d803300cd3e7e06a84ea9f3b17442754f9b8ad6061a7ccc5cd04153e5e1d683090f023b347cb800f05753e5e1d681cf03013e561f58f9387da0d3c1de4f91862e07ac7894f8f83d638da7c6c69d0d363e2e2f286689f131a0c06b4f4183ce017c7a04f878c12110a7c2c14b005a11027c1c1f3010a3e063ac878c9eff3ad42174f71899a3dc27bec38506fe1b5271bc3251c6d3dee2648531088d3de62ef86689eef1dcc3ad4f758d7213c2765cecb03e53dce26484409ee31ca47aa4eeb8ee61dec7754ec181d206c401d8ec09edf3a247b6c36d07c93b0616f8ec09ed7171c0f94741826239243a04f678d723d9a7b4c4bd09d53d9e07883909ecb16142de4f638e9a3b0a7b0c3f908553d7e017842c9dbb170c29381f31dba04c27aec1311eb71ddc3b74f598a5604da7abc7631d313d56192869c9ea7144c0924f4f8ed63a3c3d68f4e9ea319a42ef85ed04bd3d3e13182bb06da3c5a7a6ce3f04bd3d2e26585b69e93011c0364ec585fe3b1415b4f478e520c941f64f458bfa10ba78bc3ab07c93c563a880669dff0fe42164ef781ea126c04f4ef38bfa3bc61fc842e9d83020c76082b68f4f01d416d82150f4d3bae092854502613ad61ff83fd0da93ace192871f07d93abe39883e69d17037c01e82e71d153a9607f84ea87231744278438987121b341c847a785fe1e9a745c0711d5d393e0388f169c8f01647454df380b23a923abc0dd0ead21360318e468a7314e429d42b580ea0ad2424c3030661211e03b8ef0908b12e477f483f89623aca41bcdf51be520d60318f149063071c779482f838e3baa412c0711ded208e1838eb490431174727406780aa019a0c0c0730301098e02c8262810f01c4043408980e2022215bc075056d060e0398182830f01cc0c3408380e2020a232c07708c910ee02d843a84d30164134426780b2099a09bc057026d04c602b81308267015c099413580ae04d2097c057025d118e03b846288cf01dc233408580e2021240ec4d7091d0aee03a82ba88d301dc23442b980ea0ae20c2c0730309204e41f8834901320fc40947bf907e1efa401c83f10111f7e42487de8e7f20dc39f4773906e1dca3b1c8450ec51cee422873a8fef200c3fb47e590061f9240bc82f1039205641788148fc720bc3f1480b905e202a363c84d0d8d203e42688168fff213440747c78f8e20923fec7c70ffd1fa63e387e88ff71ff441147998ffa1e623cbc8210ff51e4641087908e7b211c39e4743908e1e5a363c8310d8d004e3a180128e831d04009473f8e7e004a39ec73d00251cee39d80129e870eb40e7830907a53a2602c8e889d47042c02b8ea29e77071479d4f0b897a3c2a72fc07d1cbd398603e8e609c27018c7094e2d81fe38b223dc07f08f5028e03c80a2813f01e404f447d80fe)) (q (ReplayFast.packedGroup 6 0x322c5c88c94a2eb01740318b9700be32040af85cd02e2325401180151cde166421590d30936322c5c8c1b9172230628b8d153197223ac2ae8551118a39bc46648e188aa2382869c0cf019602f400f819d03822e7e35c8f36973718fc2174b91834e216a470c8e10e6a32e2470c05d173a454c02e8b9b22e245e45c888e122e52e4602f805d22ea05c2470c05d00c22e44031805f21a62e7c30588e10df218e4367853ca2f301742288b990b96218c2b488eaa2e301745cd9171228e017402f8b8b22ea2e3c8bbc15d0a5221828bac5cd22e711445cc517180ba2e6c02f8b8b22a645c45c784510a522e642e688cca2e3017402f81ed02e1454e2df9152a2df1774300516d8d9e1b2429e475780e61d5a8b5c30d1df518de0318cb48c6718dc3648632a2d330240e38c04a2cf11546d45165889e366a7a2c023002a3d128b1c6b90d7a0aaa8b0c45d17a93dde843808499db06c47bb4c31986233b40d58c3e986306c40d28c30a2bf1914216515d817a08328adc06300be32ec0ab8c94a2b313f481551578dae1c428aac4750cc5454e65c85630aae152c4698e6f118d42c604c84a29767084c89c4b8d87ee118a5c1c1cd21612e065c08b8f16fe069c5c64b8197022e0c0d58bb2970306c40d28b80a2a31cbc2dd4f77810a3ddc092514fa2962f528a6c5d70be52e565cb844b1729234632488d0a297114c22c8d9684c33bb43a682610ec532e665c805f00ba0e9c0ba4cb999721bbc8a351418de20e648a0514980c6018402e845108ba2f2a8a2c5570a8a233265cd149228e451465c514990c6451c8a2855710bd451e8a385530aca23328a3c8630a9621828a2c06300be13f429e4cb98abe15944624c8f991e056c0b08c7c991f323c0ab8cb8a28709a43be81369be302f40678f74999f2f6c6678157194d35966b28de70c1637c26dacda70c1636d2641c34f07d521760ad81611905047608e885ca283018402f8347071d44fe2ee8634a27b191c21750d3819e02f4869513b8cbe198431751398602391a89bc6cf0da608aa89ac34f077144ce1099131861e0992897c01d004600a4017912d9bf6146a895ce41088544a62658442a24f1a242f2862ea24b030c06087290d3d448e24c912187f611ea88fc1090356060a88ec30501be1d9a2bcc5791c01446e2b6818687af075c18883d6a23307340858136a22f03c40db809aa22b102436a5113860e09a2888c56b03460eac0be819f1771443e0e98136a21b11b47ec4885898e196c204847c90d3205c3fa485d90b6217c090885c823b0474434811f10e5047608e811b1109442e41d88070be5442627e91078dfa1b52882c51f0a0210b2881c5d90be50e5e1cb8e7aa20314142bf90470a8143fe20985f2a1fb077484150fb8b1a43ec36286c30ca23a3438850fb8b1a418487650f988ea1282406c7e5101940fe30085ff009e40fa87bc5df0582199287ac6fd0a6d43ce237849ea1e319c42ec90450ca143be1a68368a1db16342b750eb8cde176c32850e981320bda873c07f00fa3e2a872cbc91a9a113c6a750e39a8a35443278d58a1c3200c41550df80f201f412c82f8a1bb092c1b550db80fe01e424f50d980fe01f43648668a1af135435250d580fe01ec2c14e9b87ee3a6a869c6af09e143466ff8712a19701fc03e8f7900f200a400b90caa19f1bd42da50cd8cda1c4a642cc8f190a069c60950cb885e1282864c07900fa0bda863c5d90be943162308650a17311842b74c9180fe01ec6484ce988c2195a648c4ff0b0930ee03c807d05f1184630886d48e970dc43a58702985b092c17c4843908642e464881ab1875210e6168ce88e971d2c421488d89e2127a438d0bb111a0f1443850c38b1a15c2860c07f00f63ca285fc07900f607fc0de50bd80f201ec0de50bb80f201ec0df4c358362069461a4c8790262142616cc87036230b285cc1a5034e305285bc04d013d089e11382290da942d636a822907793c1625783f708763c14234473b80b2084c39d50b389660fdc305843aa163042c75350afa09e120a856c07709621d8a119c213046516562e08594a15703cc176809ea153078c1d9819aa1471b7c389509b81fa423e0ee80d6a11b03f4757c1df01ad362e26584469aef086c1674c79a11e077410682052136428c39881dd1d5e0ea4737908d079a0fb406380cd06420c5c18e83bd036e063c1b48f3d045a0a5412882410496094c0188d770e6e31e46c58ae91db220ec4038ad90bf210545524d8b8db2362c381883b100e415c5704d8b8db21c0c1f4883b0ce6201c82b8adc98f331e45734d778df2179c3184c7995ea31e43398af098f3362c65b8c7919ca300c6bb82df02ae242a425c84b1071429e2fc8e0b9c161c0a84ac05f212942962829014a147077475950a18bb217da84fc04f1efd427684180d700f60ef284dd08f0752423414b83689fe73fcc32950998d4e1d24420508d86924232847c1dd211d425e0af8c049ca339442b8509580c614fa849c0ff01e23072762c64f1d89424601984890109423e39a820ca11b07741f28eaf01820832845c64f08c9422639683a8a10f3c543ad50859dca020a7d1c0db00663e642e684eb03463e8a7a9c0411ea5420e03e831d01ad4206083810b180d41fe0898e009d4f015c7534181820e06ac0e681811dd204c23d5c7ab1dc141f616f907b842e) (q (ReplayFast.packedGroup 6 0x5f4031873b019e02f42e88f7490b3375c22c8de48e77117422d8dd2881f0a7403188e1019e02f42e886bd09e10bc6470849b22bd0476031811d1a220bc4686829d1a410bc631b806300be047465d810700c23424688817d22b6032c00f8ec306021d3476687771f9e345417881a3081e30fc61890a90336342c1d5907c881f18dc0be811d00c6344417881a322b601846848ec30eaa1d1418080e5017a0054784809a85e3018c02f8cbb020e456c0308d091d861d343bb8fcf1a2a1d3c3a187710eb2039401a81250a220bc468f88651a3210442078d21010a30fc14b8d050e7601dc42c84971a3921960318023002a10ac242849b010a30fa178c06100c6342407280bd0046005401084d108b2221c6908f45085610bc68284850be2084c0428237187e0b6416d809b1a16419c0dd411d82fa018c02f811d05e221940e3845d19bd21960be863702c2038c01a91531d951eae288812485e304740be863702c2038c06580bd00c6018402f801f002a068c0d881a510ca358466f8c6b1a02071c04d819b05b20eac43982f105da350c6ba8eed04260c1c3d54873803e032c0cd83ab00be018c66f80611ac2361c42d8ec31df61d346e18ecd215241ec6ba486588ba05f242dc063003e0c0418683071b0242a46b3411d823a071c02f8063039633842e5805f00c6033c05e84f10d72338a08ec17d0c6e033c05e811d09d613c442d8865090a018c35c86bd02c200d46378d89041e3b947614865819e02f427884eb092e018c35c86bd0d6637a4187816101c6018c0298de11b123f9c7b1485b819e02f4278806300c21ae46b1411d82fa18dc0b080e3006a047478a878e823b16fc0be863702c2038c0f9863702fa04740d8816100be018c613805d0b9631b40b8909510bd04760d281a302c2018c02e80cb017a017c00f8015013a126c24b885b033a3f3408e8cd90b9637540b8885f8a4e218208ec0bd002a027424b849b0136017c02e85cb0afe05c428f86d3023a217c1b4841504b2219242dc06308b633f20bec06300ba18dc5ea918d02f9083e0d880dd010905f60be85570aba21cc107805d00c6017c5d481590196007c0b8885b10c2218c5db853f0b320672107c20f0b9e1cd484a88d290e705f4288806300ba144c5f5855d0aae017c5d48159020e21cc0e088c30b12425443081ff2289230e031805d17ea173c5e1487380460054215806100c601745e5805f1752410424d809917e22fcc03b8821094e0a745e7830101da3a9c0e381cd1782445c5db417d80ba018c02f8ba902b2032c00f88c7178e2e1c0be8bb7033a06dc7ae417d80ba018c02f8ba902b2231c5e38b87020e033c0e681310ef21e0c5e6885b10e6464c46188cb0a3e05f48918bf122362fd42e78e32a327018c02f853f0b9e083a439c8751cde21ca42dc05d00c6017c5d48159178205c40d2885a979b0174031805f1752056408381cd02621de43b88783178e2e1c06781a3024a060c0208beb22462fc42b68bf5179a3d760b8885f1cde21825e6c0cf0196173c2da88959cde22525e3c05d00c6017c5d48107178e2edc0e68f5d23392f1e01d805d00c6017c5d4810700c22f2c065801f033a38040d181250ede1dcc3bb875b1f9e04c45f180a70766020c5e38bcc918f018c02f903d118614fc2cc8cb9118b23142b188c6a31b18dc02e806300be2ea45ea918d23262fcc0ac88210a4e15448cb8bf4a33b00ec0d58124a33704948ccc7730f09465e02f805d0e12173c0b88866a32b06c47c15193a31a0174031805f1752149c2e58bf499db00ec06e8ceca3231b3c28e518f8d7217fa8c6c54b0aa22f0e65c88ea977f2efc5e1844b17812f1e16f82e3179e0a3c5e3518b80c6018437c8634a313112c5d6518786de20ba8c2c15b1d973b2c03351838e9a019a8c0c2e7010d45fe2ee85fea2fb0db46f947478e8e136a8bdc21304c545e6339860ca2e7018c02f86cf0d92150266ecb931946114c6524b978d9a15025c8c8d117aa116c6cb48d188aa11345e9463797222e5c22a86370b124254031806100be23448bd8cc291a318dc8b98b9722f2234406780bd00c6017c029917d198a116c072830119b2338c35c82970ba213b465f8cbb092a00dc0b381cb19ba019c856874ca2fb18dc2c4909522f7149c44d4cb581ca0c043b18ea70e9a000c03348d18b1242540318455228e45ec4688cb4a2f7152c2a883a711d545e65cb86370b124254031805f22ce45e422a8ccb0a4e23428bccb9700c618dc2c4909500be017422a9178972f18dc2c4909500c6017c02e8b97171614ac44d48d1819e02f427888cd0d42158c46888d2a2e701748b98b93053a2e728b9c45500c6328c14e8cb49723018c8b98455172145ce031805d22e62e5a8bccccb0a4e057c43085d102ed4526031914922eb115422e8da4a2e3017422a845117fd457e22d8dd6a10f085c7234ebd860e3af2694d15f09d93116072806300c234a4622803705ce421c412484b90963b628a4c06300ba434e5ea845117b1346e5fb844d17dd32ce0c991349963344c2298d10910f34642298d1a90ef21dc1e48886995f018c03091491ac12e7e22e8d4291c311746f2463791c2018c02e8b970c6e2e4622e8cb08c6f017403188e1172e32cc02f8c81019e02f431b91710b9a05c40af845b195e45d4430854510be40f48698b9f00c6) (ReplayFast.packedGroup 6 0x128c238807f002a10944368030802b128c2368471002922064f983c912ed005603f842f002a013c4f68e3690db21b44404e9d84420c6c16b4e5f8202093417d4e4b8946375602789ed86720bea4b8c46d08e2025c0488dd492d325a41e483c112e125a64f683c512d138de15f819701ad38ce719896f87820f244b74e3392ce0f144f44dd59baa01fc6fb82bf032e035c436c3c910d937de1e48df1878225b26f3c3c91305378618f869a9bab37540cc8d8893cb1b5c36e89e49bab01fc4408031058636264b283c513cd361e06e8f809b0307a47e54d7583963b726b3c1cf1d39358e0e78ece90b7037442d4d618dbe45e26a4c0712239350e0718f3e8b2b12ac2ca4d3d83aa392a696c1d31f7134ae17f8ec090b3134442c4baf80f22eba694c1092339348601e91809a3f11548af4d1d8ce243ea68cc1d1223508ce01b82329a2b0c5c84d4d0d80763f7a15ac309056921260748848908f12bc423484583ae211241fc05b107d230e0f288c28c6f079431b486781e6219a107c03b041d342e0f58f4699fb077c7cc482581b620922bcc1e50af133866708cfd013d3426025825e9a0b19042214d0187f6147267ec01b003a0b4406a847c99eb064c2c14cf18326338e2c086d30779338606080c305a200bc23e4cc5899a330e18f80d6997f0f044454cbb878e21ea467c077119e37dc46d4caf907a1c0a647c193174131be1a7838a98d7200c2fa4c698da218d262ac6d3071d31161a483b8987f05e40a740a181ea02823d9c2db0f65309e263831f0cbe1a625fcc4cd03d61ca42dc4bf1842e444a5e7c5a7209d2f361e0890c979729b41e28976978f0f144bc4bc3882e42825e0c6e50db61b845bb4bb9991e2e94647815d17792166229885891c30ef41758e58904323844108bfe91c3115447048c5806623122bcc1150af12ebe02e80ef1c6d2eb6109830d04c52eae0778fda974313fc2c04b9f8daa3ad45c4c5e90061234e1fc8e12919b0ef41f748cb8c3244a2463c2211cbd231606d908500cd230e262857b0b71226e0868ed0912b17ac2398662910f079c1f64697843209e234ac69501aa1a5a43ac2c705e921ce77481868e871d0c3ce486785da013404d48658a92153c2aa8b1e90c3012403640cb8db2175c8858702810f182c898405380a6021c22a805f00ba11442268bad174e2ec45e08bab1be2172c84a8baf0a4a032c39a88d28197017c02e80cb003e15742b488c710c2232c0b8856d03fe06745d04863836e027242fc1b303e5216e01d91948f571e74131473b8ad616d231bc57b033914460e380e91d4d103e1b6906885e3071c07180352309060628786d4810f014c22a80530a52060428888cd0ac6021c39d91468303014c226845100ba0bc45f691710c6e056429480870302103c3d583a710c11eae01180151cde44f2207c05d00c6017c43388d302e2173c29f418180a61134228805d05e22fb431b81590a5215744638895019e032c02f805d003e2184465817103fe21d40ce9111177206045c4912317f215b42e78bfc85e318dc0ac80530a52021c20782f10f56173484a889a8f57144446685630e770e9c46945119cde32e446285570aba23aa178c06300be218429f85cd05e1103e0ac852900c6017c02e817110c214fc2e582f190c632e42b18866810f18dc043815900a6017c02e84551749021e8a4805d00a6234402e8061019e02f4043916309e1021e39d84850c6e017404382f1170a00ec02f8ba5020e14445de840f038e083c290875b0ef604c2288c08700a6017c02e85cd02ea4254288473b810e014c06780bd00be0174011801509d610ac737840f0b9a05d4288cbdb0a4a2182207c05d00be021c5d2805302de45dc5de42f1819e02f424d823789d605f639b84ec823b07542958130810f1154029c17d0c6e017c03180531996055c08e805d22ea459c0ba8df10b9a425442f8da680a704740be8637019e02f40318023002a103c39d805302ca11746c38d891a52018c4398c5501b600d424280870e9e019a043c0db00c6017c66280611a9200d400f8759010a021c14b81a3035634b467a82e310b6359c3cd90a906de3602029c73b023a18dc0be803500c6008c00a80e5110e055c083805305e221cc65783011d861d343a787551d421dc43a18745052e2e7c10982650c12144421785f105ca08da288c7ab019602f400a8511084204940d1809b05b20cbc3508205074e192a3d5c0bd0046005404e842b03461eaa178c063019e02f41788f9d11c1014e443815701ca033c06580bd00c60184029886511c231bc5e08d631bc20c04761874d0e9e1d647d188c31bcd2f060118015176f125470a8b87a07a10aa432c88702ae039401a8063170e32bc761874d0e9e1ddc3ac8743052e2e7c432845d18d521961098023002a21941738485046e17c42164b87819e02f401180151a521254242815701ca00d4033874d0e9e1ddc3ac8297188a0c044328b870d7238b2432c0630042021404381ab23020b6416f886519e2419c6954b8780c6014c6368c6911870754856488781ca00d4031805f08ba059466f806719c61d3c3aa87590e8a21cc6138887090a021c1738297197d221e02f806300c2330c18080cf017a008c00a84ed085a1a842fe832f05ce32fa439c0cf1ecd2196031805f197e34f40838fce8e7705f4031915f023a)))) (q (q (ReplayFast.packedGroup 6 0x1c0439c5197805600b416b80d50905454e06880d322a5463e18e81e307d546161e08a7ca30327cc8bcc3c114d9442e1e08a70984f06a400a82af08be46048cb9185233a309c554910b1559309e8ce9185232e0abc22f8c2722be45e4551918f148946762ae9185a32e117c8c2919d15522aac54f8aad0e6a3474550519da30a464e3968aaaa30b45e48cb82af08be46748c99185234619547f78adca3272b1c560919315954676157845f0e5a2b248c286570bb22b7a8cbcaa7232e15645688561124e45fe0ff905aa2f30b0c04c91790047008c8bf5197954e155c568873515d9460600a81a905860abc22f81ad0e5e465c8ce91a1234a15745518099055e176432b881f0fee460439b8aa0a303460480851a5955a117c8c291a38cae176457051a18e662aac22f91851fde1ccc2ab873716ad46768ce919f953e1cdc2ac8abea33b1ccc5645197954e15743998aeca32b0cec17d5179a2f242c425d848308123b728c2c09908be46128c9c655103220a433890f10d4a103426890b0a31f176436e90fb0cad309e04c84c7184e120c3798407081206fc1da86d4a31b07dc06b5185903e1fdc7f6918182f606fa0d6c099035a10748bc917f819e120a0d6c099216206b425d85ff0812120a8afc3dd22bd45e603f841d084a45de0189171831e06fa8b3c7f710aa1c420d4c1a91d81458e37c8536a2bf1bdc395515b8452086c300515385ae00bc24141a9835222042ae9149a226280a8a3cb2f1c97392c42851458d9e1b2429b513d871a44c60f0810d03390dc688d8370a23b15644fc511b825214fa889c3c9130d409e8138a00a223131c34d510b8caa1b5c87dccaf103543b67f38a04a15b0f340bd83b8a15318f42ee907aa13718f48bf509582f60f3440983410771421640c902990521a92597c6df0ce61c42593cb27165d06a600a872d0352117c39a902920fb379c4ff5029a05227e45028a011a3a27da83dc6ed0c5d40a643b8fe7079225ec68e8984a04f0f244c24b278ce62c9a7f3c3c913113f7e338867516b13f6e3388675165130fe2c6858f161906a600a8c3f03513f2e5688aed154e2bbc7338ac49f7313e48764e6789f243b436b8e669f3b00c41ab8ecb8a121b5261fc4c708d6137c06980cf06761ccc1618e5500fe117c35f872f0e6e3b2c2518097006219141ab82bf187e0ee41f688371f0314240a29028987f0abc0bd8c3f1eba2202765c4991d960bec5cbc04f085d06a619d801509060fec20481a90bfe181417781ad8d72128a0d4c01509061ccc7ce83fb080e008c72a807f035a0bbc0d48b971f72326424183fb08123954251872f1f952e5e7c082bf01ae43f40ed8b97077106a61778fb909061ccc1fd84091caa128c39781a91f9721dc4408fcb079a0f244bd8987147a26227e5c3b90d9a0f2435c898712fe1acc31784150196260251ec58d109506a67dc8733147a117c1578fb90e5e06a251eca13145e156451e4f8189ca128a0d6c01509061ccc7ce840700460afc72a807f05f6024406b8737035a43f40ed83b90d9a150464c8fcb10ed32664fc8a030a9a27d20d6c45f002a120c0118f9d0e660bec03f82bf0122035c39b8f8107c20f6c0d68de719320d0c7e7c3c912d506b615781ac9f030abc1dc872f068206b46f38c9990ee22041e4897b130e26244bf84f90dae176473290ec835b27fc0d4c9f712ca27e45028f810b1a06a40d68c989f970f244c3854d12f13e7619d80151f3a0bec7e5824f1f72120c1fd84a30e5e1ae443b8881079225ec4c4897f0b1a10546ef4fcb890605ec1fd8409055e117c4ff84a3231e3e067c089f29f7313847634f9d802a120c0bd83fb08120abc22f82ef0c0a3e743978737187f379c1e4887712f626244bf8c3f2021399e73387029f471fbc7f64f9d855e27fc4408f8193ee27ec7f68c3f8bb2409c3fa4015802a02640df903108da11c40c8818d1f0105de61f81769f0302647c08f9d05f53e0603f8f809f3b3e6419c8f029f33008406682d69f03086c1268ee89eeb02640df4f6381a208327aec55713f118363378b2c8a8710e43064015802a150a32cc5db0cea19627a3c21b0c09150e2a18df70a8636227a2c4410c713ba616b80cd00613b3e31f86008a871604369904f0772150c767873511020f244c3854712f13b3e1578ee91d9e0f244c1845f12fa0f344c4898512f23b5c74686549e7f013c2514ecf8e5a3b3a774c7331d9f2204511c3c9130e15644be45438b021b4c1dc83cd209e0abc22f8ecf1dd2150c39a89ff140a280432a8671102e214c38986d70dc2288a78ac8531dad3c2640b88530e253ba639885429d9f413c39b8543910227e42a189f49c6f1094654c25b0c09005600a8e371d81329e64f8ca90e1e329a725c83d1db138de161819908da11c403f886d1c6e00c427180911c95375633990a292e3076406b4969884a128a43bc3c912f9005600a89690586066400a897108da11c403f8dd510ee3b3a6eac2c3033200544b8846d08e201fc25188771c6e37540184121823e0484480401592e2005276ec24f0c09005600a855717953b4612786069cbf10cc2fa40158586066400a846d08e201fc76884f1017a397a768c46d00fe13944368e369d9f38dc72fce5f006138ce36b8e0c802b00542ab8e329d970bec2fe86be9d87093c3004ec19bee362200ac2c30332) (ReplayFast.packedGroup 6 0x46840118f15a2ee3c548585177802a385428e511384624832822c6fb0bd21b525cfc231222525962c8858d168508c68e1898f0e5e470c4b2802f0906131c06980d506aa006c00a82310046395403f845f208a281428f840d22ee2e7c4fe51a5918e0eda822cc2713f52e7e5cf85d9055e41147f751778bb241148f74c278842147a4b2c01500fe470c0118965234237ec8d491bb0a39259600a91c3004601fc4b28c271f9637ec01181a90a3a12648bb4fcb812a108c2514fb9877a0ee418e82d0984f12ec70a8483080e14724b2c9650463470c118898f890200740178023235a0052118c72f184e00548e183c9131e475c39b856304613e4e1e389b49e2b45dc4eac2c31e2908c62ec8ad713621b5c1188e0c931f176400a873708be27548d491af12fa26244bd898f0b1a26047dc866d0c824692613c7370e5e00541e491c3184e475c8fc845f1f963e4c8e391e9241616341e381ad1369309e00a8c2712fd475e8d48f14984f475c61391dca4270d3c8844b9f8bd22e7c1db86cb07da09dc31c4b9f80560d545cf83b70df60fb28ddc4992375484636883b6a3af10847e591d70946120c06a80c301a6196404d80191421483e2068e0aa413178c1218600a40f177431d85fea3e7147420690a0a3e3103428e51e5869e0f641db51c3a07a0052856c04f0a39258e8568e7c802b00544b18aa6a23b19d48f78e8d2145272e1e389ca92c71ccc4b150fb869e1bc436a46598cb20b424b1c72f12c53f2e25d91d709053e4e72a85dd0c7647c42ff84c7083a120a4b1c73712c5399e1f683b6931f1b5c87d91ee92c7005473389631f26263a7dcc6511d1a455a7c9c015078e44744d54f47869e0efa705ce0b2205263e72a845f08fe12042638409153e2ab45558aa10b1a06b4552886d0df2263a733c01513e506b68f78e8d035900563978014947327544b24a23880e14da4eac3c923e525968f28964939f0f1c4e7486d8c8218ba00ac7330e6e005232cc5e31e8d00564b1801508be3f2a00ac7330e6e258c7c980151caa475c24184c70902137c8f891e708be1964564886d15a9196622f8a390ab22afc1e386d713aa196441d8ed88cb3176c27c87f1103220cc7f68a230cb128e64fb89f91f72163473387f7147221540d6486d9f7216343fb885515ce06b633a86df0e2100567c98963002a470c240401590da258c0d680150132091c17c4f939f26258c22f91e7240e4822906c3c71375482e1e389b0a41327dc5018e6713f1481e8f483c71362399c4dd51e9878e26ba8f3ca05238f0f1c4de4f9392c63e4c88e845f0aba2b5456f8ac91f721fcc3fa8803102e3fbc15791c71531447643680151e293e4e57a855915ad3c5619d90e894470abc5114e3381e2026a511c17b14270d041de4a11833a3e4c1dd4a0d8ffe20e24b1c72f12c5264e2eb86d91c19259e1a186e70d8d258e8f48a23223a258c902888092c71cdc399845f223a479c4b38a23154e258c8528aa113232aac4c7c54d1539258e4c98963131e264411885d91c65259e5098967143228445078193214a33c42c08a0d055e1b4c7f783b9102e0f3478a50138c0e18042129012a40b11b40c98cf10b021b3c3698e590772181418e849905a206f48fb802121f9480e3688e58a4030d3c37d838ea1eb141487a51ff8afa1b5288ed11d14461ccc8fec9bb078e280a88ed11d23ce47a42368a2323e6064c67885810da60ee418e82d1004247dc8fdd0fd037547e61e389b2a23b1cdc88e51f7811e06fa8fac2751e1947ce1e38960901b124c40685f68147012c05151e9944647a467891e712ca0f1c6788960a22b101c88a51f18c764754319827b0d7d47be2ed86750ca13386670902ea3d70f1c4d551e9a3ce288c67091eb23d147b61e389b6a3d70f1c8178960a3d340bc4b251e794460f248f2c3cb133d478e025809ca3c309d431c51df86760bd28eec33b2381476e1e489f8a3b31b6c55e51c797860cec11682f4a3871024322903e9447470c3998a23238e22028e9cbab05f5288e8e18a2323a5475e20483fb0c8a17fa511c737238e288a8eac5dd0c7618028e9c737223a280a8e8c50d033216028e7c4bb08f9473604082faa3970d3c83b51c98802130c23e51c783261604671850d080e0b0c23e8e41238b024c0df51c3802a33c443651c1849e0bd27f3c3fb1db93e4e0ce8f9290db1cdc4364f5d869e0f6c1db486d8e6621b439788811eba21dc22f8f5d07923f9c4c38e6712f546fe1de91bd876e078c0ce51bb86760bda8d7c4970d7a0bda436c07f002a11c42368ce3032e066443691aea373025c17b51af9e020bd417b8097047e00c28a9c4950976145c28084ff0905309e00a8c272352454c8cb8e011eea46ba8dbc6f50da946be8d78014a36b12ec27851b38dda18e28d8c6f90c7146be8d48ec0a35b01fc6c4517780fe0fec8bb51ab8b2215ba8d4c2c300fe309c0118d89003a108c04b91a7890612ec25151a586761afa8d0c01d0846025c24184df09453ba606983ec9b1337ec28c4b3b8b1e2cea613c07f09fe11c42368581184e3e646c48099032206340d491a11dd136266c484ff0b02309c6fb4d8989fe16046138d88a347206c4019102a343086c15e82fb01ae03f482d4c2788e201fc0c9886d03320b0c27f80310353108c28e4015802a06a404c8c2722a6465c70081bea33b)) (q (ReplayFast.packedGroup 6 0x8c0c9834910f128be22f90ea90f339641b44023804628dc39691ea8c77131423f425d84a6180a124c5070da9008e01182490e7247ac32280530692492c0c7825d141248d42ff8601083a38422e4c45f081a1272124c5c904922a8412480230aba2b52124c5c9004609242ab8aad153e2a9c31d8461151518ee2c68d1d035a158c595863b166909262e4802323d60d2412e8a092356063c2ab8aad153e2a9c1a48a8b0b1a11840d688010ac62cac2ee86f923161b54283925a8047191c43c8a2f242e1ccc5338023083a09244fc8a2f242e1ccc5338023083a092443c85c92049092652083491ff60ef40f1818f0492390c809839900420332124c24922823842517ca2f24ce2a42517c8790b9212148f78a2f24d22a8473a926b8a8a157c4a15269890a499e2e4887923de28bc73a8a3b8aae4992517c34904ba17248d5818b031e28245178a3b24b600848a0d141019949962a585651269496e2158e110c0528ee283925a819b0d245048031147603341f68ffaa4b71bbc51786d484bb09741b451ef93f240962ab89f290f30d6c8f5872d10f12706929887d809a06fa43cd1eb0b92496c43c81930e6632e48f7902490f3496c90591eb078e471c8f689af10f226a42308d1d0e6626e243cc87910fa485c4e0526389ae1aa28d5d1ab1f72396400d802f0856180a930c39d0e15008e90b8023246a17fa92fc39f0e15270691a89c0a0970ef482583b88cb3064c2e4834f0cb11ffe3ff8826a04b46ac812525d8cde2d6a92dc64723d5491665c864723df47bc2128a67248927062ff8601083a270292cc6710dc61c4292bc4c508f919661de83b9063a1962637c19318de160a812d03f204a161292ac26f0c6946960a091a494270abc5095253837606fc078809ea4a313e470246598cb20b44927c01b005e10aa926c049054d492e8d58e590c0141d62ee9074a18713e486152498c8a095430352358bc6178491a52478b4e4292922d1ab0bfe180420e8e5b2469490e20e8604a3d747ac921855d1405490e2ae920ca483014c91551eb8b9227cc2e491eaa45b157c8ae4ff39fe61c0a914d1eb13e525a604a8968a42f007404a8425234d480e2b18b20a35f16342794a658aae2992517c18f0316064c03d85e30bc239045179234a3571b442f18fb8a2e7158c5504a17a2e628cc2ab8a16a2e7158c2ae8a0e94b3157452c515d92aa155c49e50a9812a06fa73fc0c5235d37ae25f846d0939326626285ba94cf01e403f80bb01922232400c801106d29068ad8a3a945748ac1db4865906e155c2b1893d10ca2c4a41bca2b0aba20da51dd241246928ae5878551163d282603d80271f7127061219234932303fc73f48378a8a2d0a011c0bd004520062ab8990819f1b5c36e86d914cd008e067802309e212722e4c51f0842107c2138a3b0b920d2473a90bb06d2092472c922d246a062c8ae45c99cde28ec396851f084228ec39984e9193220dc2d98a091456286c26c8a2d148214640bd84f5138220042e481ed038242dc077922902f20e7c8364a3b8a3e109c20f8a3b069242ec1b4824900a648d264cc4ff191e064c2c284c5242d290673990b7037d28ee7378837193128de1a4825306d128c62ed866f0ca509ce31a862f04e61a6a516c5650a962442515ca1b146228ac3768e55215128ae5058a2b147611846f54a1b943628b42c58a24946328845058a2b1476290451b858b2405286e2c7858d143528be2dc91729413289c50e8a09145e28d451884612355490606682d0a47f48fc489855514393b5e5108ed7148148fe2b3854d122148f691183b9247707740dd49c18fe227fc4f88e0513ed20de4e0872d106d48e61dc83bb00fa48aa91bc07b00fa0eea41bce6f106d42f605d80c5041a42f291ad22b006248ce0c78fb8a45f444c0c7922ea46315a42a88942a45f444c8d2818b029548b685d81c1037642dc0c780bd006148ae1aa8357006148a60fe81c101de05c2913c5e30455294e5298a5121d6293a912c6dd0db6291a911c1bb037e03c410651a7a34e1282910c4a1243f03d4278521d86260b4252fc6db0dba297a8d2c34f07ba1bdc8d28392a437049474881f29383270427f81930b0a323c262851d242f108490ac3fb08f946b633891569383270473785b293870d542f186d49383471c28f920b235a48548f6921723d210841e389c31a3a1184737854b138141962ed867520ca428a90cc63d0e15485e399920c9387270c23089c30b1a13a46f5c4d31bd548562b1920aa40b163c557520388c206b28fac6fb23e947be2ff92030c0d32be657882aa133426476c51d78ce61a928e1c6350c6246ee2658440a35b01fc8d684c5118616e48d7c0d103d6398a854c5dd0c7a42a28d6cc8f184e1204680c4071a0146ae27d859120c215ba8d4c5910e2142a68548635098e0c8c34d51a189f646aa4eac6f1069e0edc1dc88c70316063c4ea51778c8638c2889c34f07ba0ee278ac2af19c30d3c1ee83b698df33c49028ce0973f10e46b0498f87f6120200ac0152386263a118c1490a81005611889ff173e31bc04c8015238646840118f1501324684011807f1bf60b0c11f82f898df08c48f64b9fa0fa08c639982309677163459d49d5872631bc1cf814a8463470c4c78231140600548e1802300fe2e7c88991a122ee27546fd5177973e444c04c80152386) (q (ReplayFast.packedGroup 6 0x24e456e92058aba15a4482493986922b741729051240a15742b48938a40b15742b4893f218624ea49ac55d0ad224d2483c5510ad2241a488c3c712212c462ae855116213fe62a88a9c961b15742a88b0c95bb481473989bb1ce62bb4172834915ba39cc55590511ff2430c2af895c9ff3157c4af4cdb8df218c2589cb130aa624f266ccff91ff526961e389a4974f336c5d3845319b13e9e29e8fa70a6d485e2ec90fea41b41b40dd4657855e195a905c1930b09231617388c4a40b39cc8fe51fb8d461d1a59dcb3b1c09195e22f8656a3ef030405f83eca3e70fe422251ed8bb2194256ec2e5019b0d241b48e5903160d9c56e80cca3d70c5c1f65063a0c629028d2c6fb0c6143ae50c8364a1a3173c0dd45438cde150a860c599214940a640390289fbf1b843718a629ce71cd40114e63818616f272fc3e103160ee2434c4f909f62c4a16ec66f05b9153e27184dd01ad0b96398802285c321a4702402385ca39cc1708e6f0a9e0b94011854d1565153e73182e58a9e0b94905454f85ca153c1a489f885cb158c1724c6f8ce2136427942e585ca48342a7834921812e263678501238528ce37c86d511d7179c5c448378bd249522a7c54f18de482a2a7cc6f15a231bc4f088eb106e176436b854e92c716444b1483791d631bc41b8a331cde2d162a88a1c946731bc737851f081a28cc590c551168928ce8288369045a31bc9178a5f214d20de4758c6f106e2c8451a856120a2255a504c41b0a3923ae63782e5146631bc1728e5f06d223ac5048fde93a339bc4e84c6f8ac631ba3c9c7e90f25430e33882dc92c720ec41c87f11bfe258c2b84a1f9cde287a854c19321524292637c2e518de4834860c2e5140542a62d4904a98df42a463740cda18209041288395019943062808518a1530da4504905580a63f7e12882411b11286612082510061272e4e58a189e130fb419283210c653b5e1a186e3102539fe2ad890a9cd3141c83b4837906e39a4739c023159939a67348023106e15645514e69906e398e01182e515bd20de17089e11cc6397c41b82e11cd246942b089249cd32b4452585d90dba40cc1168e0c9cc70b845504e5f9cbe0b862ab82e0967b09441b442e1967a48a216ec2dd1052201c40c90c705c22902728d1a3148120de41b89e11ca2156441b82e523f93946914883785ca394441b454f8a9e383272fc2e515a939461a48c6fa0a22cf417285590ab624aa59ec34920a20b945558567123d2cee87590a0891f3ff42474827a1a2209a57cc0b90f2e164a2d2c6e109f61644728871485cb0b942d289e095bb00ac9194a2d8b222be2509c0950381278690589f8939b064c23890a892533f7c92e8b608f7f0d0c37488128e2f290474687168a9f08b41b442e58a9e16942ab8e6f24510b762ec86a705ba0b9472f8a408e230e9c38545a5869241522a7c7330046153c56e854f0046169439687bf02f62b843888e75167626cc4f08ac08e232b8459d8ab30e222b022a7c7bf02f61ccc2d2854f1cea24a44e689d5a42e28024e6d0b5139a26b44d789d5136d273685a89cd13c30f1c4fa89ff13ab1b84771867122cd27361e389f69253398c2a7c7bf02f61ccc2d289d50a9e27344d689b90e2226ba2a7c9d50f7e05ec2d2854e90ab16342c78b3c8a9f1ccc2a790b5078e278442a871113e9153e55c854f125121561a490b513c21c4455b8855124f0e641b348558ce242d45239259109e201c3f88819218615c4520926509ea0b848f947118dc23b8c3fb88550e2219c42a7892693c32abc2a7892293ab1cb4496854f15791efe4ea87bf1cea47aa4eac7bf0e6628b439685a50f7e39a44ea873313c20f341dc8341216a0f1c4d189ad137226bc4db86e31ce5278639685a50f7e39a44ea873313c127362c689cc93c3485c8f690b50bb219c438b884f10a2206452082af077a0d041e389a3135a26bc37184fb1025275673a8733143627841a786f113aa31bc1e6851f13fe103488188051bfe3b5c338871693c339d450d873314260f341dc834113c227dc4ff89df140227d4739c5d924b213ec6434a139cea286c3998a1313fd278637086e313c1284e2ec89f713be28044fa86e31cee19c427d884f103220cc5098a409cd31efc731ce751cfd28b61a786f1073e27541de8e5907b2231c739833f071e06ec0b482a28f7f42f43df83cd1cc60304068820d03751efe5168f090b4a48f41a783410e66485c85a91ed0ce21c5c42887bf078e268c4d689030dc639a24a0c58d0b1e250285ac58d240928b691e834914593c2691e83491cff1cb48f34cb99e1229062ec86528b4b1cb40c98cb91cfe429428285a51482161273fc193248a1b4c7dc801b24a532e60c98e7f0dde43042828585197211c485a90a9a15248aa85ad0b51f7139fe0c9872d004648d436984ff0a163ee400d842f23ee39fc6f585baa3ef064c39692350da63ee48fb83b9077a00842c1846d23f549160c990150b0a39fc64c52358326161480a846d1cfe16ea90bc3c7137116d626285b4a3f33fb48f7c8690ca147ae01191aba3f227ea8c5d1ed13fd45068f489f698df3ee41de802b18dd43ae3f78804a04b3eec2244c6f805e143c113487989aa123a32cc0c30b75008e011819310f247ac399924510f247ac011872d032631bc73f865920961b4c2c284c5148311f400e925290f3) (ReplayFast.packedGroup 6 0x1ed63da832ca6f304042765377817e034c27653758222054290ac4bb24294da600c9368a6e707a40a75371809e00c420f934aa6df01d40398c28a6db1e0c3c6536b8bf64d2a3d4c21505b61ea29b4c02d08594d9e017802d06b23ad29b2c15518254d8e6a7836f1b1d3f1607b8fc49ed703ac7b553618bba18f4300535fa446076c0dd52b7821a4ada9aec0f704194d6e26184010891003600693598022391a9abc58f124207bc4bc535595ae24b40f78988a6a70fec92b4ecf8bba3b3a9a8c4b90cf94d3e74182a2a69b11d42c2534b809e097a1b2c3a304a60d929a4c6cf0b0216142049256990f321c38a5347898a11ea73fc6d30d9a14ea482d3471212156448249d7939239fc4eb53478ace15844e353458b26060c3c187f8a687135420990e18d4a43842f94927868e249a9a0c5e50c614cfe40a8852a67b13548eb533b8bbe3b3a99cc4790afd0f460eb83d11d0f03b42558e86a62717644058817262617d2842d0850ca14cde02792aca66b169c7eb405f80be48e40868030a667182c6d45331900e1fac2fc835f0a294cbe7f084bd0a6d4cb616582bf00453aa60ec807b01fe3aa2995c1d50a4e4aa2788c0fb00ba07ac7885329821207140c1422985a60b3c11486629a87170c0e58d42a64f043431b53258976125c050809d003a012c43a847c9eb307547ac53238cbe3782990c5df0cc94c7e2f290028e4f1b3436581930e4e405298ecd950c16363a98dc45f0cc54c662278ddc995f32bc3534bc582ae05545e253178da21b241c753159792182c5ea5313948208b415782f4a6234644302530fa0060b1c90847a384261e8c5d6530b82aa4c2a986c09909412ebe0f58bae9a43037c6904d0d81ba3432130c05904c13bae0ac8eea8f73015c3dc530b838e4aa2984c7a10ea6019c0028264970701cc5c14e79808e39e21d2d27f07494c1e07f8ed4a60b0afc1dd4b119622166458ec55d0ac62c7273bc58d1ced4c0e06080c30d354c0606880d30d354bfe03c807f09414bf603d807f0b094bee0a292f98a7a4a6c29d52f780f601fc0628f2b21a94bd609c838ea5e71b2c3668116a5e349e49424337866e1a1435f52ef8bba4bb637d827523854b7e077809ea4932994924864524124b7a924c42724914bae2f1824304da0d4411552e984da08aa973c7830e9d18a631486d4a5cb492c0e052e38afe16147ec81e501ad4b8637d8634a5bf42ec6c4c0531b11299639b926894b3296453252dd89fe140c70052db83ba078c0de52d98bc6091c300515ba2b60b5a7b1c0c11ec54b5e0ec8e0096a306440df4b3f86a638024b2c965167e2d4296ac4df21e54b4e018818f24713e561a7927284931bf41244bc197823e52968c1dd20953fe62ae8ff8a59f166482752cd88722d32965c41f225d4b2633f86649a5f1c3c6974ecb8df23b2a963c1dd258b4a1c10652c380f601f41de4da19b1a36743878da0a55b01fc95652c18b72230c95fc1eb07714af693c910699b712fc2dd46338c66336c71e5233832248ca95dc31305a5441e2829106a5730c4c18c8664a56f07840a552b5809e17fa959c21b05a94ac60f0810d02914abe3f79010a55b0fec0184a838ac6157454152ab81aa0b3a954c10702614a9e18e82d6a54b101c23d52a3871e0e2c0f3814a8d63177c3584a598ac62962731c0bf1cc54a8664c8584a53f06dc0bc529d864a1a7a94dc4c908852a2654489daa53314ac5c14cb188e212725deccb117794a5e7da91290d7d4a4e286819125264a5692b8584a52715fc2c0847d032239020c6c18d0b0129fe1e18a7ea52349fc1b3528f8df649e436a528d820e071c753528b87f249fa918c56324614a261c781110da94a1e06080bf07d52a265bd82b315114a1637e8eca86cb18043688364a50719a434282cea50318043688368a4ff0d2c1a68030a4f30d4493c4ef7809a3bda93ec9d70aae272293dc0c101861a7a358c6b10cc949e61a98030a4ef12fc27552759b4e36bc2298bda996b016465a4c3f94fa0f3c52a4b3f8b1e2cfa4a6cc3f129948b60a4853ea2bb48b48ae8565163d24d68778369069600c2172c93505c9499e93392038aba480a939c6fd1d0149c604c849ea4df05041c4526d8da60e2a532ca6514b949a68b98aab0aae2b528b9c55d22e5499e59c855716c52c5e0ff85d2929b2c3c2c88b16928325044a685911285253e4a792658b16252a92eca6d079e291292dcac90b1a2b5292aca710b2229ba7efc6d71fbd492e06180d3041949160ef85baa31b07f48c64ce383ba0faa358c5df1d86177c33484c7049e0bd43588ce29ac7085c6b15235811a0702919c50d0b0148be2d181470a813e5636c8b4699c7180417a863f1c4927462ef82c70cca27440c98ce307760c9439481eb1f29274691789d09417134c505522f858e0264861c24f05f1392e7259156a0c73b343c54fe78e4a1b524e8c2c70bbe19a433284c71fce11ea49ac9d10a8e24d2589c67109e528862a88a2095bb418c8264a1f8aa22af24e8ca9d0aaa247a485c9c90abe242a49ccaab0abe24aa172cb131576152449540cd80461cdc56e82e51272033450f922f0aa2274250fc5511cde274a066cadd05ca24e406690c3078e154450f50c3a18648be36b920fa41e147a861c2e523cd24e656e89390aba26aa49cc93923160b948f390c3078e280249cc34920a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c608546d83ba079c604815b180951ae11382d69f370b5c24183ab1f3551a62589467a08e306aa32c0e528c750e45bf5461982e387460c4ea383b607646028ea3180d517ea178c148fa31e5c3e8545da12e059c0ed8c08a8b7100c28e5459a0ce2dfa88cc0e52231508ea118c20a8af0c1488c54559dda302aa29c28318253ac6a198eb0a8a3132c2245433806e510a8a1c30306223044611810109823bf2790c0fd1e41446661082871821419e1448c129ca73044715c29d182509a61d68186801f074c02b836f1c561d9c764879f001e09a2715c0090016450a5aec6a301da0bf4190831d181a303c8338c0b1d7a394ca194b1185fa0c5418b8c0d182a085c1b782690efa446233bcc23018212b425b84b90966307460c8c1f18364eb472a8e6f0b32169c715873324ce19dc5888b5d0aae2cc2a27c45d16fd513630d8c20a897114c60e544982a6056c770c14918090b6e17f82db1e2e3b82a23c1eb0e52197c7b254458d460cbaa21cc1304fa302aa20c64d05ad50a6a148c0a8fa71f443e98e491d1e04c4a1fc00f04c9509e02e80f901ad3bd60e483030ec505ae77a943f02d6304a783c301060e30447838c0e9deb05a4a138ef51839509e0a084a9094e12b460c8c1b1846509c9ad543f96fe3bd4a1ec45d18393bd60a08ef516fe05e41be837508aa30647dd8e12a877100470950799d6a41e2a1cd413184150de16d8c0ea86b11448494f11896a3c4460f543385b60cbaa18c37b18254e9e26293a6827b04f41c6542f86ee304aa16c0590eda391c3ed801108d119e61d7870d01860c7417588e1067e193434686a10cf2308a843c075210d50ae6079215a0d2301a8c1c2671be63a840009182a0cf114ca154fb9892a4852411c2db10453c4625784a91836307403f8f109d0b15ec72a4e6186020164723876b1d0a084410b87fb05b2303c33d90671cc219341d78fb8a8572dfca14c2951825509e30c8c209df7301484b8efaa84b09f460954238516304a70bc1e72842052400c845108aa307470b8b7ea843304ca0fc16d283b11545bf541b864a1ca49fb929c9fa712a425b8c1d18463e3c394888509ca3f4aa0cc1c32832302479e816b021e04340a78c0703a2073c60f8c1518f203048fb83e50b4248f41045419838a072c6038c1f256241b40b6853116fe505e22a8c18a82b021c60c54138542304a77ac16d18250fce30583f3096e10ea30bc5210a62341460f84f109721c3c0eb8ef48c23185c3085411a2ba503e2ae85690ac624da642c33b278d279ea0283c313cd30ae6158c84987f30fc5708a4f01962bd261fcc3f149e032ca06ca4d079e29d24dec9a3134e0f3c4de46978d2e0ab2a05cc3f15e931ee52583cf14e5275e0af816502ce31ea482c90513ad502629a86d4828f051c37e853aa80f13ec2b75405878e0f044d35403979a2472a00c15b02694ffe0e3852902694ff608387b8a7f712e43b151efa3de0be29a0c67f26814fe61de81e3076d4fde368865d11994fd62dc92f701ad4fce229844b17dd4fc681f8428a7df006c017842e9fa305e47e881709cf70e5473d4c2d80f201f461651ef802e009c19d825e8adf11848f7856ea5ef032497b52c3818e031403e807b27c64b0a9f6c28305e54fae36686d10c5d4fa67c68666a5870fb41dd52618de24982861c0c7018a1cb496183ea9d3712bc74d4c3980f201f48614c31986230e29f3c0c507d931a63668c68a7cb02ec00b806c9e8f01f403d83dd1e8d4f8e1a792c2a7c301fc03e8668a07301f403d90388f9b20fc3e68d18a7bf00bc0168358a7bb3a0c17d53db89f611843df881b0ca14f66210919120453e6617c82fb1f323c0a9ebc2ed062e0ef40f180d6a1e3128c24f840d08be43c29ead3d3058628aa9e9c031033248e29e8c46d0b3615fa9e7c5df005a0b1c1ab90031ef20ef4263819908f54f3603e807f1ef132a62138ca8a7970b1c43a82f901e602729e4c5e3048e408a9e3c24b05e93b962638f54904b3b9441253c58c72192a9e1c10702654f0624c8fe2a77f201c2fc53bd892e03d425d84eca777084c9dcc30104c94ede3ac820e90b7072c42d53b589363f8a9d9c1d325514ec607e82faa70f05c4150817296af2c942ab8b56929f15744a74b1b87364e1a4a7c563163525064a0894f12ad4ebe37d8392a75b17943324cd19aae33441b78d929fe7176c3378ff2a75717943438664a753023417d531386524c4a9d3c4070aee120a9d2c2c307793d7e00d8f5ea74703947764909878e24229d0c4d50d554bc69788030a73f11d467a539d899a13147ee52bf83ca4afa9cdc6f30d0e18c29ccc50525493a2e1818e8a804300bc0138021003628aa3dac7b51dd94e5e27f834f03323c7a9cac6fd028214f28abc58d22ad486e08381c724354b7e02292dea71713ec85c5387828205d28ffd1ff07794b26266938699cf17949644c2ba716339c6155393872a3eaa9c8c6730dbe13ca9c7c67f1fb94e3603e831f260d4e2e0d88c2aa4db1b2c9364a4f95d229dc1e78a4ea71314a49854ceb863e0b5a645c4bd088d30f63229000985f30bc0d581a5187930be61781b119d530e660c8c95034e322a615cc39034a30aa673c1ab19cd1e663cc875ea70f0c9434d53858f221eda085c10b02614e0e11382cea703078c1d98fc6a6ff1314890537d8ad606729bdc69b0c61) (ReplayFast.packedGroup 6 0x16540868c0700e602bc0e78307181a01640878111004a007c3cd80d709ce1db43ed876b0f5a0f34082802b07ee1a043128c0f042e359c1e582b48d0301643cd864d08d215ac29986d50cba1a02299c7230a6616f23e1c2030b2a04346038073015e073c1838c0d00b200b40878111004a007c3cd80d709ce1db43ed83310f0e0f34082802b183e1f0c60d856d1a320eb460786250cba193436a846907ee306429a94508f87301c34c87b78b02120a34cc0590c9a197c340cd63181d139e2738c1f096a12c460c8c1b28a21f0ca0444e78f361e2460c84a9183a139c2578c1a89cf1a6427284e724ae221434086d50a6616ea3c4c53128a10cc61018595021a301c0e78307181a01640398111021e02bc01680b90fa2307c19884a9094e306460d85311f7e4d6a198c02d021e0444101810d180e073c03980af060e303402c85950172009400f879b094a1f4460f87b70f420f340158c1d1e26304419886a10f1230642578c1b0d32182475e8c0f0cbe189234cc6990d3a196c422c7230da91f4625a8c190f133efc8944595803e00943cd80d901ce035c2608c1c840704346038307181a007c012879b1846080c06c80e701ae307425e84bf0976306460f8c1b0ada14942ca462d8c9a18946074595a1661f4442242039846043460381cf060e303402c8073015e080c3c480b90ece1e5c3e7862d0a42165460c860b11c34d6421d45958a42043460381cf005a14c460f870f0b2a3ed460e462d821a301c03980af039e0c1c60680590f121dac3fd802d11c2307c316860b088a3062316c70f015e4d44326862c91c31e240168fa91832304c470941f26e523861838c0d0c1604346038073015e073c8be4789821e043425c84b70966307c60c8c1b1cae4d6a101cc23060e303402c810d005a1e6c30487890df21bcc37d814f0c5a080c25684b7183a384c60c42038c9a18246118c07039e01cc057876b01721fec3c8867d0e1e307c9ce8153039e007c012879b01ae16ec2df820303ea3022316c10d180e073c1e68307181a043c057802b0c591e263048c23021a301c0e783cd060e3034088810f015e00ac36a85e50c5b189460790870c53043c086802d097212b425b8c1f183a306472b8e128c4b0ee416b4307a8620444087802b04f20c1c60c86250c5a1b52183c111021e00ac13c810d180e02bc314906716fe446418381d1183e12fca25461588d20eaca204307860e419c5bf8c23096e016c03986150f1118a6a2c8025003e1e6c06b80d90222043c0158279060e308c25b805b021a301c03980af0c2a18a43c4d433105918a6012801f0f36035c0e28c0908a6424a30ac79b02a6053c37c86d50c2a3082057c2fd0c52308c01580af0f12513413c4789815e514c608830328bd18a6a2b80ae8c47346460d43078c4618a2057c0a905fa04140168019003e0094015879b181a0c3c1868301060e308c60a8c11181e3a8c60e80af1a2a035ca138c0916fe3c1c1d5922b0766301c3c482d111c23c0460590730d32307c76a81110a1a3014241815b18363bb49738d189dab3efc76a4789981a0c1c607830d182a3c1c1d9802d004a007c00c922b015e0c3c611802b0f3619743c48c1f215e14247ce8533022d42be39494470a1a16f23c4cc0d060e303c1878c230cbe306c326830d182a3c1c1d98c0707560c046088025015e007c68a8c091d46307405b80b3020a00b42e2856d1a321e243ed87fd08d2164c1fb852123763062783cc0d060230443cd802505fa02bca138b7f061a305400f8ea3183a0c1c607830f184600b401582d70cba0f948078353250a1a1ca288ed588a63062057cc0d061a305417e879b1e0e0fac1878c23098e306c2658c1907ee133460f801f060e303c1808c11061a305405b80b1015e04140168019004a0eac91583b3180e15b468c87850f121f6c234864d11c2302c1098ed49e0f0c3c61184c71836132c60c83f7099a307c1838c0f060230441868c15016202bc17e810500561a3416882d705d60eac1d98c0b180e084c68c87851dab1cfc01b94629d470c3c611879b09823c1a3e1c4c70cb642ba1eac70d1812071c1b680d901761e6c032815b0206304c1bb8c1522860f543e1875104fa5152729c3191da932d67478bf08f37518c3cd943c81cf039ca314bad983a114ca31479b98421e6ca098b7e8f37508c6068059038630843cd8c1503ba079c0f181eb28da30246028c072102307c0718073196a30645d68e531c9220c46098521053a234c6088c17060200e44164e5398421e6c60a81eb183e51b40f181dd1812038c65a8c19175a301c0399423181a01640e187531dda302c72980b8975b12e42588c23175a306a729d423181a0c04a374cb58f3630540f18c0700e6077460480e303d6307c0f38c05210251b46109423181a070c25a852b023a32d47248c110ea63bb4a39479b98421e6c7294bad8802232a3cdd45d0f3630140ed8c0901c60784603807303d2307c61081c301a602fc5d681f50b7e13c4a118c0d061a01640e186a10d5e212461193fb0f612eb6a2e879b180a076c60480e303c2301c03981e9183e508c606830d00b2070c3c587910ec64c2425a860928d230623cdd45d284630341b7830d18422eb47518c0901c6461c3cd9470a8e70a4c6054bad8efe3a3ca118c0d06de30840e1916b175a0394a38cc0b28df)) (q (ReplayFast.packedGroup 6 0x129426484c3097a307c60d8c1d03aa01dc0738ec90a42111409984c9183e043c60284a503aa12f460e80e7015e130c60d807700ae1dac74786091842187c1338c0c8267518c1018c1128ca00b422186090882043c0579097026611a67249309089330341c2c61f1841080e1838c1d005a110c220801f004a1e6c1018101106a394c7818676860f50e4a274133821e30140828521212e04ca101c10f180a04140168203062a0c5c1898c0d182a303c22084430a42182488782b58efa2fc2101c10f180a02bc082802d003e00943cd80d7284e036407e8b7f1812056c0e387b900e6301c09cc113022a0c1a088c7850f3e085c1b78262821f04e40878c23063e303c18c8c1118420c9460a8c13021a301c1d69465052e1ea4605410f8272043c6088313062a303c60681110f3a080c3048ebc840704443ce8139021e304418a8c0d0626303c10b9415027203547984111821a301c09c810f18220c5c60a8313181e0eb418a8c0d042e080c06a80af020a00b475f87830576061c326864f0ad6120c60d410f821e30340868c0702720c8460a831b181e0eb4a3287a92885043ea328203027203540868c0700e600b415a8c1f0972043c5bf833118323e1ca328110866351943058111976650a2087c20300b204346038073015e1d9c3e7876b1d1e1e6c0878c190c16021c6f98011000a0db421d882d0a42054c0a7410f82720354088810f005a0c1e4268c20856b518c09c80d5005a0ad4a0b4203827203540868c070222043c01681d1183e50e45bf94170a623084722844882730434603802d02720e1460c820303a2307c15ac5310881080e012801f0f3604e406b83311812424c15a8c231e42304435184ad01b2080c60a8307181a0434603807309ce3982198c2b5184618a40868c07038a139c1988c1b056a308c012801f0f3604e406b80d9060e303402c8073015e0414016802b01721dac3c387fb08d2421c33e8c0f0c9a3e6a273c385183204e40168f8688d3043460381c502720e1460c802d0e1a3e1c1838c0d00b204346038073015e009400f879b0272035c06c80b90f0e0e1460c83311836080c60a8111021e04140168df3210e0db460783ef0756061c2b584830cc21b5429a8c210c3a11221c2c2b51846009400f879b0272035c06c8203182a0c1c606810d180e02bc30584b70c290cc615a8c23004a007c3cd813901ae03641018c15060e30340868c07015e12cc1988c190c161852198c139005a1104198870d056a308c2598025003e1e6c09c80d701b20c1c6068059021a301c039810f015e148472b8c1f03a215b405c87970b2d0cc615a8c230966009400f879b0272035c06c8203182a0c1c6068059021a301c039810f015e04141988c19070a051472b83ef183e0eac0e88e9f1a310e161988c19056a308c259845f004a007c3cd813901ae03641018c15060e30340868c07022202bc082802d089218242998f65183d0cc615a8c23060e30343058624856b009400f879b0272035c06c8203182a0c1c6068059021a301c0398111021e02bc01683310c22193415a8c1b0c5a0e1427386d50cba4fdc607836d028a085c744879d0f3e3afc3eb8767057605fc234438586621e6c1018c15070a0fb2316c79b021a043c0888203182a184415a8c1b0c123efc3128c18856b196c32f82b50da91846198813904063054088810f253a18446104625804a007c3cd813901ae03641018c15060e30340868c07015e12bc30ac615038a50d4604461580e637cc1b68e168a67016403981d11be602e41b6878707de0eac68c4331804a007c3cd813901ae03641018c15060e303402c810d180e01cc088810f015e0414016802b0e1a1c9439486d5183e07441988c1b096215b405c876b0eda1e1c3cb8e8f0fb634642cb83ab0a4211a416b8f6f181d11a632685e508d251441fb8c188663196c3db42b58e4a0e144664139860e303415a8139181e12941018c15021a301c3cd83311832132426184cb183e306c61181d10c9e3d3a198cbad056a04e460784a50186080c60a8307181a043460380af004a12f47a084bf1832308c60f860b03a2421a15ac0e7183a12f460c8269a872507209cc203182a04e46098379283104e609c84c309762eb460c4139821a301c03980af094a0c1c606805901721e1c3b687db04d2030c1018c15020a00640158c1b056a0b5c1d58d19183e132425f8c19183a114c5bf8e17027201b215acc1b1846129403980af00b21db43ed876b0ff6193480e82b50ada307c26484bf1832307430583f70cf6135423242b5894a00b400c846908ce0fd4242842d182d09a625281050056132c26684c71832307c60d856d1a320fdc30a4203860e303402c810d180e01cc08780af020a00ac1e681cf04061654198878704d2129426584cd098e1db460c8c1f18361f6c2b68d1907ee0eb4316846884d30cc43c382030b2a043460381cf079a0c1c60680730222043c057802b0f3609a43048fbf183214cc6078625056a193432f8c1f183612d42b6942c8a67073c0578105005a085c1d690871d7a061c257879d0ad6306c75f84830c9a0aea15ac6250cba197c36a85850a6509a6012801f0f36035c1988787040616540868c07039e0f341838c0d0222043c082802d0056139c3e182b518361a643128e3b181e15ac13442b5805a080c3e187891832) (q (ReplayFast.packedGroup 6 0x30640878c05003e00943cd8c1d1fc212fc60480d7038e03ec5bf815b0a5204b460f8011180e04c460c810f180a02bc0828ea700ee113c60d8c170af63852102c01f004a1e6c06c80e701ae12fc60e412d825a04e6a118c0c825b04e4604812d182204c460c843b1846182c0878c05015e304c10280e3066108160ea852b001904e60968c110262306421d8c230c160ad40878c050f360814234813906da0dbc1f28c14856b04c460c810f180a04141898317181e30541b782b51eb1081621d8c23025a30440088c07026230640878c05020a0eac0c78205062e30541b783d71e5a3d62102c12d182203f40988c190876308c305810f180a07542958011180e02bc00f879b08d2039c60e8ea9183620fc10281530fa511a60988c190876308c305810f180a075429580af001910ee0968c11021e30140ea8131183214ac0088c07015e04143cd83190b2a04cc7538ec90876054c1b6836f1812305407e83e5031e0812099c011180e00b4015807500ee303c0998c1a887704b460883190b2a043c60281d50262306429580af020a3a9c0ad936506630a6c5bf412d825a518a101c65f19d504b6a32810f180a07540988c190a56004460380af005a00ac006860b184604b403a8077181e306c18f8133898e197c16b8199090504b60878c05015e07540988c190a56044608290971d4d00367f4800d087500460988c19021e301402b80af00e60734a118c0d08d2304409994650c12004460f852b096a1db43ea88e0802304b460a802508d23044088801f0f360cc406b81330022308ca118c0d021e05ec97981311832301401680190e5214cc25784a91e22306c60e909316fe3f4c6048635105e1abc1b69323040514ce0088c23025a3054394802508d23044088801f0f36519419880d7021e30140e6807302f6015c0578105005a00643b287830a660db41f783ab2456061c08b856b0a12398a299c073284630340878c05039a11a46089465026618240578df2825b11a46089423181a043c602836f025911a60088c23284630340878c05039a01cc0988c19015e041400f80250f360c642ca833101ae509c07e810116fe302460e815b09524a643dc8c1f06da0dbc224cd0b18290cc60088c2302620cc460c41338022308c0988c1902660cc62608bac826730440878c0528463034099836f182a0db4088817b005a006400f80250f360cc410180110e3e308a198c1311832043c602879b02f64bcc0088c2318220444099836d284630341b78c150892307c2958025003e035ca3281cd015e01cc02b83310eda1ff43b28783020a00b4234870d0b2e15ac2b68c1b0cbe120a234c79b24f60fbc32f83ab0c451126012801f01ae00b400c802b0e524494a0d83ef24563e7485783bc8663043c6029423181a04cc1b78c1506da30440888011184605ec0988c19005a006400f80250f36129425a84af01ae307c60d8729224a197c101c3ef24562332099cc110222508c60681311832043c602801f004a1e6c0968c15026612942548f1101ae424c5bf882f181104ce6089465026504b608894652846303409981311832043c602801f004a1e6c25284a901ae307407d909316fe461c6044111a8ca00446119423181a043c0bd92f3180a07340988c19015e0414016879b01aa0c9418f8c15181e0dbc1d681110266061c25a84af0ad6307c60d84830d1e16f4284853c8023508c606810f180a07340988c19015e182c25b8011025a3044a32844906de11a460a412d802204c460c9423181a182c0878c050626303c2948b10802304c460c9423181a182c0878c05020a007c012879b0406004406c80e70272035c60e836f097e12ec60a8c1f18363c5c3e640118262306425b9423181a182c0878c05039a01cc02b80af0ed61db474787d5089214cc6088331010e2dfc0088005087604b44164533821e3014a118c0d182604c460c84b7039a02bc03980570ed63a3c305828f2266302a224c131183212dc0878c05039a02bc0399423181a182c6f942038262306425b9423181a182c0878c05039a01cc057836d1be604e60988c19021e3014082801f004a1e6c06c80e701ae307425f84bb183e34f460d4133826230640878c0500e6073408280af0a523b22098c2030892043c602802d026207540e68c1f180e132409c4131805a009400f8019021e3014099836f182a02bc1018609026211a41b6879b0a6630441f2922b106a307407383ed00ae421c6079069180e045c03985091c8e1dac10987fb181619e42204533840614cc3108627099602bc0988609021e3014099836f182a11a41b6802d0032007c012802b0f360f947ce84408a6702bca328131040618248438c0f021e3014099836f182a11a41b68c23184214cc7308073242914ce101861d0c26308c099836d005a006400f802500561e6c3518c1d1c263e741f24469862e0c746088c0f28ca421a098d463021e425c05580b5094a080c304810f180a02bc082802d08821484234813089cf30548418c0e84cf043c602801f004a1e6c1334203805a080c22142679f22040460a8efd06de3032101c13306da043c60280af020a00b400c802b01aa030c25284c9098612f413c8c1f1836307460681d500ee039c1b78c151826080c7538153088a01b463c8b7f02b63022101c02d0a421112099c10f180a02bc082802d0266) (ReplayFast.packedGroup 6 0x3f460481c71d2e0db401c807500e650aa01cc01f180a003c07e8c09038e040460e80d9018650e45bf8055105a000c01c8ea7182e114c2908fe518310036a1c8b7f0072003c06c943916fe00343cd845900ce424c10240a7814e04e2088c12f1d2a3bb2057c21920f1029e00f8c05182a074c00780d928722dfc8b5943916fe425c00fc00f014e040400f40a798220444606830128722dfc00780d908ba307484980af181204b43c88167014d02be0578269183214c460f943916fe003c06c80ff1812059c0e585c303e90446006879b022250c40a44111815e003c0608141284230642978535044a0e1413c40af815e3064006879b2842052a057c00d0f3605440a5816b02a60db400780d9018650e45bf8307183a424c0808c0902f230441bd837906fa0dd46068c15204a0c040e486092305003e007801f860e3072007c11104d2306425e806328722dfc15a9423181a51943cd81330262420c60780af0c12387460b8039001e1f643a8879f00ce04ac744400f84d2306425e80af0c12110c1f88c8b001e306c611879b00c604cc0989083181e193c00f8465090a3da40bf8c1f03961744604417f8a6217348b440af801e306c6118269183212f43cd8063026604c48418c0f0c9e508c6068217003e0ad4180800d1d7a1e743d28ebf0fae1f1c15d867b07561a84276848508ce15ac0bf80ae8267003c60d807704d2306425e801f00c60ad4a118c0d060251943cd831b210e04cc273431ba8722dfc304812c8267007c15a9423181a0c04a1c8b7f28ca0154006879b1c8e37cc002836d06de20b40998c048263305425e879b03a6075c0e48c05183e30242988e2d0b9a4542007c2691832411c3048c23184204c460a8269183238f400f82b528ca508c60683010a42003c602852f080212f4a1c8b7f109a0c6c98487970c2d0c6e006879b02a605241ba8c12826309a460c84bd00c650e45bf879b2106411c18d845b182d007e1348c190262307400f83d5184612cca33413186e6307c15a9423181a0c04a32943916fe0cc40988c1504d2306403184ad094e308c60d807f1f1d0f563cd82691832018c00f8c230966306c75584a5056a508c606830128ca50e45bf83310262305484186771c79007e1b98c1f056a508c606830128ca50e45bf8331026230541348c1900c6007c7c74373856a508c606830128ca50e45bf8331026230541348c1900c61e6c25584b9096230746118c1b064a3aaa198c269183200343cd83730662052a1b9c269183200343cd816b02a20cc62988c1f095612e41988c1c82570db4006879b02a604ac77043318222308a18dc26719ce3ee215ac0b71821099e24a84ec840b5124604413780c6035c01484428267054c0a44131980a074c77d412d88aa116ca3041298bbe1812088cc2128722dfc260845b08aa305c60c86190b6d043e029938c81cf0fe446540b79c563082057ce01180d02ae0808e52802330245bf815b015602d405b801100c230340578c151a160db474b40af815602d4030916b1819004600f879b00220c64789401f801a009c00b802900fe306c61084af18321864895401198122dfc6088011094a1e6c06b80af181a007c60a811107aa043c7f880e70d39043e1b68c0916fe004409480b5094a1e6c2dd85b9021e148437e856b0a0a42046039401044a1de43bf87830f8a061c7a183ab181e0b5c32e910706e6304a088cb7f02b602ac05b94251842302c30d87b51bf250da087c4a50f3616e44618c1b095e306431581110d39007e6048b7f015e3034252801102521ca40878bf9003e230c60d84af183218ac7aa811182e240f43999410803f1e6c39480112102301c00f83ab285e0fba087cb7f0f363fc47b880e78c56505a057c82f230e0db422440a78c124c2200fc729016a12942dd8bf90a4215ac439883080230c8c1928c0d230e3052006c79b004a007c016810f180a04c460c8011180e044c08a800d094a12dc25a84af0952308c60f8c1b183a15ec241847b0cb61b543918e1b118630242a7832306320c946068c11182a50e48c38b7e801b0044603810f180a02bc082801f004a1e6c0968c1f0636029c0068c230266133406b80e7183a424c79280fb181230445bf815b0a21039e0988451183100360988c1902223034305812d183e029c102831b021e3014057801f004a00340e38c0928723f84a258b7e814f0c6c0888c0d026230640878c05015e0ad405383311846182c0078c15062e0c746088c0f16ba3af460e87a50faa42cc1f98c1b1c2a305a053c0d506360444606812d183e04c460c810f180a041405380e728ca3074608826706320c4c09b8c23181e1dfc3058cb486630c6c0888c0d021e30140578105064a0c7c60a8c0f03a60dbc78742b586360444606812d183e0044603810f180a02bc082857b183601dc15a833118460c9460a81d31df10cc615a8011180e04b460f857b183615ac18d8111181a04c460c810f180a02bc305800f1e0a3054327831d181d0ad606a831b025a307c0878c05020a029c0739465183a30441338319062604dc6118c0f0ef21f5c15a431b82623064087852918090ad60088c07026230642b5857b108e306a088c10f180a04c460c852928722dfc15a8315182251940878c05064230540e9831b181e01d40578110856b51640988c1908a604b460f82050262)))) (q (q (ReplayFast.packedGroup 6 0x413c7ea8538981b37e413c83232641302e3228ed098134a1c1054c07a81a2b82602c6cd0da651aa5fcc6d10d9a1b4c1138e9d19d618c25f9d1f10be52fc67ef86e914d102be2c584d3015d2d564b28b5495fb136426a8afc8f6b03fc3da4bed82ba4ffa5f5c0f526492cfe0158b3e971b12bc5c646b782021ada5e0c3a722ed0fbe37c83ee93cf0b644f34bb3874243725d6c72925912e962f2939a843f087c9b54b9382d23f125bfc4c726452df60ac932a96f306949944b0f8e022c3a5bac07126dd06860f081a086cb191c1b24b7181ea4ed202ec05d1cf12d8e0838eea96bb13149604b5386a64a224e6c07f1399288e2008a22969f1bb47a24b3f80324a4a588d24721512c3e36b8bc094771bf4917496386a2411249bc3f928b5245671e88d3093d238633186690996330a34bc6970555233688f91991a51218e0788862866315ec198410b839a042a1c3c02d005e0e1c0a4814d01a210fc13c438787020e1c7dd488580ae074c3b54873809a0fec24c842c84cf12ec13348478092126c77b824f107f10b421483fd0a3120c60f19082905f05746ba408381be3ab4041482d8d963152413c82708aa11442268bec904f209c22d845717e5209e6e9845d17d51ff68a78da48ff71b2436885b48fab0ca426886aa8fa70ed48dc922a8fa31bb48b7827d227d1c4632387108f9f4dd428c47cd8dee444c1a783dd22791f1e266869a8f8719cc1f447b78ce61b7c3be47b5898202d225ac243096919463288df9076d1eb63d68b750cea2de23d6c6710ce62dc23d4cb7716fa19bc5bd46b789821ada3d2c2e701be3a4a3d1d2e308ee035c2d4c5a903191e6e3228ec28f2f175c597933f1ac11e26338902922051e1e33486630eff0c7c34e477d904e1a923b6c67304d11da651d926b126e154c587476381fa08323a8d3df1f751d36166822a875b35141d68d4a8ca30c8413c439987323eaa170c46105c21942392c22d13251c8e2ea86c1219a199234ccf390cd11a160e381f28d03058c7b5467d82c63d4a33dc76912c1018e031928a803f12cc00f46799f76110233bc02b005e493c809842e8cc301347bf45938962170c2c9465b82c63dac7488f528c5f012c0df462d80ee3a6a314c0bb018a082a312c26d24e5188e2cf85d3097a14fa30fc3a10a321b4c280850321d5186e16393cf13a246fa30bcf1b253a0eda30ad00904b21812308c259126916d67dd84448b2f49fc36a45958df209d4740926f02823e5436986d10a7614f494384c903d610fc06b928f062e01a41eb82a28a6b19a417c84c7224514ce4b28b628a2316740c644e7805e0b3c16a831f112912e61d0836a896b402430144a9858e0be2247c4d70d491026204848088d309348ca446789fa14049764449a71e339c711913a887719fc98f440f8d0a3e221f9c4170be50fbe2f3843f0c5d0f5e023817487ab092c9c9438584ae40ca1bec4bb092e11fa1bdc07f098a3aba1bccccd194a055c5ec43778b1a2d021bac58b16950dce5a7885516a50cc60f285b486370d3c59f4307860e31f40b28ba4860f057c0ac8b9285b71b2c369838c856b1184830857284d3175c87040af88c2123c9c5406180c202ba131c34d2069098633786a482730d3c09c421789f6258a102c4790cc505fe0bf86cb0a3105fe37c86ed100105ae206845f2619059e906816e8273405490592bf193104ce0f585ba82630b1c334412f88ea19a205ec0bd132203fc99b849e825b03d404d412b812a108c25040b7849e3b3a05ac325211d02b648a892d079e2472053c1b11d1500e6083836f0f4500de24b9043003a473a00fc3f52115004602692ac801f1a5434e84c70cd1003603c809525a5002e2378fdc8007126485b40018272304c000830118220a746104001801e04c40009439016e003c081800b183630240088c19003e30145bf8037181a000c3a687771d4238f482385210c1250fc418400b803e3014a1c84b30962002a001cc09006e303400f8c0528722dfc0ad80b7001e040c01c80010022306406c8067001a000c60b8e1d11a6182429093091c9220c201bd443003e3014a1c8b7f02b602dc6088039001e0364060879b1dda1d343aa8ecd0e8a029c60787b3006e3052053c0390002004460c83851bf100e6000836d0072303405a801f180a003c06c943916fe425c74b403986da004460c80b5003e301400780d928722dfca128c0b060e30748498c0902b63bb43a68777026a14847858c208023007c602800f287212a425b84b5183a424c005cc230022307a000c00b181a029c00780c10f3600040a98c1306ee09f48fb83e520664222000c133000100de10a82da8003029c0058c0d0002003c06c94391d622dfa000c01f180a003c06c80c128722dfc3cd807500e602b40008009181e301c03383b30e9a1ddc7b6812e801750e45bf879b02ce302c109800f01b2030405380370e9a3a84131836d00163b3401c8c1105b6303c132801f180a04b48348261039a301a005c1671816084c01b874d1d42098c053800f01b250e45bf80550256002c3b1403782ce302ca1c8b7f006e007c00780d9212e019a0b3cc13052e3082005c07500e6002c6078c07081e098a099c00f003e30140e38c0902630c1c849412d803e301400780d928722dfc03a8073015a303c603840f1d2d00e6053801f180a003c06c943916fe) (ReplayFast.packedGroup 6 0x147a8a7c6cf0a310e361a7838d0771198624e8661093d450e027924ca27b25fc1e589b2a26707ac06b459587361652896ca7b0782280287ac59921e9446688c897e86a70d4c97a512b869e0ee495b8392a24b09dc970511f8d261a4406b510fa21e29d288cc3c913f5443e1e089faa20f2d4c9514a338a0e28ca880c4171c1543f60aa921aa1d7166452b50cda09e14148668fd6a1c342ec6b150b3a17642ca866d2b10a7314fc29c843f208d42ce6b18518a15f41e404c8c56a15319c46ef509d83fe06ec0d08172a12f1a2434580d6a1271a2489384c31fb9245e48b8fdca11f089c16a508da2620e4a845d3692049422628e8c410a06140412b82450061421e199833901ad38a60608e28829f076c0a750839b5236c42258d9ea10316bc06b4c57a07a14642818ebe890f42048418489090e315a841cd99091a316a840cc5d1b5a122c6cd4ebf9d7e06fa83cd03d0a32147c2818501085a41e40268ebe8fab1f54858507990fa10b2839c1e70a81419e43082a2a0c34adc9af41678532059a822d2b126bd119e3678466a0533a0c0e04e9183c648ea029c0531d214096029912c9933014c64c497180a625c2729c0531ca51436029850c983f014c60f424980a609224e1c0531385358e0298d6298ab014c62a4dd380a6374a470c05311c11e8e02987a28f6b014c3da483180a620c23e9c0530fa5187e029861e8c23014c308461580a618521bdc05306f519de029867691d7014c4754a3380a628ca2cac0530b29165e0298596881f014c207400d80a60032755c0531d5500460298010a02b014c83c501380a64cda055c053015502d602980b4a013014c9eb500580a64f527f9c053251d3fc602993d29fd3014c8044fe180a64fd27cec0531f393f5602993709457014c5154fd380a64c1a754c0531d510e9602983a49f8f014c9974fc580a64a427dfc05325a53eae029918c9f53014c9564f9b80a64af27c8c05324fd153e029854e926b014c49a4f8f80a649e24e6c053139928660298a189f13014c91c4f8780a6404a7b7c05321f93c0e0298f029edb014c8464f6b80a6420a7b2c05321393c060298f009eb3014c8024f4f80a63f827a2c0531f1d3d0e0298f909e27014c7894e1180a6384206bc05301ad00c602980309bf7014c6fd4f39845a3c126edd103218e10341168dda9e63064c889438da56e0e32796c3490742414a792ceed20051f361cd87cc9e4308b48634f1f9f8e160a78dc0530132416c858930d1d5206fa78bc2af065243a2788c6c507e53c3e04c82f89bbf1d2498986a69bb742c49868e9b020246d267fc0f509d91a666ef8ddb0ada33fa045c053269a066480d847507661a643338f8f09ca022c24f4f0b858e48440984f078da6482a782c3a11c853bee77d83b326993bf62668f2a9df711d409786670bca3dc277cd01b273e1b3c23a812f2702160a779c0530a1a4ce40184eed80a63ce2775c687263d3b860468cc49dab413c9589100896b014c25a4ed18586026476883fd080e1282768c05325a60ecc0df4ec980a633c480a82c30a193afe96b81c0822303940884ebd80a6331416381310cce1b449fc80aa9d6300ac16192d69d5f09dc8d245438bb6150a756c25905f5310662083689d4735c41b44e9f8ad611ea74ec56b030537161259032995f1b643378cae99ab371466a4e9b81320bea74bc51d0da60d9a74ac66500453a46369850d1d170b341de4e89858e407c1dd86d1069e07ac75990029d0313fc6fe485990b22ffc98c8de49b971ea46e84d718da6146264bc281278930163318669063e4e0a5fbc31d1809216642c93f317ed2a0626984d915013106369851c8e231bbc3884a279ba2372c3278d709387270c7ce42198bc60864300499b933606ac0d38c96933700040d28c40932f265c4ca85911335287674e82f492e301ec4b84a1b943628745134c539d0231740768c529d03037c0708d7a9a4b34942e38dee9cf3130c9cc8e3c9cc339bc8b7842e9caf3fe455d8545155530ce0388077186515de2bb84c52549092612492f09b8b149c2948dc49ca71b54286c50d0a1600c260fc6cf183d391e2ef8c7d98fa1e1a71ac5db0cde15ba715c6d91fe5386e09884c72005385e0488cc4982330444f84df3887230c26dbcb7925ce35d2691c5ed058a1992662c2c705ed326603e8cc4946b02fc06984f0943b28d42c88a1c94c7326471a4a5d8b8617046914a578a0a14ea48dcdb72666355a48cc1dd0415245e71e86388a93245c2a4891b0a8e24622a4c5490ac2298a48bc91714ae155452e4dd387ce48ac8254d75806a038c0b080668f5b100424e47a98f5a1ea26b3c2c72641358e36985010a0628641b44cd38a4a149c6694d3d8d9a1b443184d198132469a68ac5d721fd343e16285ed25d1331e162822a99870d4c78f4cbd81be3a9a65ac4c109e1327e263847a8b47168c0a34b8b82ba2e2a64dc2c10ccd27a62ae89e8822f1b443678145022d326694d916c98fb1a2c7ee4c799c464a9429e4c21809e3bca4b6cc2112d9315611f824d00610cb6074832d270a07d2610cc211311308e06383ea98430f3c4b54c1f822e23aa60ecdff2145306e64d8bc51979303e2828c0e9833177c60bc6471d85303e607857e982b14142d38bcf0dea3f5429d4c13993e343c0aa8cc686130c341848d4498230f244ba4c0f8a0a)) (q (ReplayFast.packedGroup 6 0x3c1492487030e624544860855d155945462ae8aa8a18320e46ff88410e9219c492c90a993ba1a924b3c967155128be7e685990a0a28bc8e4916292cf2804563896715c928be8608fcd225a28bc53b4f059c863c142ae8a8a9e0b390c36e8a750826382a721ce6f035d38360d78c419cde45ca5a2d03326a1259e2ed84f912cd25fe4bf867a94d70f04535498598763c049d480d692ff094c78248339f7e4f4c01848158ac62d122b8c701249106be2b881af102a4dbc1d082531c8619ec1d093fa902b20542b88a38902b15c40d78833016e1b743818841102a310489b83c9130a150c4c048338e6e37d20d7c1af0ae220cc9b78bb3227906be2ec88330ae21b74706822d276a1b743818841035e37d439887370aba22ae55490a9155906be41985710a32147c81e86dd081a140427a87031c1620ec455897f158206bc2119151227a091449a41af8fe21f7c5498461035e3812419d3ff0ae21b74381883b2232176436e8833280327d42a389f2a7ff15c436e851f081a382c88c53fb84b20daa419c343079220cc44084f712f1269e017833b18aa269a9fbd22f1d9d187e85f861ea20b07fc0e0809320b6441428c45719bea4dbc2b889b11ff14fd605b9228936342fc0ff8519038206ec28f906d084e10840b88dfb25be4e1c96c4571a6de37d436e87031076201c3f88ff903fe146481e84f5038206ec28f817b081a440c5608e050ae22a4c2c4849b162d26864d089b0a7e74a3c9b752e7a5ce0d9a94ac4ff252a2e829ebd2490e71476e1e389ac920324042a688fe92fb476c4be53d5a166503a489c90f0ab2244a0f7c1ef136138ee71d8014a7a7063c7488dd2a78b42c47d49270a69f02dc127934e8fab1f5474d4fcf9f9e277a4d1c9a313bd4ed6819867aa73b0134031539b9516118454f539389b209829c6ca6d056626aa840c5b121014e2e19d934ea70b08b42068656a7070c5413c50e1a1c214729c0c9f5226f0f244bc4f179bf60b0c89b4caf9c563c5c657534f85ea0bec6fc934e988327d44fe8543140118461278c41083e109c3085375a8b611127e3c0d51f8d4b9e36992e693cf279c51c4195804a06528e7c5dd239d0e0636683809d9343547644bf18db62fc233bc0270ced384685d8e109d5f17a4757537389c2128a59fc02d167d48462f09210986701cc6194bf7875e2fda9b8c50114111e9618087a48a6b14d4332403980b200e205ec08f017918b602d862ca01301e48044fc781923f1a9a2c1d126892d8e01a8b628fa318f43e847a38a0a1e8a308d0df0c2119de00d86768b27072c2c94ef581d23bd293ed2dd0a313fc691b8ff080bf48dc02f49c7938e49f2511c6ef1445185686f8614a00b48dc8024a2ba46e28aa2a1c6e50a85268e1e389a28caf3c3c32b930c938f15742b189c6a5334dbc5d9937120a21b4c28c855d25314dc6736936fa62639bc9b5c55d0ad2247a9b2ce6f26254d7e2b4891c91f723ec1e5890292d725ac1e589a2923b23ec1e2891ca6b325f41e28a72978f2f1c53749b7936e0f0c53c53138ad24c4a942c63f250926a64d583cb12ed25d64ba83cb1351260e4db83cb13054d4653583c512e94cfe53c83c513052f2e2ae8bca93db02444f6533988161b2c31a4e67a7f2399a99bcdc717ce113c6df53338df21b449838f90a6570bec99582f8a65f3c3c74d932b86660b5a994cf5903754c9676c90a910811d0e3a18264a64700b449a531985060bd26b1cd6314124a9249fc55d0ad224fa989c55112414c2604a8050a4bb497455652bba5760a92983c43f0c713c86380851905c912e679084b8a5f715442ae8b14a5eb09441b552f386923dfc1289032a5e310fc94e52e783523e427b2c3e107be3d927e2c3a11f894b8e23582729f273e4c4fe52c984de4b224d9c02313654b4e0df924b12e1124e0a685030a3106be0d78492a5930b0c1154b698ce22da2960c9fd0792260295ec4c10d354ab60f18eb29b6f15b46db4469812611a20cbc197255a160c36992bea55b065c2c24a1d943a0a9a0cac02d003228ac7c482bf032a035a85cc4f9217126861e18a72933b26841e183c113394a961b582511f8908c62d48505246608c294ec6d3069a3e9a4f3c023133f50144f3899ea53326ac1e18a6ca5273b0c3689034a5233214125833b1bf20bec15382a507423a0a4b9c3c9078225ca708d2cb1d4614642818e10a51f094c25c528b9d060a9a944c42d0a3929ee01189b993720f0c53d528584a645ba4eec58909a22c5a4d0c9dd078e268253ac55d154526ce53a89b2a4ff23ac31843e381860cfa09ec3e3027949e69908f790d1a11ea935c04b0381495e7d581c0a49b14249154997883e265a923c51d0a0248ee281922ea4730d3c83250f59f9a472487a522f84aa090c01849978bba109c4cb4cb5a60632d2915c6fd25f5486e92b8014a42b2dc435f5211883a17fa7c3c607083a3e1a5adc58b16b548368df84a2a39f178453151bf89ca137c06b51b98186034c1054a7793fa0f0453b49b5936a0f0c53b51a5867621d253ac3c314e9465619d82c721d1463627e85408b5314142d442298452199a8c3c6cf0afd196605f8658a30739640118e80a2fb13fc36a49979bf63fca08dc11b132d269e16182f48cf719ec1e583c5134d45b61ec83db01ad0e0636983810a8145ae1fc91baa2d314648a8cdfb0846) (q (ReplayFast.packedGroup 6 0x37946ee84511bad379622b844d1bc9452e5f38dcd08a6371a89ecbe91b8211646e74dcb966a19c459c4b258c96372a582d0c1160a2c92884c03713b1303e2cc8c0e9e234bd478885e506d609047065101a816157492e50d38bce395497142ad855a4e0c1544e0d8cd238343314b058822105458250c18826105457b49c993920f0c54250a9a8161ea46ca50738c963f965f384551b8d3f1636692f09e73190c39c43e381aa0f8a731d0dd1cc52e565ca8e8301f20bea64ac3491f22139c64a4f2d888644a482380d504513b2e94186629cc739ac33d4cdf833a412a335c447255619aa64ac6d1185e3e42649c2cf001d322636686d303d641ca640c5eb1a3e390434e4c2f88e619a260dc4c50ccd2da63378b6896ab4a842c0496588ee3f62299c9650a662d542c58b4c972b3d241b54a879f7614f24ecc9d907862a1a591cb9517dd26fe2098415137d2c0e591841116052ffe2398f7897f7192c1ba4bbf999a36441b78d52972b337c2174b818ada2fea42ec85d18352c062ef88e095fb2bf4580844f08b2370a57ecdbd17c2114c6dc415582aa2bf20adc5e518fd05560ad8bbf02aa2e520d3cc311702113c617800117fe069c6444c7f9d9628cc0184b99a2421e1a0adc15702b62ffa5cacb9517312ffe649844f1929056e0b0815b18fe113c6404bef97de116c22b8bfe97df2fbc22e8ddc921748144854bcf893a411c42c495582e63a0a3ccd0bb12a908ee8598428807b00f41738edb0f3208ea5e2c4e91c7a12f4250808f09e12ec65e28bb096032f8c2258be492a7135426c8a2d160124ce37f9014926324cc4a984d5126119ae71e866a975338f46c5901c974f398c5e44afd974e2f3c8c48ba89267134c26c8932929348c44a44a2d86e62bf426c8a2c9e2301fc2398fc49e0b1b2c205415f82be3302736c1291f523de2335cd8b0cd5398e6a784531aa5003e00786649c4b030c3c34e0d863e0b3a6edcd1f1c4a003c2f58e409a3f1994333807f1dd9346e17783bc85c7349c62182e31a89337e1fc8820979f11642278cde9797347c68d4b6189923f925a0c27d238529466d88bdd08b2367a3fec7fd14a245945ec495588364b9a4a4c9550aca152c4a4495592aa154c5a14b1d9b6636b43278d6a95b745d48694ad184261e949dc4a6189d2209a1bacbdd1b62114c6d4437386ea0dca52dc58f1b4d294e368840a85670acc4e4485589a62c221b9cb4116c216441b9437590aa0dd41b94a51a296112c5e94a2f8dfa05048754a0d9fd23e3c88449dd884e40da4d9ca0d0e0526c685b90431cc6174a4a2c5690aa225122e4c8071032440c2e491ec934b13fc94a83fb0b09260e83b88eb1fe5187e74d8f0f062651aa0d7ce9b21d242c4938821b00fa013c1fd90131f7e48cc8cb4037835e00dc52840cd835e00dc0668e6f0aba296a066c1af006e03349b78a610c3e25ac2a38a5a8c3f06bc01b8a61019a4dbc2a38a5b0c3e44144d289fe915719c485491ac835f260c01b89a3006e3f3c066936f03fe416c45580cd0e6202dc01b89b3019a06bc06787031076206451789b114a526ce39b80cc9363290c2308a4893074fcc45541af835e00dc5228545148d06be45580cd006e4dbc0d7896b9cde26c2455c0371156157452248ab806e39bc28f8a4d081a489470541af92d618447e740cd806e292c2ac8a451cde15345234037806e4fcc0664037835e00dc8c540cd806e2b6c0d78983035e033401b89b7035f00dc45581af26de3cb499f48ab806e41f40d7d36f115607fc82d803711564dbc3988aef035e2bac36e89b30e06210441c87491bfe02dc57191d713ba2cba4d9c03726de26cc7378aa7152a2b6c5d98417006e1b744ff87031076201c4eacf11266122ae01b88ab136700dc55b854d15a24dbc4ea89b11365275601b8ab70a9a2b449b791051367151c5534967a7b210849e4825b204906be39b8037035e22ae7378b1c897308b42fa41af806e2adc39b80370a9a2b4201bc03727e622aa01bc967006e19ec01b8967227a1b749b788ab0e0620ec4038f39218d00de4b388ab035e4dbc25c81ff038200dc73683a1213912e64b3936f11561b74381883b100e12e44d9497584b20da44ba86d1248525d612c90df06d224d43688e3692cf4dbc5d988ab915628e4455925926de27544f388ab835e25d4455915922a24dbc4ba917f12cd27360ff81c092cf1c0492c8967139a1ce24b3c1af12ea49644558bcb22b202dc4b349cd92ea4dbc0d788ab24b216a45e789cd195f07f491a49cd813244344e6819109e23e644b4824727892f2e8ac8aa9195e2c4605b8aa4915706bc45586dd2232382c2068fb322a122ae0d792591cde2c4439886dd0e0621042ae88ab15452c4692c81af12ea1b74381883b1032201c5e58b1119b317647059385218d2c462ac8acc92cf1b74381883912ce32bc2ac8ace939b141490589cd16212f2e381883b100e39bc6ed8aa2935327dc4bdc3c912f525f62b1897c92ff1cdc8b94975a6de06bc7068bcb22c625fc737897492ff07fc39881c103764b7c0b88037034240cc025809f018247dc66c40379f9a166401b8b1692eb1b744d48975220225fc89e49d58e621b748f389d521821c0a721c07d00f247bc17b4bcb9c864dbc78291631e5a2f2a92cc7371c19458e7828e4322a315744404f059c1a390c36e936f0e02) (ReplayFast.packedGroup 6 0xe8c39c466b90ba2ec45ce42dd85ba013475f465d805a337a12ec25d13751836a0585690159179e7d989488b33076c3e742df8bda0b7a273c4e70b310d9e34a803707ce0d9a2cccdb908aa2f8211ac037018e032411a44e788b611345f143c384a64cea1d2d1b509410d9ea058b2485e325b41e78df3149d0b7e776865d00fa347a101d0471e5a101421e878682cf080c39b8e6b04061cd40b382df0d2a398c06683e721510b7e1b38e6302ce1b449f092a5003a0dac17884790496325412982df069619ac11d916485bf398c36893e1254a007436686d304060b7c1b582f184960b761a68ebf192a494c04f80bf1c01059e735816706cd09761e18a7c82cf0f9c101873505ba398c0b3825d176607fc0e081bb20da05bc96f8f11019a502c6c9425d82ce080c39a8e6305e24a9487380c9018e033434d825c85e30b74101873505e224dc17242f182ce1b4c101873505ba398c9f58c6906460bc498087c7222215fc2cc42f186d631a413f93eb064600a41a6814d07ce16fc0d186891eb22ee40568be71a2e335c1788cac82cf0b74731820302ce0e9434f42358d3608d20b3c36b03fe059a1d2c64305ba0e941fc8e9705c90e9616e801d0052190c31f86d10d9a080c73190dd06d60a6464b83a52606139c04f81c10ba22d5a2ccce6321ba0d3400e80291c02494c273cd6305c90e9600e80290d121a2c64a8f590382410c11d87fc85bb39ac1b386f90406398c36982df213a3f1416e42dfa5fa3f342cc92a5080214da16ec8712549080e735820285ab064c28584790b090ace06a8ee884bb01fc03e83e711e2502c513423580fa0f9c478887f111e23e447a940b20b9080e731869f04ba08d41018e6305ba0acc8298c8517f24a42159ce63046a1ccc101825d05ba0334a0583e705660fe416f860d1ba10ace01782d5019a0f9c74b8e1f0e66502c4ec82b310020fbc6ee86b685bb17ac16e866320a64a4420093ea84bb08d410183e71cc61924320825d074a0b7406685e7046a139c731802f074a080c16e82d5019a097432286490c820f9c74b89d905661adc20a86b9093a10046dc8afd136a182c1468d5a8d6f2cc4595867516710ace6e08d73082a0aca273c02f1cc608d41d2820305ba0b54066825d0c8a192432083e709ce179e1fc836b0d720a642f3860d936a26dc33a8a7f13b5179e6e48dcf08a62fa2273c0cd07ce3a5c4ec90c11b8235bc54489b50cea26da16ec01d005a00bc44a91971a3e11e416e43a58c82272216ec2cf0182379212ec649281600dc2f5866307f63a5c8804235840608d444a8e63005e0e9412e82dd07ce26e46ca42b396620acc54243658c1a3f6c59342dd9cc6080c11a8895019a502c1b2802f074a097416e43a584964cba16ecc07149e26f453d82dd136d09761018f3907de08d4731825d05be0fe474b880085bf4fac1b3425d8bce0b7c1d283f9178a127211ac6b7046a10141fc84e704ba3a5c1d2802f0406294c4d089c507ce0b546df8dd1144e2c0c20a8b270c19268686e89a094a708d420283a50406198a35bc23507f23a5c21f91771001139e86e8203046a0e941fc8e9709ce1adc1f382031d2e2684274836b0532294a4d0d25d0aae2682529d13d137326e44db866f13691ade202866289cf10fc3218800846b398c2738e1106ca08d2273ce630476139c1b3823d8da6294a11ad28f2821001611a80050479139e1fd84e70d6d27161258bb3172a0ab235bc4e91bad139e1fd915914c10b7e321907a8407398c10183a505be42ec95283f909ce1adc359849c8d6f0fe465a849c85bf398c16f869fa1764a9216fce6304060e9401783f9080a3a5c35b8b330e6600bc6758c85019a502c0178ceb07f2007426583e724922c146dd8d6f100210fc93d869f1ed2027c18c8dbd18c635fc24482df13892cce9c78ecb1393092c5d9938a8d6f080c35b89c9080a0e9426591770f0d1ade10183f91d2e1adc34a843f10011e6612981288d6f1adc5d98203074a101420183670d9a301235bc20307f22cca1d2c07f08024a92101ce63074a080c3cc87330d5a1acc24f849d00f2025495286b7019a502c1f38d928f33398c1d282030e721e644e4d1770d291e661b284e725ea1e6421786b7805e00b41ff8e0d04964f1435b8e9a89cf4bfc98692a50bd6102e2738c2e84070e9420587331cc601fc952802f04060e942058c8508e603341fd8e9707ce502c640928f139244243568ddd882a36fa640c07f254a0fec599ce972821102e03f92a508e611c434a87390c861bb486943a59bba1ccc6ee83651666398c64092f506ce1b4c36885190852102c85d83a4990337741b28b331cc6320411d90bd254a00bc016801d22ee1c2c32e8f04990337741b28e63047637743218b33190146b606080c30d39320634a916506cd197634a8eed0cba031c64051658da61b448d64ddd96660f9c731916506ce4a3c5d9836b0da20d2c39c8ecb019a502c11d8ddd1d2e47be5828dbe96af08ec5ab51ad88164f8495251978bd63b2a8c4c5e7267145d618c833ea2cb398c8b1d0b32821456614c836a9bcb027c75f4b3396660dac03f92a507f6131c5ab84eb1d4a01ac0bc4ddd8d5e0a6457e4b3396660d9a1e7c3cf15792d5e41382991bad2cce03f92a50d9a4a741fd8e970ed10f3e52383cf14dd253e4a78b568c1b2cdc3068b329baf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c3cc825320020a741d082330c220972119c5df047a08cc12e8ead04c63a6c8208093085640743c383fd01a613340a490350d9a1504172423384ba3ab4820901d235a25d47f1420382ce00f41e182532002055c3cc829d0742080c708936a8407080c308867a8407177c33d8ead12ea41047128fe282af28dc01e4155806e0972096c03715e9028e53e83c5130d02864c383cb137500f60b383a10746055432580a1007a033434a83670f520d248198cb7052a092c72c892b02ae300a01ec69f0142068c0b383a302aa192c1d0835b01463a0c14d829505120bec0e081bf20660da40fc820107ce41fc036804921c243e43068d3f1b7e360c6ae8c6705ce084c4df803c81471a7c05081670746055432583a10146080c1258251025a08d41b188208407192c81983690da204b411e88210ba2416c11d40a381421a7c85d81670746055432580a304960da43688bef0ba22f2c82d9235208e4ddc47040a3814242ec0b383a302aa192c1d0820304820944051883307ce183499b8fb50815028e5f78bcb0bd6028a101c64b20660f9c3069337081612f431340a182ce0e8c0aa864b014200dc34a83670f52080c60182952065080e0aa8167074602841b38349074200dc3d486950c9640cc65b824b1cb224ac0abd2b102ae3392050c167074208cc0b383a302aa02842068203049640cc1b483e70da208f461f9072847b411c7a586628407059c1d1815501420e841018251046a08f41b183e70c1a41ca1b1c16706c609040aa869f074640e4309842926d239bc4994613a072137424a878720aa1b24979423d846a192c4104235a3e639bc7784203a06604b61f3860d20e6080c8f940a1846a01e40b383a302aa192c050824b20660da41f386d12112440499b840b0147411c25e8786814308d40b383a302aa192c34f80a3014204b49de84dd003a09443c3844320661b3c1f3851d22024cda051c64b179e028c9da423582ce0e8c0aa864b0d3e184c1258235047a0bea309c64b0c2619ec1a4823526ee2f2c8238c8b1f6a3f3432e46138c962fba205cbe71b7e11646e6426581aa09e211ecbcb17de12f49bc42358942411c5e541558d3e059c1d083a30c1205541508e8305360a541448235047a0334819836907ce502c69e8c6909961a6c17e8d5d1b0634fc1328c66847b3a0c0e08369217607e410090971a7908d60b383a102aa08ce14d82951d060bec9da415582ce0e8c11a81550466092c85d903306d20f9c36986cd0da208f4066861f281610a4737840b17f2184c03193eb04e613048a54613803a024c9f691c2847b08cc125823506d21b34819869f217605542059093047a3a6c82d81f9210d102e11a82330496059c8198155053a3a6c11ed079085108ce11a90b3047a055411a869f05ba08cc309836884671a7c11a81550466059c1d187cf07420b941a686cd1f8a10bc43e804d256243ac75f423382aa10a411e869f046a179416e8743081608cc59e842e8e8740cc309c251164508f60aa869f046a059c1d083a3053a0a5c145903306d242cc36686d307ce10a4119908f04790b7677b85d1038108f61a686cd0da642ec11e80631f4e0b9211ed0bb10fa013450992b11d7e07e410093d101ae0c9c30c853d05c908ce1a6834b0da242ec706847505b9055611a869f02ce0e8c8708155049640cc1b483e70da61b34119823d019a187ca0591ee847b0da4366909317de174491a905b09d908ce0b383a302aa092c81983e7046a0da485d82d921c218241ad829d05163a6c11e80cd046508f61258167053a3a6c14586d10d9a0e8417d93c7012602347c8823d122e184c9bb9096847b3e44999843f16fe08f2309c6d10d9a3f1430988268467502c5828be11a76356c6bf823304260c043a147ad8bca09bc6634155846a43840b383a10746055406687c70f591f3e85d816707460e841a490330482094472c8833031e28cc17247ad97de08d40aa80cd21c2059c1d083a3052e1eb43e3c4d10f9e1f1a3d6d03306d20334a0583e721762bf443893090f5a3e420aac23521c2059c1d083a3217605545f7888f048209441b1887e911f0da431386cd097a449a0aac5e5046a438434f816707420e8c14b828b06d21b340aa86270d1212f431c462786d242ec3138c9520863c9c0e0462780a2025467f41558c4e40cc1f390bb0bca223c8d88afd0d161a240568f5926524ac40aa488fa0660da485d86192666014404a887187ce4daca058b051b7a11745f04627904e186471e8fdc846b059c313823510e1189e313816707420e8c49c487f82b60b92313c627046a059c438c5190d6e1b4c13e83688c4f059c1d0935f0c4e059c1d092f30d961be47904627806e059c11a83a126be40e41a4903317de0904128815b179612f471e86790c4e3f72309c619122d08d60b3828b052e0a7434f83a307423a8c81983e7220208d421484e70c26186430e887f006e2c146558be11b820594438487fa06644041f3842909ce3f7448b8e2308f2303a11ad03306d20d2c43f82350cf60bd417d8ceb012e4ccc172487fa2020f9c865867b05f6025c7c8887f112a1864273487f8d9a018c94e82e4846b01f417a823490e3256c4ae867112bd21761fd86628f8f256c4ae895912be1f1c3c4426584261e9413247cf8abe2aaa3e3c959082a24f235bc5191cde1b2c5c4469f82ce) (ReplayFast.packedGroup 6 0x4a42ef93cd0c3e001410289dd083e267c0abd24102ad08162aa8129279a187c002924f1cba267c0c9887d040915560b3861f0a231c049eb4371884e107c0188181831e27020b3c61f019a144430f87310f321b740028701279a04a42ef89d10c261c0c41c87bd0aaa3b3c5cc823d0dfe3974880816706b206041a1859f06e11bfe6548d8882cf1c0488089e92802059c2cf911a8aab144430f87310d620b0430989d102524f3400287011d9e15549b5868f83fe1bfa2aac9dd1b11144630f80cd0e62187c2ef81290a221e6400287010aaa3b3c3478b9905360354061924f067e25ac1d490668aab187c38087990bbe04a428887cf1d9e39745cc80c3216e3fe409485df1d9e08f42ad85548a23187c28880cc8dff48d40dd81c10f46064404986ff26ce00c2412c99f0f9f04a4213841f279a490441987c78bbe1d34767868e8a23187c09493cd000a014c4cf42d5a79a04a402985df1d9e1a3c72e924f1926030406a92b91c8e42dc7d48049054627341d4405383260b54398887d1f12014c2888dd28f3315c430f47878ac6278a3bec04908551d2e2ae8a148d1f177c6fc8c0d04d6003a2aac5df1732034c0a485550a7e133480e44d389a6263230fc0371d9e30f4347861f0bbe1df43a5847522aa04c43c384cd01a63c7a3a5c0370bbe04a43a5861e8efb00dc2ef81290d1e107430f8e37279a1d0c3a5c6270a6b0b1c29a474388ea455409782c5006214342c2901b02262112393c8251f410cb6181832c8d3f0b146918f790d1211ea349c3cf0872293a347c0370d1b04a430f86270cbb4f2c02684a88c4f0014760460d83ca035a1f7c1290bbe493c72e83ef0d1e18341678e6c8c47084c3d280868c3f001451c46178c462e62309c2c50d61184630b8f010d7d16a684683b88ab707040ff87388aab2e649bf80d32459060637f818087df4c8480e82cf01aa44821eac2c50a690e8e75a825c845708ac36a43a184820bd407982f8845708ac6fd4395a08e44a4333434d9bfa44c429d43478bca245a1a2c46f01ad0a2e54c8aed08c22b2212ece3f1f79092e317925284831a3c34680d6840b3bcc38e8204846719bc23090848407118440641678dba0d143a5412d8da2307a01ec9010ace00f2031c475269a160c367871d22a900f62aa8994800b39ec002872d007a00143798063069240e473590330482092c096829704fa39640b3818f143240547dd91152311059e1a6806382ce00f4031834704660e547349299116a4a92031c25d25320e84119800500c6169c8664063840650441018005007a08cc37c861304960da48778627217643848228ebf011a024c14580630d260f52145c24b06d200f4999893505160fba119c23302cf0e8c396816684bb4a645d9825c846708cc94c83a1a1ba0972119c627074208cc859886488170134995403d807a249c01e872d000900f673d803c87ab42048c6403d807a001439883d5069241448b143d5807a0d366e2861e807b4a6401e834d000900f6313803d0e62184c1258bb30ab504f637b813c87974454250438b830218121b3c4250c0900f601e8e6b007a0d9c0b3ce7b02cd0d9e01e90dd0e5a184a1a6c3d504b90a6e64980d5173108c613682711925053626c84d51315028e36785eb2511028693c83fb1ef100f6050824b2066028c1ca8005007a1bd41d0814d0b4e0a6c99a91c904610a6e0a6803d072a3054002414da5320e8c05180a1072a001401e86110742197439888b5029a41148ae834d0496001437a90e11d7e02340498e8300c628748c683332101053680680a081470284125903301460284616803d0c220e541d0814d0b522594843840a829b0e54002803d182a028e050824b007a18441ca800507420e8c94c83690da61b441a680a30796102a050c0a1072a00141d083a306cd02861d192992166028201ec03d07420e8c85982e4807b00f41259033072a0e841b4834d029a1844002873104120e2c14d91d28c2b105c59d4611872a00143978297053a0e541d083a30c2a0da434f839507460e8400286150c221cc4432469f869a1b4436686d30c963e9c86f8ead273a1812308c3a30c22192a33dc6c90e32198a32ec3a30c4f4a640514615852e40cc30a461fa532028201ed299007918561d18613a5320972306c01d00361a3c34682cf08f619a22e4c6650cce17ac23d455b93da026474d833325a60702205c24b05f64f1c6fc928a87971bd475f82ed0cd2388c7d343c38b5a06321c5c66b12390d9e398941083033ad40c04363a50e0e2a131c5d52015094e207866484a300a421792fe840b347c03e8eed040a00c211dc4cd0f0d08d635284d10b9108ce1ca82038e6200120abc7270326014c36a412d852e09f45d24005800a1cdc0b383a302ae2b540ab8167025a0e849ea935882af059c1d1812d0742158c4958a7d078a261c2ad90b31555055663d8ad6825b371409690b3000a1cdc0b383a107465042096c167074204b42b488fa825b059c01ec3a3014100160b383a3040600dc57881670746080c096815707ce00f412981670746080c01b940b04661ea434a8d41046a38442f8835b02aa0b649408263000a0a7414582a10f2a3ab474d8d851abe2fa47508093060245ec30a86e308561df41fc84531b9108d60ab81670746080c01b80a284674a1401e420382ce0e8c0ab8203007a)) (q (ReplayFast.packedGroup 6 0x3b0477589010e4a4b0248ec35718a9240616384a9012e02443468079248228ac9fc8f6504821526237866686e31e1c01b83711d8215247e740f3858e21d4254868d00f2025c9208a2b056603ca2a4d0ed0dba1c0c42087491472409c163868d10ee0fa435383cd06523ffc2a483ba90ef28e43368673263e4b021b8c72f14721cdc480878706e23b0443b8037122e0f34876884b0b1a25ea48bc2c70d1a4c3c7ff83bb0d6a15221b8c9e50e0620e46ff8ec121da27e401b89f706e2277a480c787006e28e439b88f11d8123ee23a92f70a0a4434794901b03ca23ec24f80911fc2103c64d48fb8d66326c8df48f9858e399a47ac2cd145523c697b808a916b19b498f408b88ea04c478586cf01151a2e163931f0d16399a3c3c0050f0d223e1a482c7203e0e2c9fc802d033921fe82b8c1d10091e1e608887f07921a1c116888f082617e440588410e061b743c3488f8d0e08b444788790e05223e39889e490ff21fc343822d006e26244c9898114723bac760487f8d0e08b476c88799076201c422c4130bf11d361aa874c8d0f001401e91190d0e00146084687800a1a1c2a893808fa71644a03468792fa3b0451c87d3108a1cc483e90ed0dae382c20684171f66220228ac4170a290d1e37b868704ea0d1a422c34f09524f2c80f8fff10ea03cc00c81e3033a386c2cd8477230d20962f28ff28fa71f4c5a28c108fa7001401b8a391d8221d416383ef0652220420b80cb25824eac9d6843b21da19b484c90268f9b175c5cf474d8bda1d323ccd3cd16011c7e01389a68b3f17a42cf46ff805a493225ac01b09691a7e2908bf08d1b17ac61746178da6460a309d0bb24ad180e0028f4c807300fc01c459f86aa4b222b7c07d1da1022e0458efb1df112d601384b48aab0354723454980f61f4a09ccf31027103ce07990088a23440c8a68b7287fb17642b743ef858e4f2c32e8019003a40dc1c586d1237a407a1c5c1311c3611ea16ac80705a90e06163900327f2425c00743719cee455c1e6866d261d0b5620b89d4857b105c2fc429b860a47ea11ec701142e0f1c4e3413d8bba32a420f813d0d3e265a09ecc9109fe3fca01ececf0079014e2d79086807b0a6c01e805307fa1bdc11e861709d20dc41c590bb2622109c20f83811f1e0fbc2aa8d89246200ac16a826d07363afc15e8f0d027a023406b87210e3e15221f7cce1058636221c5c701053649a21c0c41f084e32447c78b3f1fd245f21b8c23d05360b6e00289e6847b014c1fe86f7279a04a42ef8371047a109c20f8f8f0daa21146fd423d85361c04a0881290e02014c1fe872f0bbe08f414d839b100205049ca853f07de0b6a1b8c03d05360ff409485df047a033c02981290e02177c37b834f13a23cc41ee83711cba0e2ca08839b07010ff614d851100790a6e39880530c26185c14d83fd0b3e180c9888555161e1c0c42087490d19180e01380792655167e1a792c32622109c6c485e305864ba21fec0cf00a6184c2cf800507f9167e737829a87fb2c3c381834f0f32479a14dcff90536014c309803d000a267c1fe86050d9e178c2f0932b2176024c915803087fb43d437e8e5d1d7e024c21583fd07f228ec70081bb0b9e14da14dc0530dfe4dac14d859f0c051e6641c8dff107620648c590651f251bfe01e8053069e1bf47db804d038207fc9b546178ae200f2309c7310bbe4f3430b87990c261bfa3ccc053007a185c0678371a79a04a420f84271f1e177c4e887cf06e1185e9b587310e0200f42ef924900a604a40ff86170f323fe23d1d0d710f219b498d479983fe4f34213903d1b12184c4d881c08c2f1bf40a090eb0c2d1a364128a1e807b00143cc887f0d1a48fc1e4803c8d1b001476080530d1a1bdc3d18f470f9a0d3c9cb917d13ba3fa243fc7310d191e6673787a28d1b21c400280530d1a1e62412c551104921c600290ec908b09b4663482595722ad499e8a8c8f9f09b43a647c78aa215a44a547c1800a22023d1c00522a11e6676c883b107220646ff907d21da3b0491c92c087df3dc42bb8662870349bc810834f0702169c1f7468f81aa1f022cfc39b1f2a0a3458d427784ee0e4a2aac4fd083e48ac213841f141915268f9898f099d0f0e2b18b208743006475f42d584da489a14dc141239d055e0a08172819b07a45d040a19cde2052029c61f019a187c02980a1000a1c049e681290bbe109c14d8c3d02ae26741d083d51b11055e0948427083e177c9e689d124820dc416687c702ae49e214dc73100a604a421393cd0536184c6c4429b8f32001430f882500a7187c02980cc82cf0abc715405381421c040298a58819f00144cf40538bbe04a4050861f000a1e640298167225a0a6c39883d5016e39745cc80cf01a61c0c700884110fa1d247d4901d0cda435c521429b8f32059c02981290bbe3b3c1f7924f0535059e050861f000a27444d140538c3e04a49e680a1000a1c0402981670e621ac430982c1016e1a3c1d4934f06721e8c2a44167800a187c3cc87010e620b52050c61f019a02849e681290bbe15540b383d50dfd059e050861f0aaa1c040b383a189fe49249e687390786167c1d093208b3f177c9e682c50dfd155630f80a113a2059c00282058e02285c1e08a828143187c0668005279a04a42aa82050142167c213899f0f7b0b346c4459f8e02059c93442058aaa) (q (ReplayFast.packedGroup 6 0x19fc894885893cb086c4e48047000a1afc147934b14a1276e002934b1d4a12f45e549cf8e6601f44e791bf2492062c31789c893af008c95949cf85ba49244e4c21b000a097a4e1d01f0da204c22f9c5d91c0a1fcc40185f28aab3de42aa8d7692bb13f420f84271385254e04585df1ace0b1c71b868d14564904192901f27f223e46fe8fe692a31bbc38549498c32362a49ac3b120fd1ff64eb87fd02b2058c5d147fd93ae2e2c5c745a399a63352229c2c105f10e360e089cf037d0e1e4108ef70e6a04e40e04379a5a20ee21bad11508f504e69258f2e823703047cf411198b22e142298c5c819b3a0c138405180a225244ae85190ed101460288733129101464a481390e5a0e3413a80cd00a2046c13a84e920c20dd4088411b89d2046c1bac9c906e9046e27489e502350336028828d019a1da4830903d022313a42d98a1306f2333c4a98372819b0a04143828d04ea1da410480cd26b641ac2228387200e2ee450940cd8412046c0668110823713a408d405192920144930438d850a09fc9ee40518ed20a04146826d071a168c028438d84da0e0e2118d88823716cc1048bbd19ba4d5493a8a1b12824d5c08d41399292498409c872d129109c60e081bf03b24d7209cc1390ed104462748cdd06da2ef45dc893117b235ec69a8ccd020e071c088413984ea192c3788281051a09c413681390d9e1b4c27f8dfb0b6a28e449a8a130706008c91e838d20c20ecc5dc924b0d3a19921c1c4e912a227043fe413984ea192c378828d133e283c2748a3902720e342d98a1307060de46678a1b13b6471a509c5b309d224c44a08dae941f09b44c44a0d89821a724f7d2b325750146028902493db133478c49e98056006412f49e5a3e629424f1c64724c1277e161922693bb13142dc49db86e61354516499b933633bc4cd8c351919276696c803104b63e1a2f1c5e3048e18124eac6cf195237ea4e7c1d90ec526864d0918513dd272e14c8604939341ac9ad8445080615fa4e3d1bf093d27160258e32937f18fc97749bda7b200f22ffc7fb23e617fa4ddc67309e526e6378863d213645bc2ee8275227e2d4c1fc922e936f17fc300804f049126d620e84251f1d26c63398b6c934f3ea424f49a3a572376a4a8ce0725b905ae3c4816b21090e961d284e8925324a44a84253869e0cec6628fff203e0b1c04683db133a094a1c0c34f1ffe25d480f83d9133a0e0419c8ee093430f04501499d8bd6063c7768c55012612a24cbcb530061265688a8480931b06dc17b496b86a225aa4c5c87d0a39257637886cf0da6441a066d2b7019a25724c4c1a91b11261e27d8fb093070d3c7ff46b38df609d435945438a864e4a48ace3d122a12824c0c5eb14c5150e3ff854292fb2c2c20b8b3892f746b48ba485595fe21545af4975869e0f747ff4195a2da065238fc71f006125ae11f8d0e92cb315478b495fa59a2dda4aec4ff16a924d621193088c4b0d4431249138dae47623e7c34f0f9d24461a789828f7b425c33246b38c824d02356c6bd093d179e26686be8b47025c81245a1828249cc4168e7f272a4a6c21e81368b2b0b0c01043a181260e821eac2750dfa05049378f951c1214ec2d185a1184616521a2c29f05323a6a11ac6710469094600b8250847b1b4c12440a180560d4413692a281070cec662403386e208f404c82d901421a8401b81a30e02001419d846921d23314160872f07ce0d1426f84e50d72184c1d4806d17ba35f462f8d93060600cc0414345847a02841b8803706763a6c874927108de11cc32f86bf1a0a0a5c14c8ada855b062c0df423d800a02841ea84e509c200dc1b887010be21ab406792c3047a1ae435983450752179c24a84231e3a4e3c15643458a321b3c49a81f706891ab639780a087ab028439b8371006e0f544888fcb000a0284356872f066e1ef44cf4911883611cc24e46ad806e0284397837107aa3f2c06792c30d5a244a3ded2c324821ef47334907809210ba482ca13085d0f56002823c855b001448482a9055a37e42f6866885bb025479f40a1814200dc1b882dd07aa4dac050837122fe0b764ad800505ba15a42a88e6f1222241a16ec0a106e224144ad82dd0a3d256e00289598aba48a2482c0a106e207fc01b87010be22c5c39889590a32147c2ad81bb0d9e21cc0f2890492b30dc405081ff142642fc3988b170b12001401b87010aba272c725884b0cda0f344ad910087ab416c2e890b124e23f2c03f84751b1208fc2f683d492730b04874490984be086c7a84905893e198c334808f19310a4e0c783bc847708ec33140a1800a0282102c4730061028610283710142026424280370ad20a4ca0140a1920a08142b4856312120282489c7bd1b1200ac68f406380c6244a482c905040b054c242803706e217c449c8099052642bc102429385b23314254828f05260a444ac4939847a39bc499c8150aa2158c4e7491392261b3c4994935942624e449a495b912a24724accbdd0e4e317a031c19300c524f610d82a2845303542378937045124e60c781ba926f11bc260849c926b225433282cd0061244e23a920a920b1c0448283c70acf244c2b08567141d0d163328663265a0d12499c47522aa4e7c0c981971df9249e87c8e00923b23d47df4371800a0dc23c3cdc70c163572392c2c701e61a2c346891c86e300dc3c383711472) (ReplayFast.packedGroup 6 0x385424a857b259e49da091cc9d020e06c401d80d926161de472487710eba048a340cc9d034a042406c86811ea62f244188d4c875b02ec75584bb193a1e1479d89691a8e3c0c18b83ac92d3071406c81f08633036418c81f11a8d20c61fd8049176d1a0664e81c50d02354c1968d4308b635546a68fc90f1711546a7432d838a32740848cc1065a2f245b1845b0f0a35340c1856b1c290cb60f681731982327408480d91e3a35347a9876f0eee4e240858d4f0a4250ea0f8c0e903e1057605d807d1e8a355464e80d90f6a1304683883101d2072c67981a50ada07cc9b68b788007327406c80bb014e0cb462181f505b2000c0ae878a92cf18fc6ab442b890a1224215804d1885219625e87351dfe4924276484d85d2354a41acd59060a351a3a3c00517991c9e35086bb0d5e351c6ac83051d75149e17e80d6891b14842938441099235520b0c10b1981057e69380d917920aa435d8d4705ce1c9a06cc0bb02a60364683848d1792057c0ed820d01b2341c0b087438ba2354a246c1611aa6036468385d1193a03646838159172633020b0cc9d091a3ccc0b0448d82ca2f220b0c1611a9a054c05d886105d311745e44161988603840a980bb091a112c22c8d4f1792355c14c806d053e349c00e8d4705ce3484465875f1ab21d14182944482bb354403b8ef481b3058c64e40bb82c2354c061845d08ae11445e48d4d1a9e355c07c80ef01ee0fe40738d471886341c2208d590d46171c290830501b2355405d81cb109a1d1c2978057198103660b08d5308ba2f242288d4f08ae353406183f90882148407b8d070b8e03bc62180d91f9233040ae81c70e8502ee0b08d5308ae353422e8bc9009211446a783f901763e3c92080f71a0e171c06184411aae039c2e982e91a963fac0aa474782c2354c255807101b21d1c57c8485091215ac7118d508e8732740d88e9926150ba605f80c1017649047c783e482c303d407d8c43179205841748fa08e33116c22a8d4d1aae039c6a742e981fe341c07a8c430202351c64e874f0eb20ba4686416181f603fc0b046b18766351233dcd75193905866838bc902c232720b5c5d9013243c4268816a8c0b08b461e442586f63d3c938441d83260b1c52142cf849e00f2031c06300450a1e43e860483fb48449178f8683ef416c14382cf132202640df81d903ee4f344b38287059e177c71b89d103fa1ce43a18ebf20fe045436a91b70e3219ec87b846f1f562192143c1f7279a026439885d10d6243cc1608f5883fb30640fbca5303ee07f41438969049e02640df849f1e1e3a6c781846d1d624cac0c793c4850f10741438099049e191c61d92d914c22762143c41d14a607fc04c924914ce109414381bf049e0d1496c89d9031e4caa212ca5303fe07f404c81bf14ce0264127839b1e1e3a6c1d2906906260a74212915b25b23efa143ca5303fe4924533841d03fa026452c8a63106a3a6c9ec8287074a26d4939880094b3294c0ff924914ce026496c89d9037e063c127932a906b00dc52981ff2492299c20e81f702a6026424282d914c63c3c74d8313106a0a1c05b8ae7021e29645ef872718c1296698a872714b1298e04c85fd12222d4468c441d883a178476e4a5998b2182c6214a5394a62964017802d003a17449e24a5994a617441278a5900560264530d1712655296604c849f14a625a486d8a5908da24447208f0f1d6206fa52cc20103f23b1c2e792331d9224447cc4a53859e299c529872d12ce50424c8c099005e00b400e841d278a26441d24a53859e1ce4167924b14a6191c9088a5894a749c407f8a5294b30b3c5338a61249629642414a618c8e276252cc09916a1294e27892708cbb274432e4a518a02140c62a4a439d1233c251dc3850692063c8b88d1b264528de04693b1246928ce15f82f6945b1b8c2c68b128dc31b8433891a8944f038c7ab4a1f975607fc74143238d2a0c8c6fc800e943b14dc29f85091e79286637386df14d1285e1a48e66942b05cc78e4a138af64d1a3aec75d078e3432135c4bf2265088e13582231ccd283e2b585b2941304242b6934493cb07ac7b5468b8dda486232ec5df1c6e022c163900302622ffc51592411dca407c9fc868b1bfa209229ac5df13a20b1c0948535025e19724edc5dd0c7a1bb45a0487f8cea21fa4ebc0371e2a38aa4e7c97512a50e1e1a791f5225501865e0864300c109de36986cb04ed01864e785010a0613f436986cf0d961cd492582090e5a147c399827118ae06fc0c5820d0ec603040308cc50cf20e1a030c69b00462d3c03082fa939f1cd4314d0bb0c51249e1638a109223096c12380308d6b1b5471f8113202512de30584b7227119fe02d8077095e1d9a224c30122f506a622480370df606a2205c04f081518ce9f18910835306a428e86410892119c01b42d380460b4a0d4c449006e09d432081a9229e18c43208449006e09d48a792e10be23bfc35a91428353112401b914f0c8206a420d8e6f25d906a6320846703524bfc5048ff2889319042f293e10cfe4e3c67386330a3240f436584488c6745a41108632866f2f5c5ed856d17690b3e3999248808f1cdc399821b13ae001402382cf0182034406a833709d649244e4934b1a120064493862e808f1ccc924804690b32fbc7da8bca808f086c4eb80051392011c00e934b265a273c93589db13ca)))) (q (q (ReplayFast.packedGroup 6 0x11405d815b013905866a780a7089a3534418875b1aa5045e08a8c43022e056e24b81611aa5045e08a8c43030a353408b92df0249045e0c28d4d022a310c08b8045024b116c5e44117830a35342bb8125098a32740708cf30212045462180d9017602740d18f530ede1e040ad8d07022e11fc59f93490ad6060c0e681cf08b633046a58bc91efa3cd20adcc9d01c233cc08480d91ea61dcc0e2865b1aa6056c0f4832c822f19340d18577098a33cc03f80bb03760dec0ef85cf058235147cb8d4b1e8a1c843328d1f0b922d5408b83e6830b15dc26280e1022a310c03f80bb041e42dc02683fb26a63f8c28c81bb08620dec0ef85cf21ee09042dd412581c204546218c9d0176061c09285130309061e07081151886327405d8041030b353424c90b71d124d4a092c3ab193a03846798109022a310c06c80bb036a341c0c287850ee6061c0928d4d03464f020c3c0bb06f6063464e80e119e6042408a8c4301b23d4c0d181871792116467e8d52830f01fc0228eb917560afc23892410779061605d837b031a15ac1d58c9d01c233cc08481151886061c0c281cd039e068c6608d4b062e2fac71c884c831b0eac26280e119e604546218c9d01b202ec8918d4d0082144c0da8d0706f6063472a84e0836b04240d2919b1e7506363268c9d022a310c26291231a9a144c0208e6b07560384679810900fe036405d82fd059635140da81250ede3b347cb818d0572352c108821505b23d1469393211a1106d608a8c430176068c0da809d003a4d1a0dacc9d01c233cc0d28d07022a310c0d1807f08e606d436892412572011402582a2836b0b2c1df901f062e271475c82a2831b193417e83ab05960aec6a240e181c2354c22b875b1a99058624c877c81c30454621845f092e05840d180e082c307942be80bb022a310c0b08497036a06345d58b7101cb03945e441b581760454621849708be3aac0da80e1975603820dac1e50176045462181611aaa125c25d807f08be06dc9198d07039606d423e80e10c9a0bf402292df00620b6416082111a46351415b9063063106d61fd84010369079608a8c43092e12ec8918e23036b13846a64161892e01fc2bd81e514260df4016801d0bd6380404f90030b9609047694115993a0364040803b022a341c06e81b10552019c6aa84bb02c233cc2bd8e151a9a144c0da8cc1020e43f467685bf090a230c19886f518f106d60e0932682c3045468382a91aaa32740d880670212071419681e902b61dcc33e86811a9a1e3470a87831d39056e3c783ac822b04545e4878b022a2f2422d81611a99045664e80d9017606d4200851b1a9a144c0ad8e131c320b8c1898521198204546798d291eb6042a08ace550bca01fc0ec8ea9022a1ef416592d682b706d464e8067034606ac67981d91c7210042618e3d1c9a045431b8a570339045620084c31c9a411c71e807f0056006408a81130a76056c742451b880201fc64e88310092019c71e90471cde06ac7788cf327ee1774015811318fd06d62708d4d106206d2270c44d1a9d122605d816900da0124197c44d1a9906d664e81b500cd0c4e0b480bb1c7a411c036852f009245dc28d8d4d2822115c3a142a988be038464e803b01b202ec06e81cb0362170c7c18067090a20c46a6844d0552353a171cc9d01760aa424a8d4d0a26121420084c31c9a411c71e808101b214141718d5514ae0c4c27885bf0ba2216c68343139aaa32746a685131cde4dcc39992072822253c80b8033163e116c2e18bc902d2341a171c56b193a0364298857b198233cc0e688cc8553130c11b40e19aa2029e5e480a7179202ec25d80e1055213aa070cbc901c20aa624a80e481c32f2407080e588b63532070ce151f7240f4070803527e2177c21440e18176099a06dc4bd0f1500d65e480351a4e036405d86a10d7613843578d471ab2039418293a30eaa1d1475d832f18860b6485b40358bfa013c41f8c9d090a126c621803503621744683403581b6327401a80d91eed02ce69382e71a8e019c35e82d91a4e0b9c6a3808105c60c4c05d833e80cf019c42640a788ba354a033c0670532355a033cd5700ce349c64e8489021233cc03d8107198223146a980e10076036405d829f10c2351c0b482e71db6341c3af85c71b0e029c3a280b30396352c1978d551e8a25a2033c2a90d6a2f2464e88c51aa6038401d80d900ce1d3c3ac90910eba3542244c8c51aa61d6c244476187f62e1c711475b88a205846a74489918a354c0708c9d007603646a88489010a1d6c3b087730fd2049422e8bc908a2155c6a78d571c5e0a7c0738d4712d31a8c6ac48c59aa61df622b8d4c8ebb02ec0b08ba70d76099a35acbc91a4e03644628d46841f39bc820416187f638f482381610eba39bc5e4804912ce10ba0b0ce3d0a42411c1fd807f193a036405d8d55041e33cc4b48991090a125424c80491aa6310c036803b035603847378085085e1d6c9fb877b02760582107c3fb098639348238e3d0176083c8e48e790bca1ad43be8d5304ce475473784288efb13444268e6f0ef9083e71e8521208e130c1fd807f090a125424c8d5318860384255820f198221340868e6f00924fdc217420f80e2327406c80bb020e075475392a905fa1de44b88759041e341a4c8cbc90eba25a424a884c92d338f48278e228ebb38f405d845d1aa6) (ReplayFast.packedGroup 6 0x16240f680bb00ca015402d8bc91a9e3a0c1fc85d31176355c14f80e71a8e356435188e51a0a1ccc320864501aa034c47491f30b4200cc46f4065800e000c6a985c501d602746a884b1039601dc64e80d900ca06cc7ab40658006019c62180471a9a013403c80071aa61714075809d1aa212c40e5858901b202ec17e80651982036c0548d59060a0c2c6a38d450166219c35081a309b61e4c0f940db8006354c058c4511a9d02a61fc8f4b01ce132c8dd86f90c42035c29785970daa051c0a18e61248208741ac40658006001c6a985c501d6072c64e80d900ca351c05886a101663564054877b0f1e217a054cc9d020e011c6a6800701b202a2059c2fd0006019c62180bb06163514176833e8163000c0038d530b8a03ac04e8d510962072c06c84db0fce1e440fa4065800e000c6a985c501d602746a884b1039601dc14d80651ab102a6985811d0a4245ac6a74065993a041c0238d4d000e000c6a985c501d6072c06c8d5703ea039c3c78d4f0ef60472023c00302b50116740851c8007000c6a6809d1aa232742898007008e33cc03b84b10396011422d8bc9016601942b591310a3e355c0d185c301b20a7c6a380e911263d5a032cc9d013a354400380031a9a011c67984b108b62f241fa80bb016602a42c987f9089a1f5c03240a983c2162404e85210a4a41b46a784bd1c26111c20190770afe0c6a032c4631a9e121402ec4bd02fa3da2023c109034a15b433e919916f101160018d4d000e162404e8d51193a02ec17e80450a42011c5e4805d1a9e12f470984470052100c06b80b3225e45dc28981e119e6161c2b68b0d163101762928006808f01940228521000602748728d57097a111c30c861d1ab23f7433c83110616352c5fb8d44808b000c07280451982029c05d830305fe0c146a58d451ab201f47a0404581620bf404e8d51000635341fa8c9d0082001c25881cb00ee0364083930b0e821de43eb805d1792048c62180451a8e0bfc0548d45003e0a9417780471d7101160228211013a35441488d27042a351417690ab05a212143268464815302746a880bb06060bfc1828d4b1a8a35640ae84c10b7e13c202ece490ea619ea00fc6bb0d5e20d2001c00319823274003805d26161dec3c7801f01b2036c05486850b7e02ec0918c4309363bdc27484eb0676130441a40db800e000c660805d193a041c04e8d510962072c0f6807701b23a9c0718a1517910176290852b01b9000e00f800317920174679807b03c2036a0b0c07b01760bf406b84c11ab20c4418586b11a95036e02a809d1aa2001c25881cb00ee036405d85c301b6149c513405d9792327404e8d511b6e001a001c01f013a354400384b1193a170c0b08003141233ca001c04900f604340018d4f097a0fe44698e1d1c9a00c4737852f00ba2e6c33b4003800e170c00f809d1aa212c40e5807701b202ec02d8d5705320a7c6938d4701d2000c7ab8d4b060a3d046ac41618a42149406ec8d31a9d007e64e81a303622dc4621400783da02746a88d55000e12bc2598d4f003e3562059cc9d0a2607b404e8d5101b233040b981071d06061c621401f81761c645e48d571292232c298801d02e601b2003cd5503da001c6ac87191792007c6a9806702c2310a00fc0071ab21c645e480b3003e352c0e48d5503da02746a88077017603746a68f1d02e607a47e48c991a9e3514184805b0ed6355c3a28299053e349c3d98d4681bb001c6ac8719179235542268d4f1aae060c4a48c430a4214c40918cc0816735540f680eb01ba03a46a98c431a8e01e405581e912a9001e64e8185188606c406e80071a9a007c6a583110392355404e8d5100ee02cc5e4805508aa1d9c6a78b631f923302059c185188632740d880dd000e353400f8d4b062207246aa81ed013a354403b80bb009201b40b98fc91a9e016c3b28d570eb20a640598d0c830b001c6a68d5503da02ec0c68bc902c206120c6c04d0176117422a8d531a9e2dc424d88651ed106166a984bf0936172c2754007813a354464e80d90a26116c5e48185000e016c6a781871886060e20681831aad061e2458cec830b02746a88077003e352c0e4831108b62f242068c9d089a353c6ab81831886037424593b70ec9060e6aa81ed1d06147c9c385311ef6190c72b401f830a35340928c9d030a35342898d55013a354406c80bb003e35645d78f45188601ec2458ced021233ca00fcc9d030a35340208d5503d602ec0c184bf1ed635140f6809d1aa20c2c00f8f4300f601e467981b91856310c42b848b0ead007e04e8d511a8a193c6a680bb1a8e355c14c8d2720de1ebc3ed801f090a08da0c2cd55030606145e48d5703d602ec25f8f6b1a8a027414c829f1a4e351c0c38d590d5e0c9439492bd1f163dc20c3c0e9042a02746a88c9d0176193c7628d2b0d423cdc62141859aaa07ac05d8183097e3dac6a2809d1aa201dc64e80d901c6115438c8d4f1ab2234c7e4830b0a424a3466041839aa60ba46aa8d5300ce310c0f6816188ae11447418d4d1a9e3f240b9411790923bd43d84067993a06c403341158cbe383a070c56b0905029e6a3829f1aad027608a8c43014e01140b0809d1a9a12643b0409d813a068c0b084010986038467981171aaa074464e8109022a310c06c8f530ede1e040c1856b08f6125c0adc4571aa5027608a8c43014e)) (q (ReplayFast.packedGroup 6 0x7be7ef869f169907b610e821b237a396a0f4c3f30d8a14520f2c42f009a0bea0f0c5051bf9026e17a809a83b717f484f41d5904247cc5f74025804a4da20e8c445088e00bc13241cf852e0a3c35f41c59bea1cc42a88ff9157a1b5c55b81c5241e2aca0e2d3131ff200dc1cb8ab71db221043a48df50e6e309c55c81c50ce2435c60841cd8a06140448889bc82b700140ad41c59db2210441c87491bfe22aa094c129052e3e920dac0c911d627b20d9c90303de25820d8c04f0c0502260c980888357431c4ff4025805600948b48f22834b49841ce864700a1068600283a8833f0014a01419782163752084c1090cb9063612c839880af4f3402b40df8e6a037a05dc0bb2435061e0e481f0830b009451d4157873e055a0c1c5e5130105f62f687ce82d717a4892409f8db2027a0b0c39b0c49057e11f859e82bb00ac25a415b808228fa0a3c1e31269002e344800a827b108409e40a38bbe028a0a2c507150d050e2f282de8267191c904839d0de2177c9e68c1920023e9405889b9046215541fd8996824f1914904824f1816477419d932b19d64852092c5df279a04c44e8901312a64f3a091c5db218904763a487e3101643fc20985d50f4504368b689828217175c339884f10a2214c40388090e9245346b0844b0d4904260fb89ce8207035423d40e5866a28ca02bc0570a69038e8a68807105220146ff86731baa1db459783d10d4d037e396815481bb19cc84c40db84823c9206cd023007902ee0318e3a816719cc3e687ff0d4902c695a860081530d3c2d440a79b1e11545e8409f8dbe1b945a6409d9a5e34da031c005013a1cdc0318a38813b001405480a70e5e1cdc97b809f032e027405888f10e66026404887370e5e3f848f28037229102c619d809d014e3f646f580d50e5e1cdc97b809f012e065c39980b307da02c480240b38e5e1cdc97b80a7013e026404e80a909be133435f82f51bd617f4002809105323f640cb820b052e05e402840a9814e1cbc39b92f7013e025c0548199032e024439982c3057e00c48df80d719623f64058c41b100102a62c286d3274a1432053c33b014e11c403f8c5505f60bd404b82c30061029e8188475013a4e9c238846d0af601fc015801906ae3fc495f83bd1ed63c0415f809109ca0bec906872f0e6e374c05381331f361bf40a281030bf6097414a827f2401029e1ab92bf0e5e00640158ff11ba61cdc6618208813b435404e91d121aa15fc285809f012e1c7a04fc197093e1ab451991be813b022c002801481133c1c1de40858ce205aa036d097263d019e2be8dfc80cb07dc167405d849e14d202bc5df0262091c12d93cf08f200c2020c0410e95011e70589fe808339bc510403b8db226cc3074035805e007412f401f81260bda009ca5d1a49001e36c8a188007000c6a680130249000e0018d5300260ba2001cd570026001c05d84bd00063da401a84ec800702ec003801f1886234c25e8d570006341c2428e6f18420e44009815e803f126c02e40139aae001c00f83f90006341c05d804900da05a4660848d193a041c04e8d510026354c253807701b2039c14c829f1ab2349c6a3830501da1a8c7538ec503aa074c6a28d551a9613247b7401f9a9a056c009c0070026234c70e80491cde259c7784013800e12f40018d07013a327406c8d4d0a26007c0098cc103b605a41038f851d06147c7e68c4311fa44c40d58cf28027353400384bd0006341c6ab82991a4e004c7b38c42802732740838057013a35441fa80410006341c03b804700261cf43a287790075011e04e8d5107ea122c64e85130082019420c81070006341c06c822f024e1dbc023877480cb32740018d070f961f24023c7450eee00ee5be8d550e4e38b200fc09d000e12f40018d070176007c0ff8f6909423d9c6ab401f8a3e32746a68513000e02746a880d9017601b47418f49003a310c1b58fb50916243c8bb892f261a0f1c48540078006341c6a780070912007a003cd4f198214a400f8007193a3304083809d1aa2353c1fb84af00b6000c6838077008e1de43eb8759171a11942b5864d00ca35542b68cf300ce068c0db8c430076021406f80890e7a351c16c8211056248746a240678006341c0ec81d5193a041c04e8d51095e01dc06c819f089a11446a68d531aae0a7c5b881611a8e32f462140659a9e330402387790ee2007c64e810701b2355c14c8d27007e01940d18fac80cb000c6838cfd08a2354a02ac3b3254d011e04e8d511a9e330400383f7095e007c64e810700b601dc06c93c3023a042c9d9836d1aaa33cc6a58d570532349c01f804708ca1f6439f821520d23512023c0bb00f63d1404e906921c5007e3c58bc8800f353c1978cc10162354c2428d4f0006341c05d8007188611545e480471aaa075400f80df014d011e2e69276803f11545e48529193a041c04e8d51095e016c03b80d901764aa4753877b1aae0a7c00f8d4709da35242608d58800f02c46a984851a9e000c6838007008e11545e44047908e287c27486b90549001e35e85d109d1000e06d80070396000c6a985c501b203ac0338c43008e353405d8055090a3f8c0d181f30f1e1dec026809f00f216240f6809d1aa232741fc842b085a401c0dd806519824c2c29080b723e501960d0810d2482362448889de80ab000c0338c43008e35340038d530b8a) (q (ReplayFast.packedGroup 6 0x2a9a18bc36700790c4e13a91f5256e4eba182c305069e1bec31f8275137e3eec89f4109858e386c098810923fe0dd2182c0b7280a001418285dd016e18fc23392ed2396267a182c0052801073609e8305038a1c0c36d81cd078e0f04188c9ad12ea29ba0e6c703060a1b6c148413d9db20c1497d8005060a3b6438186db144a0f1c4e9813d0f8e0f0c88290ec827b1c0c36c8ed90db60c145a388d7038a04f40e68516860b39bc8b987310e061b6476c8ae91db20c1449f830b87360f52184c7c505690c1676c9202822f0b3c3d540018002045a17fc00127f90bf600084b685df000444242e980023bd201cc00100710b760008e8685a300043dc42cf80021cf205cc00101710aee0008766856b00043b542b1950229ca0b7cbb902de24aa147c4231bf5099e8d68695141a13041338c7c845f136450541f18dde141c29e41a38be2390a088c0052451038e39a8abe814b1cb45654077841e3efa03ac0fd1e0501ce378925e80e312fc306406f8002038a02bc46f126e198a004c0570c3500061748cbb014a044403888b1000201dc03a81a3107620e440c8dff00de22dc32a88af05de260c1e683e91baa0022037c1a3107620643f8811100e222c4000806f00e601dc00282fd069e25d46708f31115e275c16188a11fea22b47f688a9112e275483a41a380023b6438188b70db622743988e6f114e156444b411185d232ec1ad8001006e044445481a3079221ba0d1c9d1197d044600088890dba00dc039807706e21c0c41d87f105fa10744508fed0aea225c27d8e6f113901c639b80010222068c30288a902fe07c443d800500e221bc037825305f9068e11788a68223044445781a311520004038857110dd08be0008559038a39bc44b41a3a18e10cc7fa4111914e01c44378001022222a40bf81f110f6001444183c111160d3c397841d1ffe22dc45083cd14790446174807110de0f0444589d11975000617483c9000221ba052c86f00e30f241744009916a22b2000c8b30e6a000443d8005078e220a000c2ef05fe0aec000872d0e6608bc03889dd001101c63968733045e01cc0388075017e034c0c58c29058e120c1fd825a80130aec0df80010e5a0aec0d180a5001201c403a8111076643a462791eb056231243b1889b186e20bc61241118b2a063c15d82ff00021cb4399822f022203049968f0f2026096a088c18f05760bfc000872d0e6608bc038828f21624f1416e80491d3612a41c68e55074e0442147c72d0e6608bc24a8f1a845f07dc037807700e201d4986849f189a30cc2068ebd05860afc02a92bd18ca31d47108c730e1e23cc47791a31fe9000615d807700e20004147822f073e316a117c2bb00e201dc1478075189a0b1c619818b05fe08bc2c487330e5a16e415a84bf112231c426b88b0845f0a3c03b8071057631cc03a8c4d05860b1c61980550e5a31940c582ff0e660c2411786ef116e07043878c750996287462d422f85fe0dcc168822f114d0a3e17f828f058e0b3a147c00105fe0aec5ba818b05620a3c18282cf8e5a18ec2408a23059d0a3e0a3828f0e5a0aca158c07100ea0e7c624428f88fe0dd466286f10dd647aa000c72d06160bfc15d800125b60a3c5ba8147056211fc1ba8cc50de247aa158c2bb25c90a3e1d982c70372492c23f400185760bfc18583111c4601c400083050812263c240847f0562101c263924b116e43ec51181b906260ed44ca86ed115a37e41478941129a047c0028a1a862701c403a8c51189e1c3c625430580de3314163930f16ea131c182431180e601c403a863b11860b1c614430b85761cb497282bb00e201dc6198075189a0ecc632818b058e0bfc399830980e201dc03a8c4d1bc216e463a8c730e1e0b4447b42cf85fe1ccc45382cf11210c160c5908685ff0aec81782ee85fb32fc44142bb8e5a0aea171d01f058e0d5c1dd83e101b50aee399809905760b8a168c07300ee23b446e88c105a23fdc73787dd1f462322117c077045e22e468e88be8577229c458809905760bbe44583c105d3001444142bb883a0aec44842e380ee01c445382e30fba22c4248889085c722843f7807300ee404445b422f80e601dc0388491045e1f7495788da856b01cc45e88e311ce23b415a88d885bf050c09842d99cde2a82168c07300ee01c447b88dd11aa12447fe8ee2859f22dc458807700e2124411787dd0fde233a165c08d0126026420e818b031e0b1c43a806d0462050c4d142bb915e08bc45b42b18a3a40dc2808480851f311c63b860b18d908be03b807100ea4064248417f8ac600dc147917306e200cc85d82a90a3a10340658acf056217c401b828f22e60dc40198e6f21760aa428e8f5f26d20ae452f87031076201c87f85d502fe08bc36a428f8ac60a3a15cc2b710e6404c25442b7858e3c2c4e192ad0ccd0ac68b980331cde154454642a98d9e140c27f850104620e2c1d08030853729bc14bc3c1052300144fa428f800a2782132c005230107c62b1800503e1097e46389ee84bb01f403f80c701924fa212dc099074a42c2029c5b100a5091e6ff880f0e2629045bd42419dce0bea118c02f0bda08c211bc07d042108c61628210845f00141ac421d806249049d241ed83da00c210acf6d0379081603f82048423199464f8668841f16540114207a17607d628f81f3809236220f8c3c713f1) (ReplayFast.packedGroup 6 0xad456586d7074200141cc88a3158227dc08590a7078e264c20b89af22162b0c54783810e490e860028ac9073201948a04181848637ec96590252056060491741038bbe08449248d7702061552079c87512020b1c0798f5d210d0e6600289a88717260c163838b07b60f640168a10825f17b401582cd06aa0b8c09791bc87230db41b8800522310df601b82c7077603cc25482cb0d0d0dee6e58b3086e70dcc33a866f16dd0dd65b28b6916cd0dce4d88b6a85830b0495c82f686d71774376841f12ba276c3454367824e34621acc81b06a713e476b409d813a34e219fc08d0126260c1a7916d203e386c0c78eec845f08bc4fc43358ce20caa198ce3d11c217943fd432f866a24e2196c421248d0cae40d885115b9049632292d9000a00a429a81251f490c6e4d2851c863340ec47d4317800a41f476089d725810c2612a831685c70d5474540db858e0c2417c8cc50672093406d89c300fe0b8a06dc2c706120be41268cc5067201ec06d430980f2023404982e301b7063c0c580da8607001488742dd800a099215ac73122e5099653589f084bf00144fb4257a3b627d20f2c73103c9091636486cd10ea0b1c9fc8e1b210d079637a86eb1001065e4e58fa4831b2e5c0f241279d6a0f2a062c5a3156a1e1c6e8405f83ba47aa014c0172492049a00bc64500521cdc32292d90e5e017c00b92bf016e302c8ee833b049e0afc17d80c50bce1842062c4bf130a2dc2014c6d11d85005e03e80170052031c9f18197018a03242dd405f831a017c32292d9069e4f8c4db85dd0bc2302c19d824f05f6013438f92971f01017e0c6872f0c8a4b6405b8c0b06761e6c12786cf0d92178417a82fb252e0afc0268541110e017a0cbce670da21b347ce93e7145506363999249038a45220c3c0630176005488a846b257e433c5ae4167907237fc41d8819258243b4832907c827b38a48dc897104160de41ed83b8823b177c163903f1ef104461cf8352821700ec5528111016e042618d8aa902122a2c08e80dd15560734420874910762064088803b154a2a8c0b3813d1542123c336800513e60f04536810b263e2ab45538ce11e620abc9cd8fee82cf042408e80dd1556073441d8807022200ec55286fb113225dc343822d078a431c2fa8a6d11022a9c2ea834f04ae0914729888e827b0014099c9f306362aa408e80dd15560734420874906da224c1e091810e622ab408590990d4a0fa4725830301da12ac0eb81868217044401d8aa506362aa4336867106590426002811102122a8c01d8b10821327cc08e80dd1556073441d880702220f0453688810132042420685f9220608b42548aa682130c6c554811d01ba2aac0e688410e9220ec403811100762a9485887d509a208b435290c7065d037601d8aa5023a190c930403b82220c6c554803b0ce62ab400289f30cde2a9c0cb811c8077042401d8aa3023a0374555810b031a4602085c10901ba2aac18d810b00762a8c304811d02661a5418c8647073a097c6b641338212047406e8aab02160c6c01d813315450426088811d069e037455586f102162ab418d803b15462aa444c813d2146213c42988190e92042455381670d4d04262ef810882cf0ca401d8aa306362aa451882af238104f608e834f079a3ffc1db8aa7055e176c32988191052059c181813c82cf0c6c3538aa8827b04741b683ab06362aa40858aad069e0f347ff8aa70bb60edc1578653102e214c59781d707a61f1440c88291126098407684ab056903760858aad023a0db418d8aa9112604f41f48841079a1d2413283ab069e03744d58fff076e059c55340dda28e075c06e91d706060cac255818786120f4a085c72d1556047418d8aa9039a21043a486a506362aa439884d9154100ee08e836d06362aa42eb800513e6061c55581cd13260f1c4208749021600ec35386a501da11241808e928217042c556800513e60c6c554811d078e26ac3378aa7032f25d48bc418786b2042e18d8aa90ce61c342eb811d11260014085819713e62cbc1e681d7030e1cd4555813d007603741e38841061a1d2416e91d6830f04740028aa10b1a22048c08cb3153d047608e8aab0e6a0c6c554811d155629141988aa50dce2a8426c8265030e2a7419f858913760d620c3c31b15522a8426c8187154604745558331154a02cc1ac433f8f820c6c5548aa109b204745558331154a429454f833f06b31cb4556433f8b1a4e420c3c11d155629141988aa50dce0c6c554833f151613540c38aad0f6e26ec92e858906b22a842a5858d153a2a7c85289770aca0f2448f8e7513e50d6608e873515550cfe088811d155629141988aa50dce0c6c5548899030e2ab419f865d0e6a2a9c550854309b226ec54e8a2d0b121c443778ed5153d0cfe18d8aa906622a945568673023a2aac92e83e70c8e306434a8dd0830f464c08ec0370222001408e81871545047618d811d15510cc618d8aa906622a8c19f8aab023b291436e803315161c0c420811d006d0cfe396800506362aa439a8aa109b20cc45518a45155a1b8c19f8aa706362aa44f983c713560f045368881263e107433691af153d0cfe52286e306362aa426c85d918de19c451690850b12163c54f845f1fae2a72198c00527e90cbe336832da63e2a9a18dc73314c9061e8c089d1110102e60e48303030e1e4405c4319a71a))))) (q (q (q (ReplayFast.packedGroup 6 0x27fc0b985d92206103432b8701012202940208ec1069e43b40b393250df609d40ad80a90e6e0f3451e89f88083073441d8807000a06ac116881913fe05cc2ec9103081a195c76082b51cde00141a7872f22260f740208313062d024601981cd1076201c002801913fe440c2068091206e0ad2048c033039a20ec002801913fe21043a4809100c6010411a8a048123001401981cd1076201c00c81ab045a20644ff81730bb2440c20686571d810066002817300321cbc048873706322052048c033003205cc19d8005040a068c397825f058e47947ae8cc5142202440ca840f0a91097e00282051d81068e0d1817280330814002803300324f8c7604019800a08140198ec10082073442087491076201c0b982c7069e47947ae83bd011625d434689271bfa0064412800f0baa17d411682f506521a9c43b90ec840b05cc04c8033000a17c4380818902b61cdc19792d504be184c2b3418982e600cc4b581cd10821d2441d880703120ad485d916883131a840b980990e02097439c8189045a3a6c22983290d5613448798f590381062604c85f50bf2175420682c121621f5425080571eb2153c1268205031206f214bc57f01490a465d080a483f711bc3304173800a2564002899f0be202cc0e6883b100e05cc0fd84fd242617545f94173800a40f4052873102e507ee002893282e7479c76c899f0be239bc12b8217069e02ca0a0c39b028205cc62080b3145e07ec14b81cd107237fc37e8291000a0e6c1858627069e40841e6829b1cfa16241a68a39203e059a14dc29110e20a5e73782b4852307fc620426196622bdc1bd83fc84b313ec73886e51cc908ce015908a8263267409840dda7c60e0c1b340b19b3a36642b68cf6810b00f4399837101ba2adc01e823301622acc2ec8ab9010a0e6454642338e5a2af206ecab901ba0214546803d113e1cd455884d7052e29bc163841d01b60e0455e8a47074242d437186d10cca19b427940b181ba02c411989d1053508ce06e8979178e0f2429a825913e902c61b8829b010a2a3455c82611562135c55b803d113e0a440588ab50bb64e4c337823310524214052881908be194c15780888163177431e9361213602c41b58f610fa10a46042826109d22a3455c8ab109ae2adc06e803d016e2ad43378db30e5a1a52130c7350079021604280dd935a0f1c1484085810a2acc0fb8370810b037455e803d113e00144fa83c1078e0f2453789ad12f21ccc55c8109010a2ada084c099058e12a466283810d1a0934199924111f10376396803d800a27d489b800513ea00f406e8ab303ee476a06ecabb01ba244c01e810910762064403800513ea15a449083c7135a02641e08cd914de2adc8ca855a81bb00f4084883b100e00144fa8abb0ad2248444f82b501b2037455983c7135a32bc39791050782096c188840d22062ada06ec2b5065a26f201ec10910821d2441d800513ea2aec44f8a8d070e036406e8abd068e2acc01e92cb060a1cbc55a8ab907821354537826107ba2adc12a891c868f201c68a9217156a0d1c55b40dd95760e1c2b48921021220ec40383911566485c2b18ab101ba2ada1c8cabb070e036408488410e9249241828ab9267a2ad21c3c0e31575042655d81cd0212395a1b8c979000a0f244fa40c587ce03141e78155149e162c6b24367869e008c04c87390dee3cc41b3423d8d9e08f2158d3e313060b1c0868f451835092e81e823081b3036400280b30212093c51c422f922a12f490f4191845e0f240a6c14d09a62662084c0d9016600dc9e692cb021248ec28e4181845e0f0415841098166036401b8427000a4f341278181133d040e213841f279a3f540c0824b0322040a06cc037016600f42ef80d9021207dc4ad41098c3e02ce05980e38aba042a059c0b302fe0dc401b936501bb14644e681ff0a3e42fc88286cf10e6013477b81bb0cd236242e982cd0af102ce0598563159902ce00291ab14ea29341c88e6f220a2512052c0a5124602cc2b28abe81671cd408440a58212038c08480a50e22152c55740a5814a04241c38ac709b2038a052c0a5070e2b1a052c0b3155e02942a98922814b2b040528ac317820422059cac1021239bc0528ac31782042406e855f12450296084872d159602cc052876d155e10347d980dc814b042405283ab882a1db21d4c33f19890e8616383b71cce0acc19285c8873319c49a143878e660422195c33f0951097e0028e4312d645a2084c25f159204247378aaf0e6e153455f425f9592467c084421193a2005a084cac90732097c032832b04be2b240848037039a20ec40c8807073200144ff8211145208b42ec9103242e103432b8a068657097c5648109006e073441d8819100e0e6419582b51cde2b045628aaf242e1b6c66c8a8e86572b1c5648acb0dae042401b81cd107a0f04195437d84ea1bec1c3432b95822b145388671069e0caa12fd1e904bd08460d58a2882132b1c1d08ac904220ea41d58ed91076097c1e389af075a00cc547837d05aa0fa43e1884b021219b45618e6f263e0f0492a437d9492228c3868ac9079a0df477743ad8732097c1e389af11460e0488543ab800a27dc1cc8acb078e26bc06d910a87530e845604211873208b41d48ac90742097c4518ac113260f1c561910b135e17940af8131049a0e04163902507f600cc10843a99592) (ReplayFast.packedGroup 6 0x7ee005892a83df002c0f741ed8016091a0f4c00b15cd0736005895e838b002c4d041ab801625f20d4c00b1555068e005828a833b002c42a419780162c120cac00b0a65062600587a882ff002c43441738016496a0b3c00b23f9056e00591488283002c5a1413380162b52094c00b15e1040e0058afa81e7002c54c40e380162c2206cc00b1405032e0058aec8173002c52a40b380162bd2048c00b161501f60058b4c80cb002c59c405d80162cd201bd30501ad00661d9918e8017006407180050016446451c8ec11cde01740e2401981c6001400580d9003200dc8d5910f27c6022c11f824d1bf6262202ad233014901161b98374807b13fc05240378032309c071401981c603640028055007a1bdc00c8065137a4f342ef8309048637ec05c4019807a0154002800b006e0064887403d81c639bc02a80e301b20014380803d00ca26f42ef83050486040c5d48129032e2e4201ec03d00aa038c06c92c3008e01142818501006e48bc4de404580aa4b0c07180d9008e0014005851d2356038c06c80552586011c0028701137a0114081405581c640f4052807d00aa038c06c800500ca4f8c4cf407d81c60364002807d00ca26f412182551bf6024405980b9933e0d3c36a40b380fa019407180d9039a20e46ff883b1032001436686f70df63e4c4cf91e720ca462a048c0e3137a0194002821f232101f605280558016038c06c81cd000a443c737834f1566085c02a817b22262b8202ac0e301b2073441d800b000a443c1a78e6f1566085c27d87f10a9a15d45668731160e11845b6404784a60e02022c2cd25d500f60058302806f001400591aa806703a405c4019856a25d406c400b801600dc01981cd1076201c00c8687045a211200cc173008e08b461d803d02e6006402286cb0da600cc36782f9012637ec136822a808b05cc00c803d0da60abc0228369008e00dc01981cd003200f427f80a502e6002c020883b103220e427e86d309ea01542ec85d713fe0f0476f80850122085c1ee8aee80ab33a44ff835d010a1b6c36340478066073441d8807108a00da022c07d14a1010627f85010d9e08dc154403d806605cc01e804100161a1c022832b039a21043a4883b0fbe201c00280370032104c87f8d150baa29dc3d181a9225901160e6883b100e00640b9800b007a1a1c7378005006e011400d809308d2262c90b8d1513fe011c19482f300aa0f04048cae306fa29e2023c1cd10821d249d08aea808b006428e81cd1076201c2068005220627fc065800b0be24da476f863315c501060b98c3b007b00cc01b822d10f2073201bc047001600640b98e6f007a011401b81cd069e20ec420883d100e1fc404890c7008208b43438a9b22263cc40bd80a51bbe19b48af85891ce22a32048c00b152a011600580191cde00f454685f10db6011405986a102e61cc412e82c7069e3d7480f83810032002c3438e81045a47c4853404582e61a84380817f12ea1ce201ec019001639bc01e8a8d0e6e1534548403d80162a5a00cc019006717c40594019856a002c0b985f1039a20ec40387eb12fe042c019801904ba00f40f48547057a15841af822d0d0e0cac0cf8141072e27aa01ec019021600f4022804780160b72022c173039a20e46ff883b0fe2201c005834f13060b1c80f83cd02f60fa4391866d0cce117c7f680a5083a12e43434019801625fc0e6810b003220f40028265069e2a5454b803d00831b5c19a4019839a20ec40383f30d82006201ec2b5021617c42b092fb028224b2019c701021617c42a38561007a05043a34019839a20ec20b82d5000a011a005c00b12fe002c15a870100320d6c39c855d0265002e020817300664f8c0e6883b0032011420693bf045a022c40391030016379a022c1730082002c01980f30122026402240f3808205cc07990e9057e3c6a079c173008200cc9f1800b01e64dc481b851d234e140c04b81ec81e705cc02082fb05ea025c16180a8808b0d3c04882ed077a4fe402240918942454c251408b9e1e0b0c8b44041803200cc0e6883b1032201c0b980410116176488190c7081a08b432b8df08117002c76f801880830f2400c400b806605cc020833b0016385c086400b82e600cc0e6883b0032002c11693bf081a010404586b3100e0242054d2ff2049024682b897281170cbc78d4041801605cc126803312d6073441d822d277e103440380410bea1754045809905823c6a045c033039a20ec00c93bf082a10341e083c912de21ac81240418066073441d8019001608b49df8415081a0d6c0b993e3069e022c163901f07024fe46fe851d1101002e01981cd1076201c0b9800b008202449f1812f095203cc04b8e1b04c64092048c01906b63b04020c173015200641ad809909520102005c0a900320d6c0198173056a0974005838100830624896400b808205cc05482b504ba00cc2f8870101220d3c04582c7203e03cc34693f9033a11bc005839b1e46199c32591290982420a020c17301520ad412e80330be2056c0208091069e09140fd80f2808305cc054815b008200641ad82b504ba13740798ec082b705cc05482b504ba00cc1c08569033d04369f1843b058e0434158868d072a11bc34184df099d02a600c835b02e60cec74d91a51d8102466fb801880830ad48ce40198066073441d8807000a00640d5822d1032)) (q (ReplayFast.packedGroup 6 0x32c2ec81410fe61fd440b8ce9055e3fec1db80d900520d3c0d483530171001e2c6800908763c2c987898303d2117c336800722ce40420a0c4612022468492882d90281082e04880650356082a103c01f1e4907de00a873881cb02dc0724187825219c405940e581ca061c10389d1019607dc040c1e9031203cc2ed80b30fa6020411a424b877a0eec0f5905e81cb061c103811b01ca434439c41878e62081c0fb89d104d6061c61c824f04960d3c670915f1cbe0abc14d81e9146e447a14dc66d0196176c32981290266207c07982630fca118419491cd0921092e4e88005040e032c06c824b04d50a4e23080f2849707dc0798731016e07a42ed8129026602e4337855727b608d60858e6f0109085e13180f2833b08d46d64187a17606741258187042d0a2e230812903523ebc3fa81330fc620720c3c2070b1227440658187025238d4143c4f90351092e39889d1084e1c841078d88833b27440658207030e067406480d50186097c10b419d93a2032c0c384610bc607dc1258731040e0a1c03c8093011a13bc0ce8dd9082240940d44287830e27440fb824b0e62081c143824f05f60a74303428789d2121a135c11b01ca04740a38721246e0eec15f826581ae02340df40e5823602ec02a80a500fe1b3c20380e484c709840918819105204a4931813284bf1624840825f04c319bc094425f8bb6501c042418783ee03ca072c21d12220a1a05dc11b0329005604c872f0e66002407292c3122e083c00a8185070a31149e2818b237d00563998009122e083c39792c30132039412f8187002a02ec1ab88c3003a4f147a78fc084bf1cbc961809901ca0ab44e342558132046c0df4253821a0a5a125c4c50345091e0718671012109166008b81177508de62e8d7b05ce34d211acdaf0ada33ea115d1f7056613c2111c03d0a31084627d84130be5082e27c85f2839f15ac2de41bd8ad6143a0dcc56b0b71068e2b5847e833315ac70040a58b0202920cac5830149064e2c280a482e711d4052416f8afa02920b3c59b0149056e2ce80a4828f16b4052411d8b56029208dc1930149044628580a4821b141405240a98036102a04bc221012d01b6873806c808f4f8c02340a38de20442038c07b00e1025e136822281132414214408389a2117c93840818bb61b7c091846109f2206c8fc9095223900a639787370051018e0c486950c9637a2025c00502cd00ee2d380a4802f36040b740098e5e005c0048737000a08aa004c0171cde1cdc0e780170e5e00ec67381e901024f8c1ed834f077a00240bd82050bae012c66284a9067a3c04116840f0cce117c23b80a5032a15cc63587f280971cdc0e780170e5e00ec040834f077a4f8c19f83ef00c6012c32c8083200e066423c871e8107005c39781cf007602049f1833f07de012c051838a8103073c00b872f00760acc8fb808300c6107415b8d0108f5018e8f183ee80771cbc01d810d056e465403180e5142e056a031c12f012e1264054403b867a41c200bc1cf23be1cbc0028063039e1cdc1e680170076191408e403b8166339c0f482050bae08b436f80f30076105c2fb815b100a10746ff81730e29005e116800500c6073c08d83cd0196005c102815b028e07a4040817b032606e405240818196020405981a3223902062ec808908be06f488e8081012206ac406414780c600140ad81cf028e064c0448cf1077a47240f5834f0c823c220a3c063000a08b40658017040a02940a3817b037306a407984f90c29051e002815b039e046c1de8147012606e2101c3570525051e05280cb000a005c10285d91c861cdc1168063039e0f341a0834f24820cec32082f70102051c101843f19123c22101c0a5032a05fc0f78c86828f176404881ab0405018e0028063039e1cdc08d815b1f8243a40a386bd0415073e39b82c7039e00140ad870d0421073e002815b058e001439b872f0052499a08dc33b0236073c0ee87370e5e4b120e7c1dd0e6e049411a82f70766488c08dc11b0736073a11ac1cf0e6e0f74092800521920cfc108c02924d1073e08d81250e6e077439783ed05660c9418e90e905ea3a940e742078c8a4a4c108411b8236071600281c48237046c092c00502b5046e864811b079a081c1ef8325063a0f6407286bf05ea007c09281b7045a396c10288330c8200b40f48d1f019621fc059420782361cdc0ee8207046e0834078872f198a0bdc1d78005042200a41058234846f43247d5872f05660ea439b811b219239ac39782111f560acc1a7820b040e00a411ac1970852366c118c45d17a5081e864811b0e6e07749ae8e6b1f561cbc159834f040e082e8ca818724e1081e0ee87370e5e43249ae8fab05660d3c7358211040e065c21488011b3e0a3493942078052092c103411b8e6e077407f820b219208d4735872f046e2e4c08d91bf04d63aac7b48cf50a7e20040148231040d046e18e90e9023508de11b83210d720aaa11bc1dd0e6e03fc10582350e5e39ac10890c90f6a46fc755823700520b1c333423781fe3da42148b90846b077439b80ff04161cbc807868f21d23a92115c15b005300a47378e43045602640e280630b66005498686ad04820e0a115c1c51cde00a410280f302660214057c0cb082602bc05284ff03260c6a10fcc8f0149085e05b81e88017002c130420580162b7a0b7c00b02dd) (q (ReplayFast.packedGroup 6 0xdc0038731057e48dc004864d00c6017421281df01861cea02ec05d035d018e74d800701320b0c91b8fc124d60ed47df856f024e26240f2405d8e620b0c15f92370e5e03fc02e818b021e096c395838303c9017639783b90d9a1cac51a8fd2806f0b0c15f923702360ee47e0862f06ae02f42128014803f002c15f92370012001c00280d901ca081400c801f006e011c08d83b90da6029408e814704c9011e39780470e561bcc13081e8808f08142c4803b8bb202e40798085068611843748986806f1cbc73787311fd6162401d802981e6042c20b828a803f002c15780e5040a00242ec8007000a0364329881f0fee00a47f58589003e00ea014c0e5040a00242ec800b055e194c40d864d000e001406c80b901e602143df873109ee04cc057810a803f02e407993db217208d200cc0e5040a00242ec800b055e19b432988191052001c3978731026604a424780f2802f001c39880e5040a00242ec8653103e1fdc0bd811b026603cc77192510469002e91b80e5040a00242ec800704060eec1db802102f6062c08d83410d9a002c87482f5003e0bdc116808d10c6005c395866d223e07a400c840d204a065a00cd0a1100a203c09180f2802f1cbc2c4871d002e0c9c06b9081036a07a412c825f0205005e13e827f002d002e1db86cd0776062c0108203246e001c0058283062a09ec142908704f23c3c17c86910126218c00b872a8017001c397873106520edc36886cd06820eec08d818b246e039410280090bb20ccc843833900161cac88f84c7015607a49388216801705ec397858900e213144f6908124e207a413182590205002600380db0195001e004818b031e002c00c80070196011c96191eb1d66081a003c009001600641e6811b031605ec0728205005247ac8748007006e39bc0f780f308c20174108807c80bb19c48268e8d23d900de2ec8036800f001c39b81288053002400583b1000e00640c7811b0e6e4b0c1ec80291cde1bf4040806300ba13e40324081813201b6787812718a9018e0148e6f01ca08142ec8009023605ec01bc20b0ce203cc23091f9035100a6042800b079a002408d817b0b4a02ca005c0090236002c7378063000e002c7378009031e046c0bd92c30e6e03941028037076e00843698341069e07bc4c4806d019600a415c90ad204901b62ec88130fe638140794037800e39bc004811b031605ec961873701ca081415782c7019617640368037103e205c3fb88531c0a040c04886e101c501b616182bf0132153c1c184a28017002408d800b1ffe0edc06582bf050e019607282050bb2002408d818b02f6001c96187370352061c17091f901e6117c2a792708017002408d8287000e00241da811b02f64b0c39b800b0fe60194065813108be3fb4085406590561fcc70280f321d20ca409481870aea020c354400b81ca0d2406c834f040a019406585d90015019640187bb000e03941a480d9068200240c58737040a00a411683610352047c82b81fb03d207fc91a806c80534b0c16584a8801702cc76b80b88013001c39b80e5040a002400583bb226a0ee415782c706820d5c06585d91eea00dc40d80651cde00a40dd406583de204c031c4fb010900a60fc81ff02920d042e78e7f02fe07bc409400b800e00a400585cf1f81002e003802901020394744873703d60f3400492c300161b2c36786d3077a412c15782c3047a37ec0e7809f04ea27b2005c0070052020407282051d12032c2ec873703d616241e680092586018c0168185040608cc6e980d9055e330c01b81fb1036205c3f6885300161b0c27c871500c9002e005811f0a2a03ca040c1eb2586024c31781bb1d6e21f405a82010b9a412c8b684c9104d018e003873701ca00a474481eb175a16241e680092586081410e80630282412c15983ed0d9a1b440e78321260e02040654141819617641a78633077a07a40c482af006e1c5c40d81ab10064532031c00700523a2406581eb0b120f34004873701ca081473781cf01aa0acc264824b0c66018c15781890e2e073205ac34f075e47ac1794029805214647ba80e5032e001c07280090e6e081405a834f077a407c15780cb0bb2468c01b40b5800e06ec0ff82011d22002496180e520960acc0d086d1075e02d433281a3085202c201bc65319d2091a014ce910da6407c1de82af0d9e1b2c1e680070e6e4b0c072904b005200dc2838fbb0a02027c0a0866d23c1050610280cb032e0abc728409f819608140f48189013e07b465c88050356144201bc6d3000e4b0c82583bd05861b3c0df8093049208746fd8e0303fe0b92014c6d3077a0afc04c856f0a9e21f42514009837e001c9618093011a00540b3800902b600da004d2c3012600540468008802b015405281110439002600382551d12059c4f280290165001e0fb80e5040a00540658007023602cc39c8009077644d41dc82af0da61b343688193014a117c8e48589035a3fbc0f48817017221b442986e3205900a61e680cb02360ef436986cd0da20d3c0c980a508be47241258d0b223a0c8431c81e8802b001c08d82c70776002439c4007800e005401482c707760024094402983ee001c05980e5040a032c0a08009188a00a41498c4501b20eec15791350bb23fbc05c83590215050609480158d421ce2003c73902f600540798009016603941028133000e) (ReplayFast.packedGroup 6 0x1c447788d9b07ea010c012811711c20414776405b811202bc22381370a4204fc0e1813519990116265869c807f01e4044806b208e0cc403c806b01ae1324034843d1c821274129816125be06741f680ab033100ce00390470112031c06880d5088e110c2db8711080a366c47086951b660096022841506c9000600380891b4a11542268bd91b62366c14f8d7b016a191c146829910e6000c69a8dad0002009422480cb1b220c9418e8db31ad62c743058822804b001c6d2845517b202246d88647051a0a6469a844d1b3621cc6d6800101aa03441fb800304260094077829f1af60124396800506da00cc6898735007e054473786ef1efe10bc36993df0a6e06e4795811b076a026a01fc0e9000633345df81c7064a0bf46d940338006084c02d8169199a2efc6528107064a00fc1678db30f3a021a000c00708aa2f64396808901b20db4000816900fa2efa000c00701b20db42578db108aa2f64226829f1af6000c180872d011202bc68980e9000233345df852917060fb40f18cfa800303a425782130602016c0578887194a364401f82e9017a072400080330c5a1e549dd808704d2046411c40d9800e36c422a8bd9089a366c14f8d7b00060c04024872d011211243d0879f1c92032c6c880d91a261cd40748bed0cfe33340e181cb110e0fac6d786f1069e3e5406dca0f04463dfa06cc0af02d2333465285292785032e1fb8301017a03a46898169199a00e465240bd9d1e1e7c257867f05de072466681691a2502d60038db108aa2f6439686491b620a7c6298c5d1af6016c14c8d35051a000c180821315a21e948bd8087086e36cc34a864d016a0c7c3d38d6a816b0db400183010d3a41241598daf1b22075c7274089800e1cb405c80891b4a11542268bd91b62366c7418861053e3174399828d053246b46bd80031a6a188c6d94089800e02d40448bd91d061cd41384089800e02e482380a9016a1cb4057845b1b3636c42db83f901ce030c06984c90e6a1ccc6d9820d1b5e344c04485c30f3224a205cd177000d02d60039177000a02bc486804b016a3694054891f194a155c09040b58166344c025845517b236c4741829f053208dc17d81b28167012c10440b18abe159455040af815e2f640b28ca4815f02bc6898163194902be0038735172633340ac8ca48157490416183b68103034c06180d5097e0202054ce6f23e64dd2051c39d000d027e3998006807700ec0ca40918c8e001a046c67702b9022e78e80fb0749020e396800681033aac01e407fa44213a200ec2450d32116400e403b807602c203ec1dd07d901b6036926512ad01b62c8806c80f72f4422a845b1b1e47cc6c6403b866e113c01d4071828a391497c406d8b1a250a032c643000d018e324800680bb378c22a8bfc80a719ac0568fe480971cd4003c04b000e071201ec03d052d013e71e80290939011e0548f7e8077369c67c856d1b4500de930864324c217f414080a3009e1bc401b86cf0da20e8c3968142806f0e7c93085fd0502028c01b803b009e001437889c90362242468f926d0e5a3b9201dc03727c2498414080a3047e31548098895093e1cb41334037806e49842fe828101460d4480986f10da606c41a782f70e6a0b5c06080d5111900de9308281014617f4027839f0e6a1bc436a8eb51efe3c341c7872d2186079c0bc8c550c2e315c6044029845e13a200fcab50b222d6a003c007024900766818def0ada37b200cc02b06aa396c10d93f926f9005e2968826801300ac01785ed0011002e0de86d4801300c41668d1f0cd2131c74f4007800e1cbc00586f7069e1cc400c8ce105860abc889811b27c60f7400480e5040a005c336915f0b1200a400e8093006e3efa00ec0e5040a001c397800900161bdc1a791130236338415780190e62005c336915f0b1200a416193e3003e007401bceb52049007e00593e3000e0f7467082c31f7e444c0c78c550016001c1a791130032338415780170cda457c398811b1cbe0394102872f001216240148e6f0e76132415f93e307ba0bec789838d06fa0e6c0348bfa8033001c0058ce105860afc1579113031e0d3c37b93e307ba0024326872f01ca0264398836701ba049c80a80370319002e003800b0032026438d801f00f6063c1d983b100d9007e7ba8019800e002c39080070e62001c004800501b21cbc0728019003e046c05280bb00aa044403f91c50439007e10280f308c204a4099810b09f2105c40e87e110061fb45e1835f0a29006607282050012001406c8e6f043e00ec099858b0109002e91b80e5040a0024003872f00160abc15f801f05d60bb43988037008e00642c4806300a600a408d4053800e002c00f9237055e0afc17682eb006e011c00c858901ca0814004800501b20174029803a80c716240048007000a036407282051cde00ec08d805d823a0852023c00b055e0afc00f82eb05da00dc003872f0e620394004864d000a036436686f30dea0ee40f4811b002e0a6c023401980160abc15f801f05d60bb401b800700321caa01bc0070e5e0ca491b80e5040a00242ec808b03ca00dc395866d0ca6206409488290d4d00de0e080fd0849007e00582c3057e48dc004864d000e007c04c8e9b006e018c37a807100ba16bc032908080e3026416192371f8249ac1da81271f7d01967a780bd093e00b407040639d36)))) (q (q (ReplayFast.packedGroup 6 0x1144688400f801e00bc03180c300ca110a007c01b001203ec007807d0031003e004802f001e014a00dc01b000e0f34017802701e9019e0178027003601c2015c5450a962a8200cc0191b8611346de401988ae11446dc4007801203ec03180cb0002012c00780ef000e030c05f802f0056023403580b9120e09c422184a3033600640a64063801e002407780fb000e030c05f80c1005e00ac013801b0106018c046806b01ba0a2414a890723ee375c2218e4d24fe012c13884a30d361d340cd80df108605346e64063801e002407d80c3005e038c2208dd700a70234483400f8446003c0489208803330c4228899a801f0064061802f001203ec28f8f5f01de127c0708007009602fc737873b088203e401585190d9607040298083048204bc0078221022a44ec031814b01ba0312031c08300e605b4062400f8106147c7af800901de006c01780c301f6127c070802700563bb473784410182003a029c0090542006600d80270056030c017800901f6147c7af80ef093e03847768007009602fc737873b088203e406080830a320704120812f0032003e08b800e8033020c94380bf00ce00bc0618441001203bc003802b0442045406c926d02a20bc403585a31826210c47f400980c6014c00c82cd0036009c0158eed00120304041800e80330064029802f004e006c0558005147200bc013801b0156040a00cc01900fb020c8fb4019803239bc017801b004e014c9208007017e00ac05a80a304da3f44951406380c601f200cc07d00c6006202bc02b004e006c77682cd0cc900660478053018600bc0048443005603449f7882701fa020c8fb8097016a028c02582a300ae006471f8e5b02de01fa07ec053005e009c00d80f5815603d40028103147103d6017801b11e90346048807c817b02349f7408f8202030c0178009088601f414e8ada80fb002404f802f10b201f49278e6f0232075203ec07d004e00ac089407d801200bc42c808300a6030c05f93ef1ebe39bc0ea804b020203d424a85bb007a090406e802f0036009c92080bf018200ac8258e6726fa0b34169405380fa02f400380bf00a601cc0474053801201f404180c3017a0754002802f10b24a1c2218007017e00ac013814b01a23d7c27180e900a503460418053005e009c00d80b51f1e08641c940bd805e01f400488591cde19dc12193ee80fb01f400d802f004e3e3c05a80a304da020c1b1407d817e001c048806300fa39bc047802b02a203041f280c3005e0024221804b04461ff439d8083015a01b42d180bd0065023e03c817680fb030c0178009088600ac9f7882700ae030c01780090886209c07a80bf01820f9427380070056066c0d3808312d9002603280270056006c475809f0136030c05f80c1005e020c068804b0012258c11286d5044e38fc8e1863524fe0d2c9208f8d0c0201f4737869b011e14e40dc817309d203c60c08110811f02fc03c81488013020c04f80c3018200bc00480f1011e05ac75784410a5e1a6c13b82e3250d023e04180bf0136023c369800901e2412c013802b003623ac003826f0c6a14bc0b887fd033d023e061802f011d03c606180bf005e07840474009818600bc004808f8882045a004c0070376043405f802b0332012c013801b01e2002404781c081e3057c01140df81be155c92e405d80ba02f622e845117e902862c5859115ad001e04180ff01ee00bc061811b1cde1104413801b022e0754048842d00c603f407891ad019602f424f811d04da028400382a2823b03dc07e80c3023a37e449e411d805e00ac00d8d1f01c2088a08dc0f101fe03dc07e80c3018200bc0158027003602349f78827088639342208065013e09bc93f8083054e1a6c2518c550436180c9cc93e880af023402b804b09e23cbc07a81c0811b0244121808c80af015c08cc04b09d1015e25d84dd01064fbc00d8057261a0b6a08bc09b00ca20da089c09103f9015e0a18056802f209c28b84c90da6005c33c411187ce04446de925d0aae0552088c3e7021e116c5f2410fa4ba10546034037821610542088a92800f00dc003410593c6001a081ce73000d01ce039800681e707c400340e9834a001a06fc0df000d039e60b800680c3018400340e582ae001a071c951000d0376930800681b346cc00340d7a0b2001a068ce31000d032e3848006818f1c1c00340bd8e0a001a05ac6f1000d02be377800681371bb400340898e16001a043c377169501f61fc8f4b1cc246ea03cc3a7000d01de50089fd0eda27ea038c91d041d016e22a8dc2808b247403b40438a9627e45698acd15ae292c56787970dc619cc1a185d70a462042019c947156a4e444a54001800e45dc0038089000202a4823803317b2116c6cd8db10b6e47cc06984c90dde094c0ce803f0a1204ec0898070807f001c9be929f093e1c442144033800e000439680890086000c02d8d35007e0db40198447088a034c159802d02a22efa019c0070002411c054872d01121ccc03580690e2200cc77880451b3636cc012866304ba3bb409d818280b70a646d84043800e0a344a8807303a100fe003800101521cb4044873300d601a401980451b660c3c8bd87a11c92016c0698043088a47cc0168d9b1b62191c14f80251af600fc3d28c5c8087001c01980451b660c3c8bd87a11c92016c06980c9042601648238dad0112) (ReplayFast.packedGroup 6 0x11448f99160801b002c02580b9000a03a406493e500a1002e01380b909a2002473786ff01ca002c20693ef0852003402884510186007c0268ef10035007e05c84d1004e1bfc00480e5001639bc9f78429001a01440618451081a127c823801b88ba015a006c0491d06269a005c00901ca027c02584d1000a008c741902909460642004c0270172027c04180090042035400f800d0096492c00d802500563c8c00584d108a2117401f400b804e002400f809f0042003402580b90106035400d802500564fbc79191b9249602d406480011c5a130425d8035006e00ec1a781091d6a17bc58d800a8077009c004801f001a02d404f8021009646e404180d50036009401580011c5a130425d8035006e126c79180d3033206fa01bc29701761b3c3698663008d00d601080d501060024006804b003600149258b1b13c2152c12b402ba372030c011825b000238b425d84bd074a025488b803a804b020c004802101aa0034025801b003e009c04f84e908520004011c4570461006e05a828d172600d2006c0210172027c041801b081a003434a89370055003600d840d0042012c8dc80830566007c01380b9013e00dc25d84bd09d24c3400680250046043c2268dc8801b13a425d930d0186198c44a8229074a17b400640378036115c000402b803e006c01380368037012c04180210566007c04f802b003600e40008e2d098212f46d08d9715ae23442ab8b930a7e2c5201cc4511b2e132c2648d9d1b42170456b401b803e012c01580212496020c159802701723c8c01c80530002006c228845d1de201a401f40538042035405c8027003e4fbc13c80030096020c15984c1097a4c740538ab5172603cc48340398042035405c80270012007c9f782790006012c791802b013e020c15980d30072000471684c1097612f40298151015e3f1c8a286d30cc6076c02d8ad70aae0d945968b3704d22a8a02dc00500ee02741af8ca680a7020c01380090042032400f82b30096492c8dc809f000238b426084bd02ea10a49f78b9300d2241c1a2853f07fe014c1e740398042009c004801f1e46492c05c84d108a2117401f8299172601a44838ef107e2332c65180391a6500fe0698bd523e6130c2648253007e0cda02bcd9710c22f5200fc01f0042027c02b804b2372146428f805b0d9e032426084bb09d2198c095828f093609b462b85030a0225940114057804201c402b81750096492a02bc08300420acc00f8009017202a473780c9004e0a7c14c81f50a3e3d7c02591b900ce3a6c3498c5700363bdc000401f80ae002400f845d08ae02e40548021094a030c0418d9717aa218414f828d02a605a465185191af2000c4168ccb020e03b418082b305a2074c6c740578012007c22e80b901520084041836d056601c46658bd5051a4d8a00fc0210002020425d84c1013e38b405c80a91cde034c06480831b4e36ac6d1856d19f2012c27480a1003e49f428c851f051e021c02b867300d501c6737859880d719bc5a44021813e01c4000804b0012114405c8051051a000c010816902a6027c041806b1eaa1dfc039801b1ad2332c6968ca280e7027c04180b90d2a111c894840100fa060c11d406b8012114422b80b900a20a340018299053e00840b4806901ee01cc0a98027010601ec03580a91de2110c6508d8d199234c41f8803880d7006c186806a80fb02e42238443015e39fc7dd406b8036332c6d58ca31af20dbc0e984ad00d501ee1f38f6f1232080c17a8d1f004501ce00480b9013e020c002804b1e5e000402880f717260a7c14c828d07124c5c7b78f550cca0bd44f3405188ae11742288bd30b6e2f5201ac38f07120d3c6714021813e00840258f2f000239bc058892509b2155c49d40218042012c3b440218166012c0028021217a03a2010c02101064b1c03980b9088e053c02880f70069014696392451ec625c4148800f10c2147a007c00f00ba02841e7402180e6009c04f8083000a02cc961804b00a2053c0108075a3ee3f0a010c083258600040109169126201d46b883b880eb07649ae83068043019c01082c91eb101ce04f807180963cba01ac083060e02b403d4009813e012c004924b1e5e012c004924b01c602e40ea844701ee21846eb40098112035c041804b01ba02243668009006a038c01380b9013e00147ff83b70d2a37e403884350087010c04240718096038c05c891b156a017e2a58ace806b0f9c8fb82b31ede017c1bc898d0279002604486c901ba012c0418009006a0f9c8fb82b31ede3a5448c403580e2022436680dd01c6009c05c809f019e0edc1dc8df920da076401a82a507c601d201ac3d71391002603880890d921b2c06e80e30096009c05c809f010600144bd8323235a1a5415282ab21b200d44f4806928a200c448485190012131c27840718096492c05c8f6301ba027c713800501121b3434b80f71f8625c41dc899e80d703b417f405b88a20002029c02310ba3efa013c09101c6041404486cd004e014c1dc906d241202e432880e3009602142a58cd11495014e04880e3017217fc025809f01060414115800108a236a2013c09101121b2407380ce803711446c74009817a0022007c00f08ba11445f1400f80b62f92004c8271bae0a84000845708a2365a003c09f001203bc07c800500c6003c02582410532001c0be89e68033)) (q (ReplayFast.packedGroup 5 0x19ac01e806d124a152c01940038012012c04f8e6f0006006c09c800d03a9000614480008013032c0004005818e0002001c065000201e404d804b041242f49258f630012027c0418003229e1464030809301323624020826f26f5000e00480070096000c0058209217a007c9258f63001e28dc106897103be06fc049812d000a004474f847d00aa029401886d30f59004604d804b041242f4003801f1ec6492c00480830006002c0078a3712e206fc049812d013e004413786310d360b147c6401180963d8c92582090012001c0418075003e000c005800f146e25c410681df016e06fc04990bd025a00142188dd7008a027c00893e90cc642ac315928a8023000404d869b05ae4c6431840058136012c1048009012600149258007013e020c017802d002a00449b383f9056e09ca00ac0030136012c10490bd000e00246eb87510802003400e8014801f000405b80050136012c85e809f01060a5413e824d047e10a46eb800f106600b4200927f05be1a6a007c42901e1002e05b804b04120264858927107f60e340c640098002028c041804b0016006c03a8e6f2496491411182090c52147c28c800926e201842118441008a3a0c77b800e803f012c8228208803701e4000400d80960334104400b8002012c03c80b10216155c49240098a3e14644e081b700c1001e05180008007012c04f81388003002c025809f0172002400084e914ce00340418a3519b6322c042801b021645a4003826d09e2000c2608081014236d402f401b801a1514042400d813e012c01380b9001200042748a6701060014737800d003e006c085401f801a39bc02580b9013e2d642ab8b28801b012c737809f0012009c085800d003e155c569400d8216012c04180208017002400080270172027c041800500160034737804b021613a4128801b003e00862ab8ad6803f39bc085855707562b3200dcae915b210543c48f9314ee4b040848ae2801b02e4042804b00be027c02580850172009c04180050872010a005c04b0106027c57980b915ca00240008a3515a6002c73780a9010a336c21c8a5a8017027c00c8ad28013009c05c809f01060014004800b1cde012c006801b15ae27e45508ad3114a2b345258415078e01ba00dc00b1cde00662ab810a801b2b9426c8ace8017002401380b9013e020c002804b08a2010a004c0b9010602d4025800b0012115c2288d97088e16d406a80d3190600e2004c0dd0172002c00d828d000600340348299053e009c00491f3003211440758059009602d41b680831af234cc18084490f3e1e9462c88731b46129c15d81c90396071c6c78da719960dfc06d401b8046) (q (ReplayFast.packedGroup 3 0x12000c0030002002435b80a8800b00246eb809f0012006c001886100c64f940f940039cde001c00d84930006003400587fd000a020c0258e6f001e01740368222801f39bc041804b141e088a002ce6f000e124c0258005013e38f4007893100222d8400b40118012020c0258e6f007a01b46f7400f80061ff2005c00d000e39bc00d849300060024025937100163dcc33580131249002e737800d001e108c04f804b14ce002c0048005106e3622007c04b013e013c413400d801639bc004804b000a027c274802914ce20dc8b4400b9cde001c00d849300060024041804b013e07542688a3509d2336c9b88859092a) (ReplayFast.packedGroup 1 0x36000c025892500020062001c04b01620006025809f0036000c74180010116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34774 : (runProg 6 (evenMask 217) (s34774,get4 s34774 0) p34774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s34774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R (R Z5349 u32 32) u96 96),Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z6881 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2608 u118 118) u122 122)⟩,⟨⟨Z247,(R (R Z4262 u32 32) u96 96),Z247,Z247⟩,⟨(R u84 Z1000 84),Z5539,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1922,(R Z7046 u74 74),Z1922,Z1922⟩,Z2853⟩,⟨⟨(R u71 Z370 71),Z4744,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5737,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7378,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨Z620,(R (R Z4986 u32 32) u96 96),Z620,Z620⟩,⟨Z1381,Z6715,Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),Z7698,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5387,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z6899 u52 52) u74 74),Z1755,Z1755⟩,Z2651⟩,⟨⟨Z297,(R (R Z4439 u32 32) u96 96),Z297,Z297⟩,⟨(R u84 Z1016 84),(R (R Z5610 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7129 u28 28) u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2878⟩,⟨⟨Z459,(R (R Z4829 u32 32) u96 96),Z459,Z459⟩,⟨(R u71 Z1172 71),Z5773,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z7472 u52 52),Z2189,Z2189⟩,(R u128 Z3247 128)⟩,⟨⟨Z651,Z5208,Z651,Z651⟩,⟨(R u84 Z1434 84),Z6748,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2433,(R Z7747 u28 28),Z2433,Z2433⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5416,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u100 100),Z6941,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u71 Z321 71),Z4551,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,(R (R Z5626 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z7217 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z529,Z4868,Z529,Z529⟩,⟨Z1235,Z5799,Z1235,Z1235⟩,⟨Z2241,Z7538,Z2241,Z2241⟩,Z3323⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5259,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6786,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u44 Z2459 44),Z7775,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z5477,Z935,Z935⟩,⟨Z1879,(R Z7000 u28 28),Z1879,Z1879⟩,Z2764⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1081 30),(R (R Z5642 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2070,Z7275,Z2070,Z2070⟩,(R u57 Z3030 57)⟩,⟨⟨Z557,(R (R Z4924 u32 32) u96 96),Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5851,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2258 44),Z7613,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3380⟩,⟨⟨(R u71 Z742 71),Z5318,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,Z6848,Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R Z7821 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u96 96),Z5366,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1704 65),(R Z6886 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨Z272,(R (R Z4319 u32 32) u96 96),Z272,Z272⟩,⟨(R u84 Z1004 84),Z5586,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R Z7060 u74 74),Z1928,Z1928⟩,Z2863⟩,⟨⟨(R u1 Z392 1),Z4777,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z7416,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3115 128)⟩,⟨⟨Z626,(R (R Z4990 u32 32) u96 96),Z626,Z626⟩,⟨Z1388,Z6726,Z1388,Z1388⟩,⟨Z2401,(R Z7716 u52 52),Z2401,Z2401⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5391,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),Z6920,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2657⟩,⟨⟨(R u7 Z305 7),(R (R Z4447 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1020 84),(R (R Z5614 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1984 7),(R (R Z7136 u28 28) u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z493,(R (R Z4835 u32 32) u96 96),Z493,Z493⟩,⟨Z1182,Z5780,Z1182,Z1182⟩,⟨(R u44 Z2198 44),Z7494,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3257⟩,⟨⟨(R u30 Z655 30),(R (R Z5236 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1443 u96 96),Z6757,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2440,(R (R Z7752 u28 28) u52 52),Z2440,Z2440⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,(R (R Z5435 u32 32) u96 96),Z899,Z899⟩,⟨Z1817,(R Z6972 u28 28),Z1817,Z1817⟩,(R u84 Z2710 84)⟩,⟨⟨(R u71 Z326 71),Z4587,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1060,(R (R Z5630 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z7249 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z540,Z4874,Z540,Z540⟩,⟨(R u121 Z1268 121),Z5813,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2246 44),Z7581,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3335⟩,⟨⟨(R u7 Z713 7),Z5275,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6808 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7781,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4058,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z943,Z5508,Z943,Z943⟩,⟨Z1897,Z7016,Z1897,Z1897⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4665,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1090 30),(R (R Z5646 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2077 u100 100),Z7298,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3034 57)⟩,⟨⟨Z577,Z4945,Z577,Z577⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5856,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7645 u28 28),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z5330,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u96 96),Z6855,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2548 121),(R Z7832 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5376,Z811,Z811⟩,⟨(R u36 Z1723 36),(R Z6890 u74 74),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2640⟩,⟨⟨Z289,(R (R Z4427 u32 32) u96 96),Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R Z5601 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7073 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2868⟩,⟨⟨(R u65 Z428 65),Z4790,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z7446 u28 28),Z2136,Z2136⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨Z1392,(R Z6735 u74 74),Z1392,Z1392⟩,⟨Z2413,(R Z7736 u28 28),Z2413,Z2413⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z5400,Z882,Z882⟩,⟨Z1763,Z6925,Z1763,Z1763⟩,Z2661⟩,⟨⟨(R u7 Z312 7),(R (R Z4459 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1030,(R (R Z5618 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z7153 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2911⟩,⟨⟨Z515,Z4852,Z515,Z515⟩,⟨(R (R Z1207 u20 20) u32 32),Z5784,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2233,(R Z7523 u28 28),Z2233,Z2233⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z663,(R (R Z5240 u32 32) u96 96),Z663,Z663⟩,⟨Z1485,(R Z6762 u52 52),Z1485,Z1485⟩,⟨Z2446,(R (R Z7761 u28 28) u52 52),Z2446,Z2446⟩,Z3545⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3883,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z904 84),(R (R Z5439 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6981,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z330 71),Z4610,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1072,(R (R Z5634 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2030,(R (R Z7255 u28 28) u52 52),Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨Z545,Z4885,Z545,Z545⟩,⟨(R u121 Z1276 121),Z5821,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7591 u28 28),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3353⟩,⟨⟨(R u7 Z720 7),Z5281,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R Z6839 u28 28),Z1571,Z1571⟩,⟨(R u128 Z2500 128),(R Z7796 u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5513 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1902,Z7022,Z1902,Z1902⟩,Z2827⟩,⟨⟨(R u71 Z362 71),Z4716,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R (R Z5650 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z7313,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4972,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1364 u28 28),Z5864,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7658 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R Z779 u32 32),(R (R Z5341 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,⟨Z2560,(R Z7852 u52 52),Z2560,Z2560⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5381,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1737,(R Z6894 u74 74),Z1737,Z1737⟩,Z2645⟩,⟨⟨Z293,(R (R Z4432 u32 32) u96 96),Z293,Z293⟩,⟨(R u84 Z1012 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1957,(R Z7079 u74 74),Z1957,Z1957⟩,Z2874⟩,⟨⟨Z446,Z4804,Z446,Z446⟩,⟨(R u71 Z1165 71),Z5766,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),Z7461,(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122)⟩,(R u128 Z3242 128)⟩,⟨⟨Z644,Z5039,Z644,Z644⟩,⟨Z1424,(R Z6743 u74 74),Z1424,Z1424⟩,⟨Z2428,(R Z7742 u28 28),Z2428,Z2428⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z5410,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1773 36),(R Z6936 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2665⟩,⟨⟨(R u7 Z317 7),Z4523,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z5622 u32 32) u96 96),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z7192 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 Z2921 128)⟩,⟨⟨Z522,Z4864,Z522,Z522⟩,⟨(R u84 Z1220 84),Z5788,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2237 u108 108),(R Z7530 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5244 u32 32) u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6774,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2451,Z7769,Z2451,Z2451⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z5466,Z908,Z908⟩,⟨(R u36 Z1831 36),(R Z6994 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2745 u61 61)⟩,⟨⟨Z334,Z4623,Z334,Z334⟩,⟨Z1076,(R (R Z5638 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u36 Z2047 36),Z7265,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u44 Z550 44),Z4892,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1282,Z5844,Z1282,Z1282⟩,⟨(R u44 Z2254 44),(R Z7596 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3373⟩,⟨⟨(R u71 Z733 71),Z5301,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z6843 u28 28),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z7803,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4202 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R (R Z5517 u32 32) u96 96),Z969,Z969⟩,⟨Z1914,(R Z7036 u52 52),Z1914,Z1914⟩,Z2847⟩,⟨⟨(R u71 Z366 71),Z4732,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5718,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z7355 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R (R Z4982 u32 32) u96 96),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1373,Z5869,Z1373,Z1373⟩,⟨Z2334,(R Z7690 u28 28),Z2334,Z2334⟩,Z3424⟩,⟨⟨Z788,(R (R Z5345 u32 32) u96 96),Z788,Z788⟩,⟨(R u65 Z1689 65),Z6869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,(R (R Z5350 u32 32) u96 96),Z802,Z802⟩,⟨(R u65 Z1700 65),(R Z6883 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2610 u122 122)⟩,⟨⟨Z268,(R (R Z4263 u32 32) u96 96),Z268,Z268⟩,⟨(R u84 Z1001 84),Z5544,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1923,(R (R Z7051 u52 52) u74 74),Z1923,Z1923⟩,Z2854⟩,⟨⟨Z386,(R (R Z4771 u32 32) u96 96),Z386,Z386⟩,⟨(R u7 Z1137 7),Z5739,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z7390 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4987 u32 32) u96 96),Z621,Z621⟩,⟨Z1384,Z6716,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7703 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z6900 u74 74),Z1756,Z1756⟩,Z2652⟩,⟨⟨Z298,(R (R Z4440 u32 32) u96 96),Z298,Z298⟩,⟨(R u84 Z1017 84),(R (R Z5611 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7130 u28 28) u74 74),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2888⟩,⟨⟨Z461,(R (R Z4830 u32 32) u96 96),Z461,Z461⟩,⟨(R u71 Z1174 71),Z5775,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2190 44),(R Z7481 u52 52),(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3254⟩,⟨⟨Z652,(R (R Z5209 u32 32) u96 96),Z652,Z652⟩,⟨(R u84 Z1435 84),Z6749,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2434,(R Z7748 u28 28),Z2434,Z2434⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z5432 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R Z6961 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R (R Z5627 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z7220,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z532,Z4869,Z532,Z532⟩,⟨(R u57 Z1239 57),Z5800,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2243 44),Z7547,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3325⟩,⟨⟨Z705,Z5265,Z705,Z705⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6788,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u44 Z2461 44),Z7777,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z5479,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z7001,Z1893,Z1893⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4659,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R Z5643 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2071,(R Z7276 u52 52),Z2071,Z2071⟩,(R u57 Z3031 57)⟩,⟨⟨(R u44 Z559 44),Z4927,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1316,Z5852,Z1316,Z1316⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7616 u52 52),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z5320,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z6849,Z1598,Z1598⟩,⟨(R u121 Z2542 121),Z7824,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),Z5370,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1706,(R Z6887 u74 74),Z1706,Z1706⟩,Z2632⟩,⟨⟨Z286,(R (R Z4371 u32 32) u96 96),Z286,Z286⟩,⟨(R u84 Z1005 84),(R (R Z5598 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1931,(R Z7061 u74 74),Z1931,Z1931⟩,Z2864⟩,⟨⟨(R u1 Z398 1),Z4782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5752,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7427,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z628,Z5005,Z628,Z628⟩,⟨Z1389,(R Z6731 u74 74),Z1389,Z1389⟩,⟨Z2402,(R Z7732 u52 52),Z2402,Z2402⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5394,Z859,Z859⟩,⟨(R Z1760 u100 100),(R Z6922 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658⟩,⟨⟨(R u7 Z306 7),(R (R Z4448 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1021 84),(R (R Z5615 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1986 7),(R Z7137 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z499,(R (R Z4836 u32 32) u96 96),Z499,Z499⟩,⟨Z1198,Z5781,Z1198,Z1198⟩,⟨Z2207,Z7505,Z2207,Z2207⟩,(R Z3263 u125 125)⟩,⟨⟨Z657,(R (R Z5237 u32 32) u96 96),Z657,Z657⟩,⟨Z1447,Z6758,Z1447,Z1447⟩,⟨Z2441,(R Z7753 u28 28),Z2441,Z2441⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R (R Z5436 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1819 36),Z6973,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2713 u100 100)⟩,⟨⟨(R u71 Z327 71),Z4590,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,(R (R Z5631 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z7250 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z541,Z4875,Z541,Z541⟩,⟨(R u121 Z1270 121),Z5815,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7588 u28 28),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3339⟩,⟨⟨(R u7 Z714 7),Z5276,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6811,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u128 Z2488 128),(R Z7785 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4068,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),(R (R Z5510 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1898,Z7017,Z1898,Z1898⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z343 7),Z4666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R (R Z5647 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z2078 u100 100),Z7299,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3045 121)⟩,⟨⟨Z578,(R (R Z4953 u32 32) u96 96),Z578,Z578⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5857,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2295,(R Z7647 u28 28),Z2295,Z2295⟩,Z3388⟩,⟨⟨(R u71 Z751 71),Z5331,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u96 96),Z6856,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2550 121),Z7834,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5378,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),(R (R Z6891 u28 28) u74 74),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2642⟩,⟨⟨Z290,(R (R Z4429 u32 32) u96 96),Z290,Z290⟩,⟨(R u84 Z1009 84),(R (R Z5602 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7074 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2869⟩,⟨⟨(R u65 Z430 65),Z4792,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2151 44),(R Z7448 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z635,Z5020,Z635,Z635⟩,⟨Z1393,(R (R Z6738 u28 28) u74 74),Z1393,Z1393⟩,⟨Z2423,(R (R Z7739 u28 28) u52 52),Z2423,Z2423⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z5401,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u100 100),Z6926,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2662⟩,⟨⟨(R u7 Z314 7),(R (R Z4463 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R (R Z5619 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z7155 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u128 Z2912 128)⟩,⟨⟨Z517,Z4856,Z517,Z517⟩,⟨(R u84 Z1209 84),Z5785,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2234,(R Z7524 u28 28),Z2234,Z2234⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u30 Z664 30),(R (R Z5241 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1487,Z6764,Z1487,Z1487⟩,⟨Z2448,(R Z7762 u28 28),Z2448,Z2448⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u84 Z905 84),(R (R Z5440 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1825 36),(R Z6982 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4614,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1073,(R (R Z5635 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u36 Z2041 36),Z7258,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2963 121)⟩,⟨⟨Z546,Z4886,Z546,Z546⟩,⟨(R u121 Z1277 121),Z5836,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7592 u28 28),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3355⟩,⟨⟨(R u7 Z722 7),Z5284,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R Z6840 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7798,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5514 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1903,Z7024,Z1903,Z1903⟩,Z2830⟩,⟨⟨(R u71 Z363 71),Z4719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),(R (R Z5651 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u100 100),(R Z7322 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4974,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1369,Z5865,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),Z7659,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z780,(R (R Z5342 u32 32) u96 96),Z780,Z780⟩,⟨(R u1 Z1663 1),Z6864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5382,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z6895 u74 74),Z1743,Z1743⟩,Z2646⟩,⟨⟨Z294,(R (R Z4434 u32 32) u96 96),Z294,Z294⟩,⟨(R u84 Z1013 84),(R (R Z5607 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1963,(R (R Z7080 u52 52) u74 74),Z1963,Z1963⟩,Z2875⟩,⟨⟨Z452,Z4811,Z452,Z452⟩,⟨(R u71 Z1167 71),Z5768,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z7463,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,(R u128 Z3244 128)⟩,⟨⟨Z646,Z5041,Z646,Z646⟩,⟨(R u84 Z1428 84),(R Z6745 u74 74),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2429,(R Z7743 u28 28),Z2429,Z2429⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z889,Z5412,Z889,Z889⟩,⟨Z1791,Z6937,Z1791,Z1791⟩,Z2693⟩,⟨⟨(R u71 Z318 71),Z4525,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R Z5623 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z7195,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2923⟩,⟨⟨Z523,Z4865,Z523,Z523⟩,⟨(R u84 Z1221 84),Z5790,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2238 u108 108),Z7531,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3317⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5245 u32 32) u96 96),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6777 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2452,Z7770,Z2452,Z2452⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5469,Z909,Z909⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6995 u28 28),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2757⟩,⟨⟨(R u7 Z335 7),Z4635,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R (R Z5639 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2054,Z7267,Z2054,Z2054⟩,(R u57 Z3021 57)⟩,⟨⟨Z551,Z4899,Z551,Z551⟩,⟨Z1288,Z5846,Z1288,Z1288⟩,⟨(R u44 Z2255 44),Z7597,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3375⟩,⟨⟨(R u71 Z736 71),Z5312,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z6845 u28 28),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z7806 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4203 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5518 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,(R Z7038 u74 74),Z1919,Z1919⟩,Z2848⟩,⟨⟨(R u71 Z367 71),(R (R Z4738 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5723,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7357 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z599,(R (R Z4983 u32 32) u96 96),Z599,Z599⟩,⟨Z1375,Z5871,Z1375,Z1375⟩,⟨Z2336,(R Z7692 u28 28),Z2336,Z2336⟩,Z3425⟩,⟨⟨Z791,(R (R Z5346 u32 32) u96 96),Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z6872 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2596,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),(R (R Z5351 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1701 65),(R Z6884 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z269,Z4274,Z269,Z269⟩,⟨(R u84 Z1002 84),Z5549,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R (R Z7058 u28 28) u74 74),Z1924,Z1924⟩,Z2855⟩,⟨⟨Z387,Z4774,Z387,Z387⟩,⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z7404,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3102 128)⟩,⟨⟨Z624,(R (R Z4988 u32 32) u96 96),Z624,Z624⟩,⟨Z1386,(R Z6721 u28 28),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z7704,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5389,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6905,Z1757,Z1757⟩,Z2655⟩,⟨⟨(R u7 Z302 7),(R (R Z4441 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1018 84),(R (R Z5612 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1977,(R (R Z7132 u28 28) u74 74),Z1977,Z1977⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z462,(R (R Z4831 u32 32) u96 96),Z462,Z462⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2194 44),(R Z7486 u52 52),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3255⟩,⟨⟨Z653,Z5218,Z653,Z653⟩,⟨Z1436,(R Z6754 u28 28),Z1436,Z1436⟩,⟨Z2438,(R Z7749 u28 28),Z2438,Z2438⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R (R Z5433 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1815 u100 100),Z6964,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u84 Z2705 84)⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1056,(R (R Z5628 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z7241,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z535,Z4870,Z535,Z535⟩,⟨(R u57 Z1248 57),Z5801,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7568 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3326⟩,⟨⟨(R u7 Z707 7),Z5266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6791 u52 52),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2463,Z7779,Z2463,Z2463⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R Z940 u20 20),Z5492,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z7003,Z1894,Z1894⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4661,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1087 30),(R (R Z5644 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2072,(R Z7292 u52 52),Z2072,Z2072⟩,(R u57 Z3032 57)⟩,⟨⟨(R u44 Z561 44),(R (R Z4939 u32 32) u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5853,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7630 u52 52),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z5326,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),Z6851,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2544 121),(R Z7825 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z5373,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1712,(R Z6888 u74 74),Z1712,Z1712⟩,(R Z2634 u52 52)⟩,⟨⟨Z287,(R (R Z4372 u32 32) u96 96),Z287,Z287⟩,⟨(R u84 Z1006 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1937,(R Z7063 u74 74),Z1937,Z1937⟩,Z2865⟩,⟨⟨(R u65 Z424 65),(R (R Z4786 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5753,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7437,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨Z629,Z5009,Z629,Z629⟩,⟨Z1390,(R Z6732 u74 74),Z1390,Z1390⟩,⟨Z2404,(R Z7733 u28 28),Z2404,Z2404⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5396,Z864,Z864⟩,⟨(R Z1761 u100 100),Z6923,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2659⟩,⟨⟨(R u7 Z308 7),(R (R Z4451 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1022 84),(R (R Z5616 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1987 7),(R (R Z7143 u52 52) u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 Z2909 128)⟩,⟨⟨Z503,(R (R Z4837 u32 32) u96 96),Z503,Z503⟩,⟨(R (R Z1203 u20 20) u32 32),Z5782,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2226,Z7515,Z2226,Z2226⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u30 Z658 30),(R (R Z5238 u32 32) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1461,Z6759,Z1461,Z1461⟩,⟨Z2443,(R Z7754 u28 28),Z2443,Z2443⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R (R Z5437 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6976,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2719⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,(R (R Z5632 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z7252 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z543,Z4876,Z543,Z543⟩,⟨(R u121 Z1271 121),Z5816,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2248 44),(R Z7589 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3351⟩,⟨⟨(R u7 Z716 7),Z5277,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z6822,Z1553,Z1553⟩,⟨Z2489,(R Z7789 u52 52),Z2489,Z2489⟩,Z3644⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4070 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z945 84),(R (R Z5511 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1899,Z7019,Z1899,Z1899⟩,Z2825⟩,⟨⟨(R u7 Z344 7),Z4671,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R (R Z5648 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z2079 u100 100),Z7300,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z580,(R (R Z4966 u32 32) u96 96),Z580,Z580⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2310,(R Z7651 u28 28),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z758,Z5333,Z758,Z758⟩,⟨(R Z1604 u96 96),Z6858,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2551 121),(R Z7835 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),(R Z6892 u74 74),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2643⟩,⟨⟨Z291,(R (R Z4430 u32 32) u96 96),Z291,Z291⟩,⟨(R u84 Z1010 84),(R (R Z5604 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1951,(R Z7075 u74 74),Z1951,Z1951⟩,Z2872⟩,⟨⟨(R u65 Z431 65),(R (R Z4800 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5760,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7454,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z637,Z5022,Z637,Z637⟩,⟨(R u84 Z1422 84),(R Z6740 u74 74),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2426,(R Z7740 u28 28),Z2426,Z2426⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z886 u20 20),Z5402,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1765,Z6927,Z1765,Z1765⟩,Z2663⟩,⟨⟨(R u7 Z315 7),(R (R Z4464 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5620 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z7156 u52 52) u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 Z2913 128)⟩,⟨⟨Z518,Z4859,Z518,Z518⟩,⟨Z1212,Z5786,Z1212,Z1212⟩,⟨Z2235,(R Z7526 u28 28),Z2235,Z2235⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u30 Z669 30),(R (R Z5242 u32 32) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1490,(R Z6769 u28 28),Z1490,Z1490⟩,⟨Z2449,(R Z7767 u28 28),Z2449,Z2449⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5441 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6985,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z332 71),Z4619,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1074,(R (R Z5636 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u36 Z2042 36),Z7262,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z547,Z4887,Z547,Z547⟩,⟨(R u121 Z1279 121),Z5837,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2252 44),(R Z7594 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3357⟩,⟨⟨(R u7 Z723 7),Z5293,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u32 32),(R Z6841 u28 28),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2507,Z7800,Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4086,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5515 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1905,Z7026,Z1905,Z1905⟩,Z2836⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5652 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,Z7346,Z2083,Z2083⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z4980 u32 32) u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1370,Z5866,Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),Z7668,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3418⟩,⟨⟨(R Z783 u32 32),(R (R Z5343 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1666 1),Z6866,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6896 u74 74),Z1744,Z1744⟩,Z2647⟩,⟨⟨Z295,(R (R Z4435 u32 32) u96 96),Z295,Z295⟩,⟨(R u84 Z1014 84),(R (R Z5608 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7097 u28 28) u74 74),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2876⟩,⟨⟨Z453,(R (R Z4813 u32 32) u96 96),Z453,Z453⟩,⟨(R u71 Z1169 71),Z5770,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z7468,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u128 Z3245 128)⟩,⟨⟨Z647,Z5193,Z647,Z647⟩,⟨(R u84 Z1429 84),(R (R Z6746 u52 52) u74 74),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,(R Z7745 u28 28),Z2431,Z2431⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z890 u20 20),Z5413,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1802,Z6938,Z1802,Z1802⟩,Z2694⟩,⟨⟨(R u71 Z319 71),Z4527,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1050,(R (R Z5624 u32 32) u96 96),Z1050,Z1050⟩,⟨(R u71 Z2010 71),(R Z7200 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u128 Z2924 128)⟩,⟨⟨Z525,Z4866,Z525,Z525⟩,⟨Z1224,Z5793,Z1224,Z1224⟩,⟨(R Z2239 u108 108),Z7532,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3319⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5246 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6783 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2453,Z7771,Z2453,Z2453⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z5471,Z910,Z910⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6996 u28 28),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2758⟩,⟨⟨(R u7 Z336 7),Z4647,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1078 30),(R (R Z5640 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2058,Z7272,Z2058,Z2058⟩,(R u57 Z3022 57)⟩,⟨⟨(R u44 Z553 44),Z4901,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u30 Z1293 30),Z5848,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7603 u52 52),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3376⟩,⟨⟨(R u71 Z739 71),Z5313,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,(R (R Z6846 u28 28) u52 52),Z1592,Z1592⟩,⟨(R u121 Z2535 121),(R Z7810 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4204 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5519 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1920,(R (R Z7043 u28 28) u74 74),Z1920,Z1920⟩,Z2851⟩,⟨⟨(R u71 Z368 71),Z4741,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5725,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z7370,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z609,(R (R Z4984 u32 32) u96 96),Z609,Z609⟩,⟨Z1377,Z5872,Z1377,Z1377⟩,⟨Z2339,(R (R Z7695 u28 28) u52 52),Z2339,Z2339⟩,Z3427⟩,⟨⟨Z795,(R (R Z5347 u32 32) u96 96),Z795,Z795⟩,⟨(R u65 Z1694 65),Z6875,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2602,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,Z5365,Z806,Z806⟩,⟨(R u65 Z1703 65),(R Z6885 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u118 118) u122 122)⟩,⟨⟨Z270,Z4286,Z270,Z270⟩,⟨(R u84 Z1003 84),Z5575,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1925,(R Z7059 u74 74),Z1925,Z1925⟩,Z2862⟩,⟨⟨(R u1 Z389 1),Z4775,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5742,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z7413 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3104 128)⟩,⟨⟨Z625,(R (R Z4989 u32 32) u96 96),Z625,Z625⟩,⟨Z1387,Z6724,Z1387,Z1387⟩,⟨(R Z2347 u125 125),Z7713,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5390,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z6910,Z1758,Z1758⟩,Z2656⟩,⟨⟨(R u7 Z304 7),(R (R Z4443 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),(R (R Z5613 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R (R Z7134 u28 28) u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z464,(R (R Z4834 u32 32) u96 96),Z464,Z464⟩,⟨Z1177,Z5779,Z1177,Z1177⟩,⟨(R u44 Z2196 44),(R Z7491 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3256⟩,⟨⟨Z654,(R (R Z5222 u32 32) u96 96),Z654,Z654⟩,⟨(R u84 Z1440 84),Z6756,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2439,(R Z7751 u28 28),Z2439,Z2439⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R (R Z5434 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1816 u100 100),Z6968,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 Z325 71),Z4582,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1058,(R (R Z5629 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z7248 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z538,Z4873,Z538,Z538⟩,⟨(R u121 Z1265 121),Z5810,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2245 44),(R Z7578 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3328⟩,⟨⟨(R u7 Z710 7),Z5270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6799,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u44 Z2472 44),(R Z7780 u52 52),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z5502,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R Z7007 u52 52),Z1895,Z1895⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4663,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R (R Z5645 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2076,(R Z7297 u28 28),Z2076,Z2076⟩,(R u57 Z3033 57)⟩,⟨⟨(R u44 Z564 44),Z4942,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5854,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u44 Z2261 44),Z7636,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3385⟩,⟨⟨(R u71 Z748 71),(R (R Z5327 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u96 96),(R Z6854 u52 52),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2547 121),(R Z7830 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),Z5375,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1714 36),(R Z6889 u74 74),(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R Z2635 u52 52)⟩,⟨⟨Z288,Z4416,Z288,Z288⟩,⟨(R u84 Z1007 84),(R (R Z5600 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7072 u28 28) u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2866⟩,⟨⟨(R u65 Z427 65),Z4789,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5754,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z7444 u28 28),Z2131,Z2131⟩,Z3231⟩,⟨⟨Z631,Z5015,Z631,Z631⟩,⟨Z1391,(R Z6733 u74 74),Z1391,Z1391⟩,⟨Z2407,(R Z7734 u28 28),Z2407,Z2407⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5399,Z873,Z873⟩,⟨(R Z1762 u100 100),Z6924,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2660⟩,⟨⟨(R u7 Z309 7),(R (R Z4455 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R (R Z5617 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z7145 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2910⟩,⟨⟨Z514,Z4849,Z514,Z514⟩,⟨(R Z1205 u20 20),Z5783,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2230,(R Z7522 u28 28),Z2230,Z2230⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u30 Z660 30),(R (R Z5239 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1484,Z6761,Z1484,Z1484⟩,⟨Z2444,(R Z7760 u28 28),Z2444,Z2444⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5438 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1822 36),Z6979,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2735⟩,⟨⟨(R u71 Z329 71),Z4607,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1070,(R (R Z5633 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2024,(R Z7254 u28 28),Z2024,Z2024⟩,(R u121 Z2961 121)⟩,⟨⟨Z544,Z4882,Z544,Z544⟩,⟨(R u121 Z1274 121),Z5820,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2249 44),(R Z7590 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3352⟩,⟨⟨(R u7 Z719 7),Z5278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,Z6832,Z1566,Z1566⟩,⟨(R u128 Z2490 128),Z7790,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3645⟩⟩,⟨⟨⟨Z194,(R (R Z4071 u32 32) u96 96),Z194,Z194⟩,⟨(R u84 Z947 84),(R (R Z5512 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1900,(R Z7020 u52 52),Z1900,Z1900⟩,Z2826⟩,⟨⟨(R u71 Z361 71),Z4691,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R (R Z5649 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2080,Z7302,Z2080,Z2080⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z593 u74 74),Z4969,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1358,Z5861,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7652,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨Z771,Z5338,Z771,Z771⟩,⟨Z1605,(R Z6861 u52 52),Z1605,Z1605⟩,⟨Z2556,(R Z7846 u52 52),Z2556,Z2556⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z6893 u74 74),Z1729,Z1729⟩,Z2644⟩,⟨⟨Z292,(R (R Z4431 u32 32) u96 96),Z292,Z292⟩,⟨(R u84 Z1011 84),(R (R Z5605 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1954,(R Z7077 u74 74),Z1954,Z1954⟩,Z2873⟩,⟨⟨(R Z436 u74 74),Z4803,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1163 71),Z5761,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7459 u52 52),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z641,Z5029,Z641,Z641⟩,⟨Z1423,(R Z6741 u74 74),Z1423,Z1423⟩,⟨Z2427,(R Z7741 u28 28),Z2427,Z2427⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5409,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1771 36),Z6934,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2664⟩,⟨⟨(R u7 Z316 7),(R (R Z4467 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R (R Z5621 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z7172 u52 52) u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914⟩,⟨⟨Z519,Z4861,Z519,Z519⟩,⟨(R u84 Z1215 84),Z5787,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2236 u108 108),(R Z7528 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z680,(R (R Z5243 u32 32) u96 96),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),Z6772,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2450,(R (R Z7768 u28 28) u52 52),Z2450,Z2450⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z5464,Z907,Z907⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6993 u28 28),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z333 71),Z4620,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1075,(R (R Z5637 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2044,(R Z7263 u52 52),Z2044,Z2044⟩,(R u57 Z3019 57)⟩,⟨⟨Z548,Z4888,Z548,Z548⟩,⟨(R u121 Z1280 121),Z5841,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z7595 u28 28) u52 52),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R Z6842 u28 28),Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R Z7801 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z5516 u32 32) u96 96),Z958,Z958⟩,⟨Z1911,Z7035,Z1911,Z1911⟩,Z2839⟩,⟨⟨(R u71 Z365 71),Z4727,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5715,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z7354 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z597 u108 108),(R (R Z4981 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1372,Z5868,Z1372,Z1372⟩,⟨Z2332,(R Z7687 u52 52),Z2332,Z2332⟩,Z3422⟩,⟨⟨Z785,(R (R Z5344 u32 32) u96 96),Z785,Z785⟩,⟨(R u1 Z1672 1),(R Z6867 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5386,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z6898 u74 74),Z1746,Z1746⟩,Z2649⟩,⟨⟨Z296,(R (R Z4436 u32 32) u96 96),Z296,Z296⟩,⟨(R u84 Z1015 84),(R (R Z5609 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7128 u28 28) u74 74),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2877⟩,⟨⟨Z456,(R (R Z4828 u32 32) u96 96),Z456,Z456⟩,⟨(R u71 Z1171 71),Z5772,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),Z7469,(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122)⟩,(R u128 Z3246 128)⟩,⟨⟨Z649,(R (R Z5195 u32 32) u96 96),Z649,Z649⟩,⟨Z1430,(R Z6747 u74 74),Z1430,Z1430⟩,⟨Z2432,(R (R Z7746 u28 28) u52 52),Z2432,Z2432⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5415,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,Z6939,Z1805,Z1805⟩,(R u84 Z2696 84)⟩,⟨⟨(R u71 Z320 71),Z4539,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,(R (R Z5625 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z7208,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2927 u118 118)⟩,⟨⟨Z526,Z4867,Z526,Z526⟩,⟨(R Z1232 u96 96),Z5794,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2240 u108 108),(R Z7537 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3321⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5258,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z6785,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R Z7774 u52 52),Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z5474,Z915,Z915⟩,⟨Z1871,(R (R Z6999 u28 28) u52 52),Z1871,Z1871⟩,Z2761⟩,⟨⟨(R u7 Z337 7),Z4649,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5641 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2059,Z7273,Z2059,Z2059⟩,(R u57 Z3029 57)⟩,⟨⟨(R u44 Z555 44),Z4903,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u30 Z1305 30),Z5850,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7604,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3378⟩,⟨⟨(R u71 Z740 71),(R (R Z5314 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1594,(R Z6847 u28 28),Z1594,Z1594⟩,⟨(R u121 Z2538 121),(R Z7815 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z5520 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1921,(R Z7045 u74 74),Z1921,Z1921⟩,Z2852⟩,⟨⟨(R u71 Z369 71),Z4742,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5736,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z7375 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3069⟩,⟨⟨Z615,(R (R Z4985 u32 32) u96 96),Z615,Z615⟩,⟨Z1379,(R Z6713 u74 74),Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),Z7697,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3428⟩,⟨⟨Z797,(R (R Z5348 u32 32) u96 96),Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z6876 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2607 u118 118) u122 122),Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34774 ok34774)
