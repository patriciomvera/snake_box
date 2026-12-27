import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7453376409769309945894) (lf 90117)) (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008761233574) (lf 9150639019429028773972) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1155211) (lf 92368305389608) (lf 972886378143219782) (lf 1155211)) (node (lf 12819226791) (lf 8412526031313100505116) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174940336) (lf 747672307484622856) (lf 16174940336) (lf 16174940336))) (node (node (lf 12013723795) (lf 1080983766665396314) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 8043744272225569259548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 126450682888256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 666609718046916620) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150539916047970631720) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 1117019159478976584) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277119) (lf 7010510430214329516058) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 3408255) (lf 972870985383084074) (lf 1138823)) (node (lf 96768366002312) (lf 123159932829786) (lf 96768366002312) (lf 96768366002312)) (node (lf 129207314800843) (lf 1053941275965259828) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454227497) (lf 9371972930014716657754) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7527046286980775231620) (lf 98965375221812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849705) (lf 9371765730346996776988) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 10469507100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576115755) (lf 9371954881531346681884) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043093) (lf 1053958868151468096) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277079) (lf 7969786150348663422988) (lf 3277079) (lf 3277079))) (node (node (lf 123156108116112) (lf 119858981978166) (lf 123156108116112) (lf 123156108116112)) (node (lf 97926090784102505085681668) (lf 9371981909726180720680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 9371900864724097204300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 792721502327144480) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 1105992) (lf 8191237178713918963774) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 136355548954736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8486466143189543338036) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 8855491123045232099428) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 1035913683047809052) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 8855473083357955145782) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 855758703373565960) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 102265856147496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482925) (lf 8264916056523206393896) (lf 1482925) (lf 1482925)) (node (lf 122610245066907) (lf 1053967664244621376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 13690830912) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 8264961094718503436332) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 9150611993433217990732) (lf 15369789635) (lf 15369789635)) (node (lf 3244383) (lf 972865487422292000) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 17046757502) (lf 972881980499361854) (lf 1122313)) (node (lf 1433647) (lf 774704902110019612) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 918834384642506806) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 7231799291609604079624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 125353386082376) (lf 14026940557) (lf 14026940557)) (node (lf 4228309043) (lf 8265060165114212745244) (lf 4228309043) (lf 4228309043)) (node (lf 103367511432038939215151126) (lf 8043735281518988918842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114775774) (lf 74774173515784) (lf 17114775774) (lf 17114775774))) (node (node (lf 2214830101) (lf 11543314476) (lf 2214830101) (lf 2214830101)) (node (lf 105015844192430) (lf 1035920280117575720) (lf 105015844192430) (lf 105015844192430)) (node (lf 630813) (lf 1008922871206674504) (lf 630813) (lf 630813)) (node (lf 3309873) (lf 855766396733521942) (lf 3309873) (lf 3309873))) (node (node (lf 100617059377319) (lf 15301640264) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 963864884029227052) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781444) (lf 9371927890719907987540) (lf 15369781444) (lf 15369781444)) (node (lf 3342697) (lf 891817184522125348) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 7010555475006696325162) (lf 155659)) (node (lf 57727112241161) (lf 128657088397396) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 9150620983040286703660) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 9372062998708729348180) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 1080956277062172683) (lf 108859033976902) (lf 1155085)) (node (lf 26941055115281) (lf 6863008536317934354460) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595533) (lf 7896161326730020814902) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 882780298319003656) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421737) (lf 8265123215508996046876) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 981896874993221696) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 6272613637970259607564) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8265123222106065813544) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 1144042956669141064) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473729) (lf 7969849208440028119066) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3539327) (lf 855780693203468336) (lf 1204363)) (node (lf 96768366002312) (lf 125359358771296) (lf 96768366002312) (lf 96768366002312)) (node (lf 8634058124478226456714) (lf 1008905279020531764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528037642313) (lf 8634103170363527299168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647179) (lf 1008905281906409524) (lf 647179) (lf 647179)) (node (lf 132503030800529) (lf 8264979100320919928860) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698586323) (lf 8412697182392592056374) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 7305703361494888349704) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777031044682629126) (lf 117658213859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814563866) (lf 9150611967044938924060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123159866687700) (lf 1008923970718318656) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9372026945722454507560) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 8486484170782192386124) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 7969849211738563002400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 7969885257028256448574) (lf 10000375941)) (node (lf 1417261) (lf 756690503600504860) (lf 1417261) (lf 1417261)) (node (lf 114362968260804) (lf 8634085131775761973300) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772434602) (lf 9372063008604333998182) (lf 15772434602) (lf 15772434602))) (node (node (lf 1140957193) (lf 1035930178205564986) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1144000075715313692) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 9372062982216054931510) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 882780300735184904) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 1144040757645852736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162411) (lf 7010483405318030360596) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 15033172032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 8412553061706957799468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 9150666036628746534988) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 855777391849848868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 85771235688476) (lf 7674737355146901635140) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 8043555121041219354652) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1008906378532094006) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 693629111821877256) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 131950724382792) (lf 11879587985) (lf 11879587985)) (node (lf 4228309015) (lf 8855355975473992138780) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881991) (lf 9150539925943575281722) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204243140798) (lf 666609713080860684) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805813403) (lf 119858310889516) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298414) (lf 1080956277062434856) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701915) (lf 1008923970718318664) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 747680008495218710) (lf 3473717) (lf 3473717))) (node (node (lf 127005875364007) (lf 16643981384) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 8043699245025388494892) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 8855446078252865290324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 972886377069330468) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 792727000287936554) (lf 548883)) (node (lf 2751766537) (lf 119861129461846) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385855918090) (lf 837768491032854580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642343) (lf 9150593984532266614870) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479126669) (lf 94567328645164) (lf 972891875701358672) (lf 112710479126669)) (node (lf 62126769446953) (lf 7822239228152575868956) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 8486457137089800208438) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 6272640657369000624136) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 1080992562758418538) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623145) (lf 8855419025868775440412) (lf 8120623145) (lf 8120623145)) (node (lf 53332287348809) (lf 1053954470104891456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 972854491231846412) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796176) (lf 136351522422836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8855446054063609479208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479630) (lf 7896161338824648720460) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162439) (lf 747685501624156192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 12080701492) (lf 7969885249331675054128) (lf 1597587)) (node (lf 58826892337187) (lf 136354475212896) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 8043699249423435006004) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820840) (lf 9150621011627589025888) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 9371783744745506291740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 8855446061760190873654) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 792708308187611144) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824091) (lf 9150620974244193681436) (lf 12550824091) (lf 12550824091)) (node (lf 136354476007636) (lf 1026940568519524416) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277089) (lf 855760901994168332) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 12482773050) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8043591158634331406380) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 9371927886321861476428) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293521) (lf 7674728328156437577760) (lf 3293521) (lf 3293521)))) (node (node (node (lf 73735) (lf 15033524320) (lf 909831585313407038) (lf 73735)) (node (lf 26941055082509) (lf 8264898035527627112476) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968211596) (lf 9150620987438333214772) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574827) (lf 5460866824533992112136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 112159514787904) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 981870486714122268) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 1008908577555349562) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712122584) (lf 891787499989942280) (lf 16712122584) (lf 16712122584))) (node (node (lf 981886983818403978) (lf 125355600674856) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 69823350956087) (lf 7822257249148155150376) (lf 69823350956087) (lf 69823350956087)) (node (lf 745557) (lf 1144050653250650176) (lf 745557) (lf 745557)) (node (lf 3309867) (lf 855765300040679444) (lf 3309867) (lf 3309867))) (node (node (lf 56628540153895) (lf 16107044928) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 954857684640202796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 8486466160781729382484) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 855780690384781348) (lf 3457381) (lf 3457381)))) (node (node (node (lf 756683911430455428) (lf 1008892087766876188) (lf 936856481612562500) (lf 756683911430455428)) (node (lf 4228243495) (lf 9371720694350722990108) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1116992771199598646) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 6125039683181291503624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8043735265026314502172) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 8412724206189379584058) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 7010429357724455305228) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 131952938975276) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 8265060171711282511912) (lf 4362477601) (lf 4362477601)) (node (lf 69825364418639) (lf 1053965465221333064) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277113) (lf 7969849206241004863510) (lf 3277113) (lf 3277113))) (node (node (lf 8486322024707362447494) (lf 123158993305676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852101) (lf 9371864818334892130348) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798918) (lf 8855464092651374805076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309935) (lf 7010528451209908797478) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7453376411968333201450) (lf 1138821)) (node (lf 7046832169) (lf 128657222615126) (lf 7046832169) (lf 7046832169)) (node (lf 129206509478091) (lf 954862082686713908) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500754985) (lf 8634085152666482901082) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 6346382602072256233604) (lf 1080958477897957420) (lf 122053173510238) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 8412535038512355262492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 9371900852629469298742) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 135255098540210) (lf 7453232278088559411208) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117110136283269) (lf 1144050654123114616) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705065) (lf 8486511165991677591580) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769429) (lf 981901273039798336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 12214403126) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 8855464068462118993960) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338137) (lf 8486457149184428113996) (lf 6510338137) (lf 6510338137)) (node (lf 3293511) (lf 765699904562872352) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 7305793463174249873470) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 136354743648356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 8486457135990288580660) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 9372026976508780085344) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 963870384875814966) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 963856087936139292) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 8634103147273783115830) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783975) (lf 7674701293364533772296) (lf 17114783975) (lf 17114783975))) (node (node (lf 117659959222406) (lf 139648446742556) (lf 117659959222406) (lf 117659959222406)) (node (lf 855786745484361882) (lf 9150666010240467468316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6107521051) (lf 1035951066443415616) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 936825695286984716) (lf 3227941) (lf 3227941))) (node (node (lf 1017911383730471075) (lf 123157785346106) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1026937276495052932) (lf 819749694476828716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181475939) (lf 8855446073854818779212) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 891800694532128800) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 15704612970) (lf 936853183077679166) (lf 1122439)) (node (lf 1351106279510409228) (lf 9371702679952213475356) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 8264979114614571089974) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 5534689829625983565832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 82209907429036952849055752) (lf 136348502523968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1387137825643986964) (lf 1144000075715379228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1116994970222854202) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 936823496263729160) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236565) (lf 136350717116456) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 9371783751342576058408) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794701) (lf 1035940071326974024) (lf 794701) (lf 794701)) (node (lf 3522861) (lf 81371243282452) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952352403462) (lf 14227767368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 1116987273641459756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603336999258325028) (lf 8486484175180238897236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 999895880608120868) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 7969930297422576746566) (lf 106507)) (node (lf 11879702695) (lf 7527082315773431414812) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1035927976699035702) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974480) (lf 7674566185375712411656) (lf 1974480) (lf 1974480))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 8634031075386093895708) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 112155286896704) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 7674512144379207122956) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9150503887250951602216) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 1080989262411497544) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473723) (lf 8191327228716233981974) (lf 3473723) (lf 3473723))) (node (node (lf 2751782949) (lf 131955086458956) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 8412670155297269645356) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 8855473099850629562452) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 7305766428382346068006) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 909818391576526886) (lf 155653)) (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 8265123224305089069100) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108012517094375590) (lf 9371999948313946046548) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 963862688562855976) (lf 972886378545872966) (lf 1269899)) (node (lf 1450033) (lf 8486313007608072929308) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8412634131997808754742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 765686706262540296) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 8412679153700431380508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 131948912115776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 117659824472116) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9371900844932887904296) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 1144040757645852744) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309887) (lf 6494019610548032061466) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3441023) (lf 93465871188010) (lf 1204359)) (node (lf 11812544678) (lf 126458467762266) (lf 11812544678) (lf 11812544678)) (node (lf 129207314768067) (lf 1080962874132135988) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738633) (lf 9150621008329054142554) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 918833289358835764) (lf 253969) (lf 253969)) (node (lf 97318390276241) (lf 837755296893321244) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167571) (lf 9150548930943806783542) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087519248516) (lf 10469572636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638576050203) (lf 8486529180390187106332) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 1080980466318344256) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293463) (lf 792710507210866700) (lf 3293463) (lf 3293463))) (node (node (lf 15033704592) (lf 123157516910646) (lf 15033704592) (lf 15033704592)) (node (lf 97926681079912863791333380) (lf 9150638995239772962856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 8043744298613848326220) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 792721502729797664) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 1138760) (lf 882809987549134910) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 139654620758136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082829) (lf 9371909858729212428340) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 9150666049822886068324) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 1053928081825726492) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 9371981917422762115126) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590831888008332066826) (lf 11274813480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482909) (lf 8412490009113151242280) (lf 1482909) (lf 1482909)) (node (lf 122610245001371) (lf 1144039658134208576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7010456383720266088468) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 14227767360) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 9371765739143089799212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 9371972922318135263308) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 87968313049120) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 774704907143184412) (lf 999903577860980798) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 774704902646890524) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 954863182198341686) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 7453160220494521352200) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715081) (lf 125353654517832) (lf 10805715081) (lf 10805715081)) (node (lf 3691405351) (lf 8412634117704157593628) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215052822) (lf 8265096210403906191418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114775742) (lf 5534689831825006821388) (lf 17114775742) (lf 17114775742))) (node (node (lf 2214830093) (lf 112161729380396) (lf 2214830093) (lf 2214830093)) (node (lf 139650796044470) (lf 1116985074618204200) (lf 139650796044470) (lf 139650796044470)) (node (lf 12839366270349736509468) (lf 1053958868151468104) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326257) (lf 7305658333195195957270) (lf 3326257) (lf 3326257))) (node (node (lf 127005338443943) (lf 15435874376) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 1035922479140896812) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369781444) (lf 8412724220483030745172) (lf 15369781444) (lf 15369781444)) (node (lf 3359083) (lf 999903577189629988) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 7305703380186586021930) (lf 286731)) (node (lf 3288670245) (lf 131955623329876) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 9150666019036560490540) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755045) (lf 9150566962934502342742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 1116985075893731368) (lf 936859780147445834) (lf 42334217805837)) (node (lf 62125695672361) (lf 819740898383806492) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 8043735279319965663286) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396739890462770) (lf 972852292208590856) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 1053968765970890854) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 8412697168098940895260) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 1008918473160097856) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8412697174696010661928) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579599) (lf 1117024657037197384) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 10470121500) (lf 7305793455477668479024) (lf 1335435)) (node (lf 11812544648) (lf 126458870415456) (lf 11812544648) (lf 11812544648)) (node (lf 8634058123378647646346) (lf 1035926877187407924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 9150612004428334268512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 385055) (lf 1035926879670681652) (lf 385055) (lf 385055)) (node (lf 797232803100295312) (lf 8412553052910864777244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916739) (lf 8412724203990356328502) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 7674638242969750470664) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 119857237147676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414162721943142426) (lf 9371972895929856196636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570708) (lf 1035945568885194816) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 7674701295563557027852) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 9372062974519473537064) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062288) (lf 8634058123372137234508) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178833) (lf 8191210140623480274976) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 15033171975) (lf 8191246185913173721150) (lf 13221601413)) (node (lf 26941055131685) (lf 7527028272577902870556) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 9150593965840568942644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772237994) (lf 9150666053121420951658) (lf 15772237994) (lf 15772237994))) (node (node (lf 3288473613) (lf 1053944576715079738) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 918820090991411228) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 918836583665762362) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264484952) (lf 7453376393276635529224) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 819747495990444072) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 1117021358502264896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179))) (node (node (lf 88255274414891845003001860) (lf 15301640256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 9371783753541599313964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 9372062994310682837068) (lf 15772442819) (lf 15772442819)) (node (lf 3375461) (lf 972870983906312228) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205152083120300038) (lf 918820095219302428) (lf 7969885260326791331908) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1026920777310011446) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 7010456377123196321800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 136348770959432) (lf 14027071633) (lf 14027071633)) (node (lf 3691307031) (lf 9150503880653881835548) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 9371900854828492554298) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 123156845821996) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 1116985074618269736) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 1053959967663112264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178809) (lf 7010528442413815775254) (lf 3178809) (lf 3178809))) (node (node (lf 6715398561535624495238) (lf 116561923440716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745223) (lf 8486421102795223040044) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 9150593983432754987092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162479) (lf 972891874627551268) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 7231979454286396899370) (lf 548899)) (node (lf 7046766629) (lf 123159664394326) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385788735498) (lf 7822257255745224917044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243913) (lf 9371981935014948159574) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552868493) (lf 94567328710700) (lf 114356592115792) (lf 112711552868493)) (node (lf 62125695639569) (lf 7896026204447548293148) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 8634031089679745056822) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1117021359777448042) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510377) (lf 9150566931048665137180) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769431) (lf 1117004865827602496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 76972793561100) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 139650057355316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 9150593959243499175976) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 8043735291414593568844) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211591) (lf 792721498568949792) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 12080021515) (lf 7969930285327948841008) (lf 1597603)) (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448843) (lf 8265060178308352278580) (lf 5436448843) (lf 5436448843)) (node (lf 108807456308923179341512744) (lf 9371981940512506298464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187979) (lf 100064618348598) (lf 1187979) (lf 1187979)) (node (lf 1080961229026295952) (lf 85766739329052) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 9150593966940080570422) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7231979435594699227144) (lf 16712130791) (lf 16712130791))) (node (node (lf 100065692762246) (lf 128653330300956) (lf 100065692762246) (lf 100065692762246)) (node (lf 12550758555) (lf 9371981903129110954012) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 1053962166686400576) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 855760902396821516) (lf 3293473) (lf 3293473))) (node (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839618) (lf 8264952087519248678956) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709555343520) (lf 8412724216084984234060) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342673) (lf 882793495277371424) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 15301959780) (lf 909831585716060222) (lf 188423)) (node (lf 1351106279510458404) (lf 8412471988117571960860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 9372062981116543303732) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 5534653800828964536328) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288604689) (lf 119856096297024) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1008892084880998428) (lf 1482805) (lf 1482805)) (node (lf 118761551593620) (lf 1026922976333267002) (lf 118761551593620) (lf 118761551593620)) (node (lf 2040024) (lf 891787500392595464) (lf 2040024) (lf 2040024))) (node (node (lf 8043618171440365453450) (lf 126455112319016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216705591) (lf 8264979106917989695528) (lf 69823216705591) (lf 69823216705591)) (node (lf 745549) (lf 954875276826345544) (lf 745549) (lf 745549)) (node (lf 3326251) (lf 7674755343157132083220) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 16643981376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 981879282807078956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139018789) (lf 8634040113371674230868) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506533) (lf 882802288551657508) (lf 3506533) (lf 3506533)))) (node (node (node (lf 92368171745412) (lf 1035913685531148316) (lf 972885278631592004) (lf 92368171745412)) (node (lf 7449468967) (lf 6715425576528734748700) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1144014369366474806) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138960) (lf 7010483398720960593928) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812111379) (lf 1080976068271767559) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 8265096193911231774748) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9371972912422530613306) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 10805813389) (lf 136350985551916) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047604256) (lf 8412634124301227360296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105784551419033653416149022) (lf 1117015860944044104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 8191210135125922136086) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707295297670) (lf 125358016593996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 9150611997831264501844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342703) (lf 7453250308979743342630) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 891806191687614506) (lf 1204357)) (node (lf 57727649128457) (lf 131955757547606) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 963869282075672628) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273269289) (lf 9150593986731289870426) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7526974222789667537028) (lf 1116987274916986924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491159056) (lf 8486322014807327686684) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8855446076609906966672) (lf 8265105215404137693238) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023543) (lf 747672311913824264) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 92369446043676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405158271735988264) (lf 8634085118581622439964) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 66526426865737) (lf 1008922871206674496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391))) (node (node (lf 10805805200) (lf 112162400469046) (lf 10805805200) (lf 10805805200)) (node (lf 55531042054213) (lf 9150611973642008690728) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 8634031101774372962380) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7010555469509138186272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 12483387450) (lf 7453367415764194721854) (lf 2483101701)) (node (lf 129204361715875) (lf 131956831289446) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167996941) (lf 9150539922645040398388) (lf 5167996941) (lf 5167996941)) (node (lf 61030076604459) (lf 9372063005305799114848) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 981870486714056732) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8855464076158700388406) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 7969849198544423469064) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 94569274638376) (lf 1269787) (lf 1269787)) (node (lf 1532085) (lf 9372062967922403770396) (lf 1532085) (lf 1532085)) (node (lf 52232909905995) (lf 1053965465221333056) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309861) (lf 8191327223218675843084) (lf 3309861) (lf 3309861))) (node (node (lf 55528357404707) (lf 136351925076026) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172895966150788) (lf 819749695013699628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 9150593979034708475980) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 7969930276531855818784) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 16107266160) (lf 936853183480332350) (lf 1237127)) (node (lf 11611234445) (lf 6641602571436743295004) (lf 11611234445) (lf 11611234445)) (node (lf 7449747535) (lf 8412553067204515938358) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 5682272789415183171592) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 136348770959424) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 7822338307344378200092) (lf 12148170901) (lf 12148170901)) (node (lf 48934106488855) (lf 8486421110491804434490) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 8191327221019652587528) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236557) (lf 139649252048936) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 92363809095720) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794653) (lf 1080976068271767624) (lf 794653) (lf 794653)) (node (lf 3178801) (lf 5903651740395191353366) (lf 3178801) (lf 3178801))) (node (node (lf 96218610196643) (lf 14362001480) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489704943750) (lf 1144008871808335916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 8634058127770183745620) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424615) (lf 96764002959396) (lf 3424615) (lf 3424615)))) (node (node (node (lf 221195) (lf 774711504212951080) (lf 936857581124190278) (lf 221195)) (node (lf 12819243183) (lf 7822230220953321111580) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1080963973643829302) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974448) (lf 7969714090555602108424) (lf 1974448) (lf 1974448))) (node (node (lf 12013707411) (lf 1117010364661170262) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 8855392004271011168284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 116553870278720) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 12080119860) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8043735271623384268840) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 1117018059967332424) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 6272613645666841002010) (lf 3522875) (lf 3522875))) (node (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 8486457131592242069548) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 9150621005030519259220) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457393) (lf 7969849215037097885734) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 972868785957175334) (lf 286725)) (node (lf 2751782921) (lf 125358553464916) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 9150566939844758159404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135255433986214) (lf 9150666041026793046100) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1400971) (lf 981877087072370728) (lf 999907975907491910) (lf 1400971)) (node (lf 62125695688745) (lf 8633886960198017777692) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 8633995060882726027318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 792708304429416456) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1117015862219309152) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8486466129995403804700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 954875276826345536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 119858847760436) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8486466136592473571368) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1080992560946430024) (lf 122610245099727) (lf 122610245099727)) (node (lf 3350935) (lf 792718203792261146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3473791) (lf 7231979457584931782704) (lf 1335431)) (node (lf 96768366002312) (lf 136354072559706) (lf 96768366002312) (lf 96768366002312)) (node (lf 8043708269824413548682) (lf 1116991671687970868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738601) (lf 9371981937213971415130) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385041) (lf 981883684142137396) (lf 385041) (lf 385041)) (node (lf 132503030833321) (lf 7822257242551085383708) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 9371909859828724056118) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 7010555456314998652936) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 8634103132980131954716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930389) (lf 1117009263874179136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 792710507613519884) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9371999924124690235432) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 9150548943038434689100) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 7231979448788838760480) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 882809987951788094) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 6346436651858344083484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8265123228703135580212) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 9150639029324633423974) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 927837190414745734) (lf 102263910039610) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170915) (lf 1080949679992602652) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 9371999931821271629878) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957162926262) (lf 7674728314962298044424) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85232590957989897410068490) (lf 11274879016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 8633850937998068514856) (lf 1417373) (lf 1417373)) (node (lf 122060489244874) (lf 1053968763756265536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309863) (lf 7969687075554907602964) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 14362001472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 837764092986343468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 9150621000632472748108) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 792724797103849508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 810733703893778460) (lf 999903578263633982) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 963870381587300406) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 7969669054559328321544) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 126452897726536) (lf 11879456905) (lf 11879456905)) (node (lf 3691405335) (lf 8486421093999130017820) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748167) (lf 8412670162993851039802) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204243140798) (lf 5682263784414951669772) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044462) (lf 1026913080728682536) (lf 139650796044462) (lf 139650796044462)) (node (lf 1826911) (lf 1144030862041055304) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797))) (node (node (lf 127005875314855) (lf 15704342600) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 1080958476085690412) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876164) (lf 8486511196778003169364) (lf 1876164) (lf 1876164)) (node (lf 3391851) (lf 104460584468516) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 7969786166841337839658) (lf 548875)) (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 7822239241346715402292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 9371927891819419615318) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 1144006673658003496) (lf 972888577166475338) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 819740898920677404) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 8265096208204882935862) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 999873890375467016) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526761) (lf 8486484144393913319452) (lf 4362526761) (lf 4362526761)) (node (lf 48934106603593) (lf 1026932871938015296) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 7969714092754625363980) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 128654940913716) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 9150566937645734903848) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 1144046255204073544) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195205) (lf 8191327230915257237530) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 7674728336952530599984) (lf 1597579)) (node (lf 1400875) (lf 128657893703776) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1080962874132201524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 9371972933313251541088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 647199) (lf 1080962875944468532) (lf 647199) (lf 647199)) (node (lf 1080961229026328744) (lf 8486340029205837201436) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916691) (lf 8486511180285328752694) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7969786148149640167432) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044239291965446) (lf 123155772080156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325099) (lf 8634112140179386712092) (lf 12819325099) (lf 12819325099)) (node (lf 136354006221012) (lf 1144031961552699456) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211553) (lf 7969849200743446724620) (lf 3211553) (lf 3211553))) (node (node (lf 3422904355) (lf 136351656640566) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 810742495758942252) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 8855419052257054507084) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211601) (lf 855771897513099296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 891817186803892286) (lf 13221666949)) (node (lf 26941055131661) (lf 7822176177757792567324) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260748) (lf 9371954894725486215220) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207784521898) (lf 9372063010803357253738) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731785) (lf 1080966174479351866) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 954848888547246108) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 954865381221597242) (lf 118761551708356) (lf 118761551708356)) (node (lf 2040054) (lf 7674737322161552801800) (lf 2040054) (lf 2040054))) (node (node (lf 837755303000948874) (lf 119858042454056) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356244511) (lf 7822239234749645635624) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 1144042956669141056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244331) (lf 7231979442191768993812) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414894044227608580) (lf 15435874368) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486173379) (lf 94562832351276) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442787) (lf 8043744303011894837332) (lf 15772442787) (lf 15772442787)) (node (lf 3391845) (lf 93465468026916) (lf 3391845) (lf 3391845)))) (node (node (node (lf 756683911430455428) (lf 954848892238331932) (lf 891820485338775620) (lf 756683911430455428)) (node (lf 4228243499) (lf 8486276978811053899804) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1035927976698970166) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 8191047997842755108872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9371864809538799108124) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 9371909862027747311674) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 6272559594774731063308) (lf 3252619) (lf 3252619))) (node (node (lf 10537361557) (lf 126455380754476) (lf 10537361557) (lf 10537361557)) (node (lf 4362592289) (lf 1144006672785145896) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701855) (lf 1117010363385823304) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211577) (lf 7305676347593705472022) (lf 3211577) (lf 3211577))) (node (node (lf 8486285992611741450374) (lf 117661435084876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 8633995055385167888428) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 9371954912317672259668) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260783) (lf 118754235842596) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 855777394668585002) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 125358687682646) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455107) (lf 8264979113515059462196) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454243881) (lf 8412724223781565628506) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112710479093893) (lf 1035922481624170540) (lf 999917871512141912) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 8043600157037493141532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670284) (lf 8855392018564662329398) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 1144042957541720170) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705077) (lf 9371927859933582409756) (lf 8120705077) (lf 8120705077)) (node (lf 66526426882121) (lf 1144026463994478656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225564) (lf 102266795671606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55530236715075) (lf 9371954888128416448552) (lf 55530236715075) (lf 55530236715075)) (node (lf 1144036915530088654) (lf 8265096220299510841420) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227975) (lf 87967909838880) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 12080734260) (lf 972874283515314224) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 126459138850916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 8043735278220454035508) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 9150639026026098540640) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 1080961228892078224) (lf 918820090991345692) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 9371954895824997842998) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7305766411889671651336) (lf 16712130775) (lf 16712130775))) (node (node (lf 117657878806662) (lf 131951865233436) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 9150638988642703196188) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087627) (lf 1117012562409111616) (lf 6376087627) (lf 6376087627)) (node (lf 3326241) (lf 7969885229540465754124) (lf 3326241) (lf 3326241))) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 9150395803058917769260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 8486511192379956658252) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7674737335355692335136) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 15436144742) (lf 7969930293024530235454) (lf 319495)) (node (lf 1351106279510458380) (lf 8633832917002489233436) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 7822257256844736544822) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 7010393326728413020168) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 128652189450304) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 1080949679992668188) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 1035930175722225722) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 8191264170624869285896) (lf 2089087) (lf 2089087))) (node (node (lf 981886983751221386) (lf 128654135607336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705583) (lf 8633913988392851816488) (lf 69823216705583) (lf 69823216705583)) (node (lf 745501) (lf 981896874993221704) (lf 745501) (lf 745501)) (node (lf 3375405) (lf 8191327227616722354196) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 17046683712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1008900880973955116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727339076) (lf 9150548947436481200212) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539301) (lf 891809487940616228) (lf 3539301) (lf 3539301)))) (node (node (node (lf 92368641532038) (lf 1053928084040663068) (lf 107759522349124) (lf 92368641532038)) (node (lf 7449600047) (lf 810733699129049116) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 954863182198407222) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138928) (lf 7231844327605877866504) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 8412670146501176623132) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 9371981919621785370682) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 139649520484396) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 8633995053186144632872) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 1144037459110920264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 855766399552307222) (lf 3391803) (lf 3391803))) (node (node (lf 1384489) (lf 126457528238156) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8043735273822407524396) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214755541699262988326) (lf 9371972926716181774420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375473) (lf 7305703377987562766374) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 936842187961401386) (lf 1335429)) (node (lf 7046766601) (lf 136353804124246) (lf 7046766601) (lf 7046766601)) (node (lf 129206375243971) (lf 1008905279020466228) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 9371954915616207143002) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 819754097288069172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 8633895967397272535068) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 8412679167994082541622) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 747672312316477448) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 98966515908636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1405189058732671016) (lf 8855446047466539712540) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 66526963769417) (lf 1026937269984591936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 7010555458514021908492) (lf 3211543) (lf 3211543))) (node (node (lf 123156108116112) (lf 116560447045686) (lf 123156108116112) (lf 123156108116112)) (node (lf 55530236715013) (lf 8855473075661373751336) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332690018337) (lf 8855392030659290234956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424585) (lf 7674638256163890004000) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 1105984) (lf 7674728344649111994430) (lf 4630585349)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 9371900851529957670964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 8855473108646722584676) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1008892084880932892) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 9371972910223507357750) (lf 5973385285) (lf 5973385285)) (node (lf 17114783927) (lf 8191210127429340741640) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532077) (lf 7822194198753371848744) (lf 1532077) (lf 1532077)) (node (lf 52232909840411) (lf 1117015860944044096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 972854492306014220) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839556) (lf 7822239236948668891180) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504023779) (lf 9371954907919625748556) (lf 15504023779) (lf 15504023779)) (node (lf 3277149) (lf 936836690403262496) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1368199) (lf 16644104312) (lf 8191327250706466537534) (lf 1368199)) (node (lf 11879686285) (lf 6715389547731715719196) (lf 11879686285) (lf 11879686285)) (node (lf 5302214727) (lf 8486340043499488362550) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 6124994647185017716744) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 112159514787912) (lf 10805715085) (lf 10805715085)) (node (lf 12148162708) (lf 7896125283639350624284) (lf 12148162708) (lf 12148162708)) (node (lf 52232641372183) (lf 8633995063081749282874) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 972852293282758664) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 954855485616947240) (lf 140200551866551) (lf 140200551866551)) (node (lf 696397) (lf 1144026463994478664) (lf 696397) (lf 696397)) (node (lf 3211569) (lf 7010456384819777716246) (lf 3211569) (lf 3211569))) (node (node (lf 100616656707747) (lf 14630469704) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453701) (lf 918828887084433452) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369781444) (lf 8855419056655101018196) (lf 15369781444) (lf 15369781444)) (node (lf 3457383) (lf 96764405612580) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 819747500486737960) (lf 936857581526843462) (lf 352267)) (node (lf 11745452199) (lf 8043591149838238384156) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 7822338321638029361206) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174940336) (lf 720650714149552136) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161191059) (lf 1144031961552699403) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 9150539909450900865052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 123151745351744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 8191020978444014092300) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 12080185396) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 8265096200508301541416) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195727) (lf 1053968763756265544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162431) (lf 7010483408616565243930) (lf 3162431) (lf 3162431))) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 8634031084182186917932) (lf 57730333810761) (lf 57730333810761)) (node (lf 135255434215622) (lf 9371981933915436531796) (lf 135255434215622) (lf 135255434215622)) (node (lf 3482023) (lf 8191210143922015158310) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 999890383721447462) (lf 548869)) (node (lf 7046766631) (lf 126458065109076) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9150593961442522431532) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 9372026969911710318676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 1080956277062172679) (lf 999907976310145094) (lf 1663115)) (node (lf 35737416605737) (lf 9371756723147742019612) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 9371864823832450269238) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 855758700152127496) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1080989264223535204) (lf 14161240211) (lf 14161240211)) (node (lf 4362526773) (lf 8855401011470265925660) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 963882476215304256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 7969687071156861091852) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 9150548923247225389096) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 1117021358502264904) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375425) (lf 7231979445490303877146) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3506559) (lf 7969849220534656024624) (lf 1597575)) (node (lf 11342758024) (lf 139652607492186) (lf 11342758024) (lf 11342758024)) (node (lf 8634004080183119200394) (lf 1144013269854847028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 57731139051561) (lf 9150666044325327929434) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647185) (lf 1008905281637974068) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 8043618171436002656284) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 8265123229802647207990) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 7231916385199915925512) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632915856606773254) (lf 116558702215196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 8855464061865049227292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570708) (lf 1144030862041055296) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195163) (lf 7231979437793722482700) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9150666016837537234984) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 8412697194487219961932) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260747) (lf 7674701306558673305632) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 14362435670) (lf 7674737351848366751806) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 6641584557038233780252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 8486511179185817124916) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772434634) (lf 9150666050922397696102) (lf 15772434634) (lf 15772434634))) (node (node (lf 1187857) (lf 102263910105146) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1116978477548437532) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 9372026953419035902006) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 112161460944936) (lf 120407060603027) (lf 120407060603027)) (node (lf 102266662387868) (lf 9150359772062875484200) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489244826) (lf 1080990361923141696) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326247) (lf 6272613642368306118676) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044227608610) (lf 14630469696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 7822257251347178405932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007363) (lf 9150639015030982262860) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 91266444738596) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235622940) (lf 104460987465790) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 7822194192156302082076) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 981884780365217846) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 8191029983444245594120) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 128652189450312) (lf 14026940553) (lf 14026940553)) (node (lf 4228309031) (lf 8633995046589074866204) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 8486457139288823463994) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114579134) (lf 5903624713299868942348) (lf 17114579134) (lf 17114579134))) (node (node (lf 88521223397517) (lf 117659287601196) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650796011694) (lf 1035920280117641256) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690034775) (lf 981902372551442504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298467) (lf 16107044936) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 7822338316140471222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8634085149367948017748) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 104460987121700) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 792726999885283370) (lf 286739)) (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 8264961099116549947444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498665) (lf 8486511197877514797142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112709673787525) (lf 94562295316487) (lf 8191327260602071187536) (lf 112709673787525)) (node (lf 62125695672337) (lf 7527091322972686172188) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 8412670160794827784246) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 74773770305544) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 1144040758518464614) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705079) (lf 8634058096983858167836) (lf 8120705079) (lf 8120705079)) (node (lf 66526426882133) (lf 1035940071326974016) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 855760899175383052) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 131953475846196) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 8486511172588747358248) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479638) (lf 1144050653250650184) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227973) (lf 84669778165786) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 12080021511) (lf 7674737344151785357360) (lf 1335443)) (node (lf 58827026571307) (lf 131956428636256) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8855473106447699329120) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647215) (lf 1116991672695062580) (lf 647215) (lf 647215)) (node (lf 8855234388183685070992) (lf 9150422815860589019164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 8634085132875273601078) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 8191147077034557440008) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 125354795368476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325083) (lf 8855473069064303984668) (lf 12819325083) (lf 12819325083)) (node (lf 136354476007638) (lf 1008926169741606976) (lf 136354476007638) (lf 136354476007638)) (node (lf 3244321) (lf 8191210129628363997196) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 7822230229749414133804) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709957996704) (lf 9150566957436944203852) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244369) (lf 7305793446681575456800) (lf 3244369) (lf 3244369)))) (node (node (node (lf 882786900221427845) (lf 15033171979) (lf 891817187206545470) (lf 882786900221427845)) (node (lf 24741897609229) (lf 8043537106642709839900) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 8855473082258443518004) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856929895) (lf 9372063014101892137072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 1116994971498381370) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 963856087936204828) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 963872580610555962) (lf 118761551708308) (lf 118761551708308)) (node (lf 16712122584) (lf 7969885227341442498568) (lf 16712122584) (lf 16712122584))) (node (node (lf 981870491076804746) (lf 123156577386536) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 8264961092519480180776) (lf 69823350956091) (lf 69823350956091)) (node (lf 794715) (lf 1117024657037197376) (lf 794715) (lf 794715)) (node (lf 3260715) (lf 7674701299961603538964) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 15704342592) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 918828887084367916) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 8265105231896812109908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424613) (lf 93465870680100) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 981870490002604060) (lf 7969930296323065118788) (lf 79174032212100)) (node (lf 7449468971) (lf 9150359765465805717532) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1053942375476887606) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 720650709586149384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7896161312436369653788) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 8265123232001670463546) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 6493920523659648335884) (lf 3260675) (lf 3260675))) (node (node (lf 10537361549) (lf 128654404042796) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 7822338313941447966760) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 1144034160575987784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227961) (lf 7305766419586253045782) (lf 3227961) (lf 3227961))) (node (node (lf 8486322021408760414342) (lf 119860458373196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 8486529211176512684116) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 118754638495780) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 855777395071238186) (lf 1106053)) (node (lf 3288670217) (lf 126458199326806) (lf 3288670217) (lf 3288670217)) (node (lf 120410416455883) (lf 98960878862388) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 8486511200076538052698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 1053936880133685292) (lf 118754638626904) (lf 112711552966797)) (node (lf 91882494649641645491191848) (lf 8264961085922410414108) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322190992) (lf 9150539923744552026166) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 1117024658312331376) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606761) (lf 8412724189696705167388) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332425) (lf 963886874261880896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522833) (lf 7453250294686092181516) (lf 3522833) (lf 3522833))) (node (node (lf 10625756967207516225552) (lf 12214337590) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 8486529186987256873000) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 8412670172889455689804) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 747685506053357600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 12214919222) (lf 96764406071344) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 131956697071716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 8265096207105371308084) (lf 5167996997) (lf 5167996997)) (node (lf 108807751488355205487591464) (lf 9150666047623862812768) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1433745) (lf 954863185621057590) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 954848888547180572) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8486529194683838267446) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7453340364479616499720) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 136349911810076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 9371999917527620468764) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 1026943867054456896) (lf 6376087579) (lf 6376087579)) (node (lf 3195173) (lf 7969930265536739541004) (lf 3195173) (lf 3195173))) (node (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878448541828) (lf 6863008545114027376684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 8634085144969901506636) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7969885240535582031904) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 15435874315) (lf 8191291221909447508030) (lf 581639)) (node (lf 1351104630041640972) (lf 9150341751067296202780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 7896044233139708969014) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 7969624018563054534664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 131948912050183) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 1116978477548503068) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721043) (lf 1053944574500143162) (lf 52232775721043) (lf 52232775721043)) (node (lf 69826438225983) (lf 7969930263337716285448) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 9150422822457658785832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794709) (lf 1026932871938015304) (lf 794709) (lf 794709)) (node (lf 3391789) (lf 972858890755178516) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120685952419553286) (lf 13690830920) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 1035922479140831276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603338648727339044) (lf 8265123246295321624660) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359079) (lf 972874282441244708) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138699) (lf 1080949681804935196) (lf 909835983762571334) (lf 1138699)) (node (lf 11879702699) (lf 810733699665920028) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 1008906378532159542) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792259289136) (lf 7305631303900850290696) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 8486457122796149047324) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 100067638165556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 8855355982071061905448) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 1035953265466703944) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 891795196571336726) (lf 3440955) (lf 3440955))) (node (node (lf 26940786663461) (lf 128656551526476) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 8265096202707324796972) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118569510) (lf 8634112170965712289876) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408241) (lf 792724800862027814) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 972870984980430890) (lf 1597573)) (node (lf 97318121824393) (lf 139652339056726) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 1035926877187342388) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227529) (lf 9150612001129799385178) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980976582794) (lf 98965106720820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 8855256896282189807644) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898653840) (lf 8486466144289054965814) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 7010528434717234380808) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248530) (lf 100066027552796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 1035944469373550656) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 7305703363693911605260) (lf 3227927) (lf 3227927))) (node (node (lf 15033704604) (lf 117659958689846) (lf 15033704604) (lf 15033704604)) (node (lf 55531042086981) (lf 9150620980841263448104) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 9150539935839179931724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490121) (lf 7969786161343779700768) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 1138752) (lf 7969876249829001691198) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 136355146301546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 8265105214304626065460) (lf 5436448781) (lf 5436448781)) (node (lf 1630363545429098538) (lf 9150621013826612281444) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 1026906483658850332) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 8634112154473037873206) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 855758702970912776) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 100066832859176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532061) (lf 8043555127638289121320) (lf 1532061) (lf 1532061)) (node (lf 122610245066955) (lf 1144037459110920256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 972854492708667404) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 589888) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 8486529206778466173004) (lf 15772459235) (lf 15772459235)) (node (lf 3211615) (lf 936836690805915680) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 16644137080) (lf 972881980096708670) (lf 1630343)) (node (lf 96768634470540) (lf 6862963500321660567580) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 9150422830154240180278) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834670) (lf 7010438362724686807048) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879456909) (lf 119856096297032) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 9371864826031473524794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884026638398) (lf 972852293685411848) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888187405) (lf 11543248940) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 1026913080728617000) (lf 140200551833775) (lf 140200551833775)) (node (lf 696349) (lf 981901273039798344) (lf 696349) (lf 696349)) (node (lf 3244337) (lf 7010483406417541988374) (lf 3244337) (lf 3244337))) (node (node (lf 127004935774371) (lf 15033172040) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933166964805) (lf 954857684640268332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876194) (lf 9150566961834990714964) (lf 1876194) (lf 1876194)) (node (lf 3309929) (lf 882809985133166628) (lf 3309929) (lf 3309929)))) (node (node (node (lf 614411) (lf 837761898996252712) (lf 8191327255104513048646) (lf 614411)) (node (lf 12819226795) (lf 8264952078723155656732) (lf 12819226795) (lf 12819226795)) (node (lf 62127843385361) (lf 8043699250522946633782) (lf 62127843385361) (lf 62127843385361)) (node (lf 16174940336) (lf 720650714552205320) (lf 16174940336) (lf 16174940336))) (node (node (lf 10403111059) (lf 1008926172627337306) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 9371900838335818137628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 125351037042752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 666609717644263436) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 112162266251316) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8634031081983163662376) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 1080990361923141704) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244351) (lf 7969714100451206758426) (lf 3244351) (lf 3244351))) (node (node (lf 3288670247) (lf 117661971955796) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 9150539918246993887276) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255434215590) (lf 8855491114249139077204) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539313) (lf 855775195645329446) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p31759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2141204243810a090a855c08521550916042824487ab017c1ea413980b604e203ac05900e9026e040809a8133020404c409f8102027a09bc05b026d04d602d8134829f020c0a7414d810605320a9c08302a50f5e02f83d687b3017c1ec43d380be0f4a86cc38721b1433e02390cea13b017484e41918322018a8e3c5cb00691d7607b813380b604ca3a5c75d0e954716011803107a9470e2d2819e87b7017c1ed474584021d128e0c5910b264616257854a8f071f143c14745819e1d1288dc27100aa060c8c28741223546fe1758744a37b09c40c1832322360d6c3a0c74110161dfa3d4c7850f5146ee0418a88980b03940364bd381f200d25d8cbb1180a0c545e951b9808e42c2388c61321d902c638880b0a36f03b48d9c46b01892a26076871f88da0312387ca8906a22a8a385c05101620144385870f102e202c37d871f00c646cc09351b58cde120a8d9c1f505be07aa8d8c7910df546be1bd9190a14f429c0584e2584d6446a6b7ce25078235ba8d6c7930f4720643d151ab810a09dc0624429810e10a28d4c05101621c2c40b86fb00ce00148c442a7854e03128d3c6d70af144f6058913d02511e56058870b0e1e205c40586fb0f2a019400383c2885b021c2164cdb8cb2336a8d2c05d04f203128d1c2ed0e8946863278d88a33f00e4046519b88aa01441bd919aa33b01448cdc3e90789465e8cb80b0a3331eac24151978e1e1bfc03347158e2a02c28cac6d706b5464e0288128a32318ec20950c18b3e4302376c0510dd9463e38580b0a31b02c438588170eb6462e1b8829aa313447c0ea48039036200c345518780a207ec01d8062a30b0c8c1ab518386de0a6a8c0c59f090944ae33482b28e8b01448a187c50e8a074c00780052255450e02887030e46450a853d0a703ad1e063f78780a25b02c489681968ea31f143a8517f80b613ac09a478f90161e3a3cdc7850f351c3638680b0a18302c424290c10e1545f606f82aa8323457c0c8517b8dfe1c1a11ac323046945e613d8364a2ef01f411a517590421dd640d8774a2e709e40f55171a27e1d32408c81310211c4e38980b0a2df1eec3e488268f6b206c3da516d83c20bf28b5c6a70ad61b728b4c04301b643328b3c2bd06a60c9a0b8c0dd02e1207640f881d220d459602280728e7b036c39e4749902e1d228b1c1ab0bde07628b0c80b0e81457e39786ff90161bfa8aec053016244f40974773903e1dca8adc0eb0b52068a8acc74b0eba0a628abd1190531455685287caa24f1a2c89387caa29b01f402a81ab229a08dc39f913b90321d2a853d13b0e8129b602a914c8e7b020402180988de729b454181c316451bae39e87450dd61bcc37d8799214d454e38780b08ddb02c4385870f0dd61bb437d8795214f429c033515190161e528a7c59109f945360d581d4a2970dec26e83caa29300e40649116a28f0114867514580a6033c10b80b10e161c3c37586ed0df61c7c8a1c0630006049a3aec8190eb945060438469018944e689c80b0a27f202c38f513d8e3e44ee405870ea2731c4486e81268ec31bcc3b050a7800e0f120b8c08102e2429a38dc8170e3544de029803b019a445e03180b1222e1bea394c7ef0e511c6638c873ca26b0604093513386e20a52898c8170e7901b602c806c8e4f20643934791902e1e42897c0b10e4e2064386512da22e1caa0a8c08302a11c8639087ef0e8544ae093806322531c6c38cc8170df5043e0c8810f0e5a206438c5127903e200288ec0852239435e04390d6a24b1bcc3a2512385020c02890c8210fcb206c3f2511f8e8a02c43798712a23b09fc121511b8356074a88cc0b10eb6445e40b870aa14f012404c407380b201ca3fdc8250cea1bde37b87fa8df31a7436d90a70d9501c602380708deb207441186f90dea1fd43ed867503fe17ca157c0e5055d445623a844882ab020c0aa511388e61652888c4730b55443e29086cea21b06c40d98698a217024422851098d3e185c36551078d3a1b723b2c81b0ec9441635583c109bd440e35b86cea2031aa436e50ff822e133a83ec655078241f2402c8050d1543f6248867ea1f71ac437150f98d661b3287bc0e905551ede40f87b68ecf204c3b350f5805e00c42e750f384fe08fa878c27d048143be20f8448a1db1b64339849f903a207c3fa4495892a02e424f50eb803600c41da50e989f613cc08450bf870e42fa873c08708de0e1c2164fbba1ce3edc1f38fbaa1cf0ff41f58fb4a1cb439476b83e71d9d43968708ed907d63b32871c2990e7a205c3ad477d902e1df20cec0b9033943861fe83e51da1437e3cb90dd8fde1c8286dc0bd018200d227fc6bf09fe017c23783d4a1b3017c23783d2a1af11c4216406f80b203ac03750d581c6066a869c0fd0971434634686930a01433e07190cd80b201ba865c0f70239432635886cea18f169c236849ca18b1acc36750c381d20ac2860c8170f5542fe043846f08491416282868f09fd42f628084ff0d7e42ea857c087070242ba85dc46b2173017c1bf83d4a16f11ac24e407180b2039c03850b58b4e11b42c850b380b211ac1ea50b180b2039c03750af888211a421250ad88d60f4a855c1af047d42a640787cd90361f32853c80d214b207c40e50a3895612b401a50a1851a19da84fc2bd06960c9284ec1af04fa07ca84dc47b08fa36ea202c3c10809) (ReplayFast.packedGroup 6 0x312966c031256e428c08e4eb1a59a3ac41028ff6a59b08640ff82171d354b2e311861d1afd4b2630886170c1635e240ec81d10194b0602d92c0a4c712bc93150ff8a3e129c87f52c78b72176221ac43508623bca962c67525871bdc40a5237a46e0f0a960c05f0a094afe07580dd1df14af631d9158a577021413f80c4a573192487340f181e203d4772513d80a644f295bc5c7256b1b0434c52b384c60a543a59176a563098c0d4824b046d4abe23285e907894ab606180b903da4aae00e806ca55319bc14d52a781fe04da952c4e9254711cc1ec529188de4a42950c33704fe0d8215ac33721e50ab615a80b705594a7e1198651202d3d961748f64a53b16dc2eb529b8fae1f2a94cc6b70d994a5e2578546824703e40a6411f8246006c08f52958ca21b6a949c4a909994a461c383d4a51f133434786cea51b17541dec7cf0fcd0ece1d9801f07790276070809ca517012c222838107694a2634685dea50f0e6c2ea5285891a1a02941c6b50d9d4a0625484cea4ff107c914527d8952134293dc34f065149e61d584d0a4ef1b0c28352758d860bfa939c6930bbd49c625384cea4df0b0416e526d883e152a935c3ab0bc549a624685b2a4cf16fc3235265883e1512931c1490a8d49862e18034a4bf09fc1b2525d822a134292dc5c30b8200d2320c4a90a890a9e03f807d0c810a7e14f82a6a4b316bc0cc80c4a4af0e4c22452558b7e177a929c2bb0655204640887e6a4a311b424980c4a49f16e4321524d84fe0cdc1b4524b80aa1e648a8912522a6002c0ea47178be61f7438b52498096026a923c429085a0e0422851f981d647e2922c37b07de490e1e291b100cd4906075871ea1bf014c26e880521be04ba91fc26706de0d5a91ec03d019e086c1fd8066a4771714323523984ce0dbc389878306ad48de8d88064a46b03fc09945858b0a48ce2578544a46303fc0a6522f8cd617a4330522d8d761b8a915c2e9024d0b0e08282c3029948a6257857b0a89489e07c8165029948960a68151020e15128acc24b035245628b1c26b03560c8c1769162a44713542bb51c78b9a471a910c4fb0269487e13d82b0a43b1af4370521b87160e2434c52198f360f0a90bc34302391c6638c81d4a42b0814712521388d60f52908c4a7099945c68b88238a2c7458c11c419186da0642907c1a7230e1c640e9520d8d1a1b328f5c4fb23d5482e23983daa4131aec2c086e4a40f16fc2ee5205868a0aaa901c0192199467613581ab00fa01548a9871322c21d448ce520183ea01b28ffc05b018947f6074819aa3f714cc0a251f98b4e06820a0c323030605028fbc27b151147d62e2864ca3e7039486651f189aa04d28f7c0f7026d47b62f383d4a3d704d401883d2a3d346241dc51e783aa004c1e251e586fe0f4a8f1c2df03ad478613285eb0cda19828eec47323b9477e2df864ca3bb13ec1ec515fa2be064a8edc47307a5476627d83d2a3af11ac24b51d586fe13a41e951d380660eda8e8c3ff00d5438e13285eb0cda438c0ea51cf89ba04ba8ccc7c9233147361bf83daa33b074c8ce8238a39713548e4c5e707b546f637f8066a2c7458c3a651b786c646be35d86e0a34f0d1486a515984c6456411b519f82e60262345c7bb0d15467616f831f06c1464e37f806aa323115c3e4518fa252018a8c4c38507061a628c1c0632252036a8c0c6bb0b021b828b1d1611c490c0e09a86c305f90bee17d869106050c76364831ca29b1d3c3c08356a2971bfc031470b80ba1c2a89bc0552311429e02a90a6a1c3011486646eb80ae1baa40fc17b226d13fe27f8500903701548de423580fa08d240cc4592301205e1339182902701fc8c8480b80fe46ba404c467234d201e02b9162900b117c8a5480180be46da3fec17b23251fce22b919c8fe301e48cf47ef84d645323f5c3ff21c1019e028806680c70144031406980a201a2032c05100c901ae028806a828301ec0a041d380aa074a046c079011908de03e8236828701ec0a1414580f605121e3c057078d0f1602b83c4881f01fc20743c380ae0f0a1e5c05707950f2602b83c883b301540ec41d580aa07520ebc05503ad04be029812e8253014c094412b80a604aa096c0530259049e0298126881b01fc206441180fe104211cc07d0471104e03f84128fd3204c40247db90261f6a3cec8130f391f3e40987ce8eaf206c3ab476f90161dba39cc80b0e711f2640b918e8f43205c3f5478b902e1e8206cc78b01b11dee3c5877a8eb31e2c3ac47bb8f921eea3cfc7c90f3d1f8e3fe87e88fbb1ff43ee47d18ffa1f42378c81f0de11f8640f87e28faf207c3eb47858f0a1fca3efc7850fc11f1e3c287c68f671e143d947c58f8a1fc23e1c7c50fbd1cee3e2873a8ac71fbc2b147bd8fde1f0a3b8c7ef0ee11cc63f787308f1b20643c6473790321cda345c8090d151c5e403868a8de3200434545638f7a158a06cc71701b1005637880148ddf1bbc00a4191819a01440c851358646060c13683569c4b015471240db81ea014c89a404381b6010c036517380ba45ca887c6b5221d43c604290f0a1e7021487950ad80be42b285bc0e7216d431e07590c6884b021c21240a18102028204ec081013907ae02e81ea884f021c213442b810e10aa0f9c05d03e507be02e81ee83db01740f641f180ba07c2123c085048d08fe042823e8483)) (q (ReplayFast.packedGroup 6 0x1d161328744a70b039c87051a188ea4682046c03f01194d7613c935ca6f30fbc9bc5383a7064e1299dc18526754b2e30592caa7a309ec967522b830e48aa11ac26d0469206606a8818902f034c40b481388c2204a405c45d101520260c58808900f09bc403480580ae20129e7c6092539026e070809a8fe303243f850ab84fa42aa9e6c38109a14f2e1db84cca79317bc37553c7816e02e41208033084d475623991d4a78b05249cf53c385920bf29e0c5250d9d4efe35086caa62f4c5c3ae53bd8c1e06fc94e53bb84f207c23cac7950002003491b519f81ba467a9dcc7c9001a0f0a9dbc6950c0522d617588b4a76b1a5c180524381c2027a375d2430dd54ece0d381f903a51d4e0d58752a763161c94b4adf8aa22b7a7bfc31512f12b7e2af855d15bd3c3649389230a3624da783cf071e1a3dfa9d7c6ab0d421a9c7244a019402155449353a58c3e4e929d6c6c30d820f5a9d5c61f0c2618a471f51a187d24e3a6c1cd7d2342360a6bec6550ca235f230ac6150c2218ac5b3461596d618546c0537b93d218444f150e5a6f643929c0c9bf062a25f23f5d37b1db21fac76e537ba7024dea9d4c6c309f60c029d3d3a51af618ac5b253a58c5a18a45cd53a38c12187c30e8d80a59335ec9648d76a22713cc8894541820e15029d0c7210259432e02290caa73f12a42a3539d8d3246249cdc5c900694e661bf90aca1e306bc878539784e20b9c853539581c601d2535c0cd00c50e8e02083f30ba60e8a52dc365243a0d82523c5cb083a191a0deca47037a296c0e08a6a837b06f40df8a80948f291452981c3148d48160749205033506460be8190a693007c1c092f905824d229a5c04b01311ce602390cc8e0f17bc9a541c98e0e1ce40e441f7834e07da9c9c5a30a661632783c15f02b23c1a9c8c18909ba04a29c7d38f07ea0fec83d538fa0d21004836538d8bba4d5e34984d09cf317b4101826501a6492c1e5800d00264d5a73bc5310a5e129c2684e759cea39e41ee8e76a6f30f9c9bc515fa2be018a046c25101194e2e119909ea71319542f8538787d60fdc7615385a70a41ac201906ca70b0fe41fd9080a7070f8c1f783ed20e54e061f683e907de42429bfc1ab226d29b61358a6ca6fb0d14158520f83f6483a7d8ced107be3b220fbc1f726ad3ebe7d783e91f614dee9bd83ff080242029bdd079080641ea9bcc3e11d894dde2de85dea6eb1a4c3468502a6e716f42f153718f461cfa302c5b70ba91806302868d0c014dbe773817b1dc549e62539278a6db1a7436c536b883e191a9b0c6b926c146b68d6840ca6d30d3c88352d983024b629b3c1c30bb51ee63e687b8a6cb128c2db868aa487004c0029242a6c71ad43664845908a1b4a84cc11d06860482843c1d90e4204ba430c861210a17ac84348618bda17bc84c4845a53220dc426935f10c2030405f805d00b620f41b383511ffa164c2908844a6c3017c02e8604a6bf1ac436648458aae2112345c6ab0d1644129aec21f00da00740f5535b8e021e5c1f483c3000e019291fc17d247d4d661b581ff05354d5e13291368dd71bac0ea53558d261a5c0dc5353848e0cf4120535189de04d29a7c37707be0f0a9a6c1a7269709cc0ea5349899a04828ded1bd0f5d4d1e0238072a68b436c1ea5343926e248418a891ca68303cc0ae8142a67f1af437145418a82055299ed10d03d54cee29e8144a32b062c13a9194a673060407a812e82cf03740b38098a5f312c43f7c38f0d3102d605a80b30702013401a475384d607622c2c04d076d0a4e0c3812e8513105c2c2423780fe18ec0d58237226e07543f78747051e1e143304237851208dc3a9913b0f0a1c34149866085130a2c14492f90cc14cde1d885e282db05b409153358abe325204bc09708994cce2bf86e0a663491c226532f826a0c12996c05d03da00ac062532b8d721b82994c69f0d954c9e25393258d861a62991c39b264316e42ea531f895e15149488506a63b0e6431185d4a6371a743655319883e113a98bc6c309f94c5632893138b724a3431e53118c9e16ec31e530f809602828fac087010a47d27f8c7cf0ff11c6638c80669ed73fc41758f6aa61b155443c530ba5ea153c4815309920a155c47c53078d721b8a982c1bf0bb54c0e23d8672a603021c04185489ffb3dcc1758ffca507148c94152ffa14a1b6a97ec5610aaa23ba3b4c7d10ed14bee28f9270a5f31f143894f1d849e092c78e4f0f9e1e09347e852f7810e0204246844c9e8f16e42eb4f4184663c260428f411e12056c0ae8f469e133d0404080851dda056478452f5810e020c97852f38b7208cc2048642a5e312a42a552ef90f2155448152ed8072018a975c02902654ba6119832b0c7e1de63f187789ef7187c4754f41810202140418f031ef6057c7a0524588ba4912971c087010612bc2c3854c9e93021c042864a9e1702040418f059e0a4b8c7a4815d1e153c167828f7c9f1312742264f2d9f123ea40ad8f2ca5cf021c0419184a5cb230c46d830711613d0e05e80b309393c167a1815f1e094b8e0ac815b1de13c360ae8f0ca5c309f40d781ec836b06d40db8698a5bf01f41318712813702741a2809aa5bb11741bd83cb235a104a96dc46106f617bc1e552d981ea44f296bc07f08be1f2296ac2710316454a2bbc59b0aed4b4e19b814ca5a31a9436d52cf81d2) (ReplayFast.packedGroup 6 0x261aa57c02714f11616266928107021612a56c30f150e503c5394027a7c6109c0198027003e4f329f1c0b908d24f8aa55c39302161342a54d4a715d6156458f54a78ac2156c6dd54a1a94215642ad8ae2a94b528c68585611579528e2ac855b156952866d98561162d527e360939ca91f523c6de85611641523e2ac855b15d952163f387db0be529e653c8c330ac229fa53cc5590ab629e215cc33d291e0ae419f948515e537666ec85531b31527632c945522424b42a4dc2c90d6e1a626ebcc8b0a9e32325fbcbf50a9e2fda579cdd70a9e15545794dd79bae156c57854998aa6367aa4bc2c906715256a2a860b27b930d62a78c34a9275154890948c9613157c5844b0f8a9e2c3aa48c5510aae3862a47c55f05720cf4a42833f161315442ab8b08a7db520c19e93eca90711a4a415481885a5204923548d8cb21a9436c548b862a342aa28c1e528a1522618a8d2ea90f15442ab8c44a90b513c9f69483891a10a29f6d44f085216bca27842d27da520600f919ea8ff0c3c5e8535d81ca4d72a3ec7c30f3151ee2b586d88573514c15c54798d1e1b92a3bc557152d51ce3eb880ca8e320543ee85f0a8c70cbc37254538dce1b84347832f0a8d22de154868085730ae4a319453116e0cfc55b83070d9a1adc54848b7a8c60ae445b833f156d22dea3182b928a60c5419f8afc85730ae40ab946d116d4fe62dd86591b0922dea3182b928e650e49fc94710836021ca378307253222dc93054758ab637aa930c5e50bbe0ebc930547385725114a31833d080e519c9fc946f0ab6379c6f18bf7038616e46b094750bae1834a3954758ab61f2c3f0945528e743e46f253f9a8c64fe4a38c55b1a354fe6a37855b27f151be2ad8c36a8cf156c6f6546385720cfca36833f0abe5194a31833f0abe51bc2ab9466a8df518c19f855f0aae0c5458f546385720cfc2af946328db12342d793e301d21a02a35c2c928d31b041805467860e4a6454b54658aae2af2a31c33f28c3155c53f545f891a16baa2dc48d0b5551162468678a87b0aa415080c4984f511461354118d821b327f0c623264536560c7898695c3313432c8c4685730ae4a07833f15c236545488ab7060e29ea7b0c6b10dc1365615c8ae11b2a503c7b08c6306164d7c6924f61a81e15841838c7c9b2f15846cb4d9595c215846174ae18572157c570940f067e2f9c2ae8307151d36462ae8ae297cf157455a4ae1867e157453c42b9a8160cf419f82b915c2299c53d8af503862b6c2ac8af315fe50dc55b831515fa513c213838d071e50442a38aef065e0cc434c86b71ec22a42570d40b067a0ae46ca85611b4230bc5f3833f286e365c0e18ae11b3e5124a278427071a0e3ca0885471b220cbc19886990d6e31f47b0d2a706a23d847f184dd1fc12b8618a944885730cfc2ae855f14f2502c19f8ae10abe15745768ae7286e101c57185b9287a2baca278427071a0e3ca08854715ba0cc425186a70d321adc3598a8f0572516aa2ec4750cfd516e576945515c9516634886cc8fdf0e343f7540ba816515ea278426a8ab16ec32c863ca87b157c2ae943ca8a70cfc53d54518d824f0aa27c4690cf151365708d9515b615645794d958ab615846ca4ae18aba155c2af8ae0a8972bf42b08d9ea89334142b08ab68ed31da416c5447860e32caa22c659183d510e71a8d3b062a3122a20c6a11a5950fe1c785cea87b0c5455a543b88d219faa1cc4b70296151a6b5c50f0a3635aaa1bc38708de109aa1ad05520920f7481f543387362aca98bc44108d2133425584a90859141698b8504a8631aec34c542f8c5e185c5cb542d831e28a2a15c4690b5550a60888034a84f4c444089408a84b10b42348450a79b021c01a811b2799508e0c7893297a7021c26684cf07022f4aa10c01f0702230292ec3ad24b923663f387cf2641230626880f9023522ce91385ac913b227446088d9061622caa0fc09308a150762488450a8370c544e15415804e5052a0cc4b10069505e35483510db55006a008c1ca82b03042165413871e10b2a07c35d281d0a7e14f867ea823148c27ec6b509f9503e35e86e8a81b1ae4303540b871e0e042ee4d758a32146c6ba4d718a32146c6b854098c224ca2a03c3151a8d501631486ca8df3195430886f8a8070c5468f5401861e303a44fc89f15854be697c842c9bff1a9432a86d89bef37fc32a8df6a7ff194432c8d7e9c5f194432c8e2e9bf3194432c8df8a7fb434c34c53fb806a0b44872c4b30d310ef62dc83bd26451fae87287eaa7f30c546f553f7896604c493b53f58cb21be29f9c10d12414fc61838caaa7df15bc7fe519981ae46629f6c48d248d230618a830711814fae1cd9042877b0ef432153e98c9e37f26c2c3c10be1310e98d86cb0d42310a6becd7d1b094f9e32886f88fd30c1c65747e38fc6209436d42b985721fa43f353e58caa4b429f1c19b0b5d4f861d78450a7bf27141e089cca7bb204499453db8c3e4c8a9ecc30f14e54f5e0d7827d048d35b6086818f1e95142e28b85190a1635b29eac5170a16276a9e9d1750db522be4c8897b061e25da44fc3151669227644f88af061e22728afc0cd22bd4e263529388a6b703449ad535984ce4d628dfc205237d3c3e78e8f0ea553035c95452d580aa4b522bbc4590aed44ce0699132a1bf062486f522f88ca48ba871c20321c5))) (q (q (ReplayFast.packedGroup 6 0x47dc33c458b8b161b82a5bc30f1a41236646c94b0a8a71894854c6cb21523d1a97fd2ff0fe938e623a844c9c5f38bca298e38a24352c489086dea96b155c5fb54b38ad215ac50847e38fc652c29b6d36d060e0c4c49f54b18b7218fa12bc1c304ae3d1ca57c7590fa930d62ab8c34a95b070c306929ca5e3052497854a7a4360f6aa36d46d13b15206a4089dea94702e42c947898dee1e22a4dc4072621522e1888996a91312c4a185115880e4452a41c4b10d3110a62348428a4af101c92b54818a1a284aa36c51113fd518e1468674a8af1f5c3fa54538c9e38ca617c5590aae30baa27c6510d521b62a23c471084d510e60e92c3281150e640a87dd0be54ad62de92b4a7c3146428d89de9bdb170c2f14095812a4f826b2cded0a3a359285ec75d217950963f59421a70227a27c4c5570aa234ba18bc315062e250a6f5ca3113d2145c5064c3f86262562457cc3f115d35ce23885929ad3020404380b3017a3e224abc62912ad142e6b4850b27da28326b4cdeb1ad235ca6f5cdcf1bd614546b04d698a1e146c6b44e11892211326b9cd730a1a3842a0ec13505f5505628e897ca81f16ec327863ea81714bc26653f1930e144c4c14c2b8c5230aa618c5590a9e30c29f6c5130a3a276a9e6c4a728614f164ef851514250b4605c858c859f0b3c1688034a6db265c1848942a62f1a8c3508c64987f4c5c61f830713594c5e61f89d2a51b11f4850507da84a113a7f1c9a3060e272264dc6a10d46326a6edc381084d33f6328936c98ef1b040f285bd0bfd31262e185bd2689307632a86110ce52c3e946830b13452c0e23d907c950f077417e4a858aae153c6ed4a758d724e72460c035059e4e7244fc3c127111fa62db93cf0f961f4485287d7102a37fc9c484d928111bce2ad855915cd0cc61c0842a865f012404c42b98ab2153c6d540278572009c19841bd8ab62c3a013c2b9037a12a4a1c93c528da009a0dec2b9278a06f41978a850ab63122197c32f05724f140de89330ab634ec94c87e88b0b36dc2b08b1a865f0ae40de93c528860cbc2ad889e8a430a84110432f8ab62a120dec2b9037a0cbc29285ab08d24c5ca41842709520e04266432f865e0cc415c44fd8ab2153c6d34331a82a0cfca27842d006600c400f838d27990cbe0de82b90952151c19786b128c50cbe15c93c50952151ca109457057212a42a381bd0662105ca1c93c5010e161419790c50d66148486c93f11fc60eb4418939c865f31dc15c81bd09524a4427e8585278a151c3b3832f067a101c460801d287e526c5818a870ab629d4379835119f92a1e2ad8a869607313460e8c0f1606311a7f1c8c109a2005c024941d018934a61a8916a8b0b0ae40de93c50952151c2c28c77888219e2379d49d160a1bcc2b58fe296070d44a4e44fd8a4213f22c2c7670952105c04388c109a2133400e80170092148422890d9092203149f8943f1606526c2038c770ab634a45608ab3157216145644d2992720c1c67eca9b27da2a4a63bcc771a7234a467e85851a7d31dea058307195a326c2c28c76a8170c1c65a53f18c0236ee13c867a9607101ca1f949b1b76156c5918b0316564fb62b594929b774fc469b4767875617920dec1bd27da1d9a344c6890aa6153c6dd46899c3615646d742d98d120b622ecc1c30bb11d9e19f8766a7c71b049ecc5c90d311d9e3b381bd1c394a36a238d3c9c57012406f80989c3f15bc2b48e109c3b385470d8555163d38562a7855b162536f670f854f1c5536ce2dc94550c164a323b3c33f0ecd311604a83ad08a11d9e3b381bd27da29f253fc0c306cd29f653e8a7f0aaa311253ec54f0ab629f2614cc290a9e15646d84c3f862a0c2c4cb4c299b7a154c70e4bd397a6342c2a98d2e97a7153c2ac8d08957b36cc2a98e148ecf06f43b3833f15792b8685486ca957b4fb418a8a839576153c55e4a7385924c9a3b3c157037a29cc19e876694e706f42aa855b29111d9ea4185af27c652022ecc7670f9e0b64a5585d890cb0e4c26845858d4e16e432c9455078218343f387db0be108962548584837b06f4a0582b9044a06f419e93c514ee0eac25484d110ca28c2112c1bd057212a49e2822507561344539833d10ca0c544e48a778ab64d0a539c4a907561334284937309a24f14203833d10ca29cc2ad8a771506442440787e528aa52b453a4a73988e29cc40787e528aa514c6264225857212a4a1c93c5004e0894a574a818b86177a539cc47221230a2432c48d0b5e05c422841bd857206f49e29342837b0ae40de84a9278a50e4432946d0ab628c2432c027294d06f615c93c5037a29cc49041bd85724f14a1c833d037a2194a36855b139229ce19e83150379229e35f869890cb12a40138225844a0c54a518abc844b15842ad948a837b0ae42549439278a52bc20d8ae1150229d453b8623044a2a1c43288a70a3a06f2432d3c5095229dc5408225150e188c20d94390a1206f2112d40f27b106f654085b910ca021c203931b292a0c3c4078a8314e61f3416486c10bae175434c81bd072617240f284d1006a18040228049044a1144150880095c30ae425493c5287252bc2ad94b0914f0ae42549317099a0eb42d584a9099a0e4c2dc85472872021c20388a718522f4c31182cf26421f2c3e887e1102a18f4a298c4d15c24c6c9ce85150d7e30faa58d3c528da) (ReplayFast.packedGroup 6 0xe361c69348a273014c89c523982fa48e29adc3f5007a019291bc7430e02018c00281d48ffb4d6c1f490dd0ffa00440019236a5b301ec96c54e98b0216baa70c091082952ce02690eb02395006a5c9306a29f01341da4373851a0dca6b8c4170a89358e2bf85ae987f359c2bd8d711ac614746f3481d903a4c6a278c6492156181a00bc343002e511400b80c115020cfc61f83ab161e177434984d10222423c2788034a11f0204043844e987f0cfc2788c3ea0ff020c043854a987f30fc2f24fd7a7063b1ca858edc9aa34a449098448987f14c461f801701822a041d38d510bbe1a4c2de8e1f1fae53640a3902f0a96105c2c9813126e93f5e34686931aa214c48a7850b0b1e0f5ca1093d328da425483f8fd707ce46e48474e1f9c3e02dc1509301a19a08aa8a7d14f1c3e47060988503205e140270fc1f31c3e0aa411150278d82079409883009faf425483f83ef1db5386e70594fe9aa300d470d8083010202cca704c318106021c8e0930097a7236c18388c2913b1a3c348810881830ebc2f24017868a2a0400b952f161e030419f84f1113a4bd401a8d6529b2168c33c489d987e22bc9e98c77067e4954a67889d1efe0c541a7898d131626147eb897e913b271c2a989c08183005c587952f1502495419f84f101824bd46a84835862a20d2344c6c103ca17fa278c4f11139030661f801724aa2a0419f82450d1219ec15485e5018253a2587c5c107521772344c689161e2f4c18a8c3099bb52cc81383711f512c3e5879400802f005c2f285df0b820ed200bcc3f0032005c2f28047044e08ac13c82a919ba19e424580c4a4e749cc18a89810aa22612939c9c30aa2271a66ecc3f0bca011c11582a9009a012c00d9273067e3372a97c3b10bc95436428851d108503061d883a9187e0a8405e80c11c160d94a8680c107520ec405e8e0b21b63594297813124e9549e34a868d05fd54362e181dd0371387e8668226932b0d3c4ca4cdda9d2337470f54e9892e19e266eccdd0cf215142348496a9cb1b043014e1fa9d2539270dc04d0241309e70f8c271c35354669e803499bb337433c4cf799ee3542a41c6c32905384e9d78e12a9eb3fb476e81fb200930fe1a18317987e543418b94f4aa3b522c4a1527b846649eaa1dd5250cfd094e1198252a1cb15ec80681690b5940362bd92969faf1024a4e4fcbaa3e50ea7e4c6bf21c93c5685595269e1f3c3c8048f1504a23f22790c0872a393c662ab8b829e233c448068f21049e3f5a788cf110496094478c4f119e2209347e54bb786a20d3c5db552d9c164c925eacbd10aae2f52a95c46d0b2554a605980bb0555549e30094db21b153660a394d8a64b12bc992551f8186547aa92c2770c91548e13b823eaa43540413d82aaaa3f02e4155551d870200d2a8dc12900121f22a8cc5bf0c91545e13f8246aa2b0e342125513826a0c02a88c6930a95543e14081ecaa1b0c5c4bd4d739ae6152a817c47307a933de67b834b199140b6160932492b70c644ad430386060bea755ceab205a0f8c817514f81860f548a7550b87c23b3a69ec4b7028e34f4a84d4470a9534f62a28547084e051c86d4c718d82382c34c4c5f98be31c2692cd3d1a49541e3f0863ea7db0dfca6e4d3d8aae34f29e2d3ed27895416180950382061a62a80c0b706c953fe36190e4a9bb0b1416380349c170b2c70544f180ba02fca6e44e789e2139c34c4e0b859a00d266ec46d092d14664ec851913bd08de139823698e333641a98c70984f15ac7054c21984e308266dccdb19b9388e67d89d29b1f1b0c25982cd0d3135d6252856f2209359685180350222133a36fcd8f1aea35922b4c6df25a2388c2b48e30a9fb266428a899ea7a727545218315132538ee1a793d30651315e1a7835118ad363e6c78e090a2e38eaa7dd0cd044153e64c2856f130552ce1b5836d1f3d26f61a589bca8db52cc510856f14254f569ea946c8acf289c2b38a1e8f2b015c3ca54f7809a0ed409082c1231130fe4c88c3f13a553d618c893ca9e7274ca78c9ad061a2562a77c30f063224faa76cccd06a6318a62fc351069e317a758d4eb1d273ac410e8219040e3a4aa75d36d127903ee07d80fd0d311aa634e86a8a9d302e40d154e7859a0bf2a72c15502ed538e30a8b691afe18646c554e1834605daa6fc34f27c952ee23c94baa9bb016c1b282faa9b312dc2a34e138d3e384aa5dc3970a2e41ba923d4bb1a4d33ee67d850f1389374e25a8426975b0c545d64dcda9b2283220ac44d248e105486b4d6b92ca146c4b04bf39412146c4f249ff8a3627fa5f0cbf30a36143c5f04bf397e614545ef4d679ad6358c28a8dd299f733ec28a8d169abf357c28d850f1acd357e6e685151abd14362868982a9b71afc2ff54d993d2143450e54d78266140aa6ac5b92639534e98d86cb062a5102a68c6c7115d533e512855313f5533605b8366a9970dfc1eb54c98b7218f2a63c60d1c8d531631186250c3a2da2a61c27b06cd52be1878d32a58b1944962931aa4c716049954d858c9e3612651c57b24c50966a5782588d531a9c3548ca2a93302e42ca4daf9b5e1544a4c4daf9bbe15746d752c7891e121c0624ca78aa2329a3b4c1c30ed24b1a6dbc5531b6d530634985fea97f1afc34c939b8b8e4e6aa5ec3a509a1514e0df9452a9770c5461e52b789624adaa5cd32b0cf6)) (q (ReplayFast.packedGroup 6 0x33862ad855715e92a9e55385550aa22a92553caa70abe3382677cd2f19de156c5534d2f8aaa153c5544a839506156c2aa8d2e882f105c2be854485730ae46db8e18a3bf021404391de837b06f458d85551c3110ce30f8432a35f161c8d752498c0e4364323517b8b3e05fc0cb47f1a2f61fc2893c60b1475446618a89c49443150c2c644438886038423484989427449c2ea49b9a36201a2223c447249124b60f98220909b0a840f082288acf51b42b38a328fa3035c88c47878cf255d433d4685a77619ea0b1c1632b0510de27490d882c7058c5169585130e560421b89a2897b03ec01a44378b8a1ae4160869924761b84abb853f1442163499385511405095e1809505264e04d20b1d57d02c60d044b541638fa20e4c9bb8a290b725004517861d0d7221344dc823304ae10dc34286a30d42268c50984bd0f961d543c385d7037e070c4a7898703ca0b041a182fd139224b41a4828d06e6058c12a44bd8ee61f849294257872618e428484bd14064a4c26684d31442561c255855513e224b483e81170112095c4c3443787264ddc51485b9280228bc30e86cb101e20543f286f70c86101c21b89f1089211d485089c8909b4ddc5149401145e187435c833f125a15542af8a2114064a4c284884d2152070c19d8986909b1a8c35089a314260d742c386e48fa34ddc51485b9280228bc30e93210f961f443b987e1102a213428486cb2af61a1435186a1129e268c509925313720d74a28525384660cac321813b0a724ec4510484da6ee28a4a008a2f0c3a4c843e888150f961f843b985b90d7256244dc82330c86101cac7892d2b22280cac9884d2526134c51081170a72494c4c355938d2e0adc267810b022e1da44c35591a6ee28a4a008a2f0c3a15445109233142652049df484d90a22134ac884a714261a849e286caab23462434c84cf0b9201346b2558f82ae15542af8a211406563625484cf2b17048c2a5558990a2213419f892d0ac215542af89f11442280c2549293099e0e941d682cf14ea044cabed585130d09060da8240aaf355e428d957ca3a700748e940a180920282a00c84d10a25002ac3c5530aba28842548a02ab0b0c544e45583a6be28c2ac0c30f139155fe1d584ccaafb13345014e1b9c3600d2abdc319139155e628d93c5094e280aabbc4712475361635c85fe9a8b184c6c24cd597ae35141198cd4aaeb3d848fb90fa97db10e41278becaae73f8428d8ae0aae34bec28f956f809a1332ab6c353057a0c92ab5c5c5131555a62e28648813b110c024809caacf03e407e8546a1db182432a86a521d955962468448aac7248449b830f123d09c613881d6aac317b45f04d499a9233541a98c6ca79311949e4555d88d60f627fbcff70432084c1038fc49fef55740fc820b1fed55767ed81ff1f8d41de1cc85d4a00716ac07585aca00341dc80085e9200541de2f685eb20ed3d662f685ef1eb13d1677d8f4502b63d2a5cbd55d2ac2558c5cc8611172d558e305861d1739558630c86250c5638f2aaed55d16d62e6c30f8ba6aabb55746c5955f8c4e390aaaec62d0c29072601f825103920232384c73b0e11556e062802b03d5552e01d954aaab3086c035555780760192aaac201246d554e0da823eaaa30cdc912554f836a43caaa6c17d1eb9552e10680629bb711a46ed5549880e1512aa3c14d2a8b006caa24327857a0c9a88cc26922322bca959c1a904964acaaa2c031076d458e7788ee31dca3bac8b18eeca8732a542a98a8ea857098c14d4ff985d63fe2a13c0e700e94d3e4c389830ad6264a988c133003601ca944c1af04fa07aa8a6c0e504f20aca88ac0ff026941d602281209fe3038c0d14ee188de0e1c1ed4cfd8bd64d343a387df0c652f8692583c50fff003400991368fd32754519818f12711f061c094468f7f119c33347358c1617d238bc57f0a8d1bd62be942b0a89166622a84828ae7078c062453b8b8e0f3c30144d78d26151c2a5838f288d11fe238842488772f844b9443388f60e643398ff10ba90f0e2e285fe86fb18443f4432188a2127420c844e854f1f744124285a22a509a0d6d2890d990656211854481b316ec0fa86510d3a0c4418c86f528724a5467e818b050a19d43fb87f90ffe1f943ed82a7262218fc2f885f308be09b402b84d9040a036411983570efe1e048a880b107864d3c23f909320ea01c477040d984da062c0d688030a7613641bd805708be16642b987c10f7e1ef43e391510f4602c439a83c3081a11fc2b0843b032a0362142c69d0ca216ec37a929519fa062ca1c831906220a2c14281ff0be61f643ed87e50ff24c4431f8c1d08be166c0d6871709ae0df429d85730f7e1e8c219840c835b0c840d6914d22ed50e62dd86510d3a4b1436581ff287148ce2c39232a36b035c8da519780a2465aaa1d10d03dd5506042808104be21ea1d1c431074548561759214aa7f427492685fb0dc11c7e07380590e3d54f61c390e7257217141ed553b810a09f406243c388ba0dec1e141b7848608fc0db8646a39f06248e75539819e019aa9bc0c90072460aa9ac30f106d54ce15d83269ff30ba47fc553187c641c27b3c2e905ce3d9aa85c6950d1a0c02954c0bf00ba016c160833b05f60c0435e836496134a6c2fa4af384d24aa23a2c2eb0e89032e5848af2811b032c046534981ee04d2966c0332599) (q (ReplayFast.packedGroup 6 0x211445048a5993233ac1a58d26914733b4652834b1a59228635a952a911b2f7c2af8a629107039439c487d87d20f74764487781ca0312439c5250da521162d186d28f0f43247a487871ec219e42b285a31089219e2af85611b311d5625388a68c3b02ec059940081eb219c4484015802a21f4446861d01ea22b43089377115503d643b888d002a1d5407a89010c52237a3aac61d0682220c18f91df111a1d544398014910722844414877910621dc450c88d002a0cec4668629118d21de441875510ee0c7c30e91df111a00541a08873914618449bb8081010605dc439890b1e82225243bc88d10fa155445088ad068621da450c55510fa005401480190c524264450811710d118764468015114a188c30e88e8914b005444689070c52238a451c081010605dc43b89111e11219e43388d511a6234444088c4911b1d5443e886c910308cc0438081010a020c0458f171e06102409e88ca90e33c1c7a2486d90da2234440834310de154c2a7887091032294440854f25ee22a2436c08101064bd407a817710da157c2b0855b11da4bdc47b486d90da15742ab887190d64bdc438488d8ab6155497e92f711fd21f643e801491170eac8474885910a23c42a788ee910b154c2ac88fe8eab1d54441c835002922064528553114521f618a883e906b20d441f475581660d0c0cd45d3826a0bfa07ad2f50052006484c401581ea0054482930b002a03d498441c1817a30c200ac015005a00a400c802b21f24d1207ac015017a00b407a928307a503d607a92f711ea070497a855d11f107062a9890281eb245c00a802d00520064475861f121231242ef40778d221a542fe402184a608cca838754802b0054010885f21f202ec94c8061005607cc113403f87de4e3a010c015007e4a6405d808501064d7c1b386cd0d221ad40e08339043a02f42ca8029026e02ec1b380210166556c440887d111a21fc442888306964fba01fc015043a222a00ac5d32532236c00a803f01ea226c458890d23be244c040808500ee245c327828d20223c941278fdc80ef19ec01fc0150ba601dc94c88b1117a0a9444d91df122624342ef85e50d2641fc48188bf11ea102401f8233119e0cfc98648bf8756154447c403f810e0214751821f007d22f694c890d122e184c47540778ba64a6444588db016602ec155834100ed22c69bb80148ba700549bb80150ba60d0445845d3817600ac0f991df010a22c40d6833b1186244c44d88cf25d6174c11988db06963daa458c5df0d1a1b3497246038102021478740f58102021412f401581ea00522e9c0bb06c1136634893b6838b3ba42e98ef28383021c041868f0a9503d6059920280ef0c4c458403f810e021480c85ed1fe5005601f801500ee03d494c890881eb00fc306929911d501de94c890c807f005474b803f00ee17b4366890c80ef02ec01581f3010e3a6404280f51d3a17a4325890a807f02ec01581f3007e1ac448685ed0bd23a7201fc68d0d2202ec01581f3010a020c1b38339007e049403b88be824b021c042864c80ef242c48a88cb0bda0d4c74a403fa5d602ec01581f3010a00fc03b80f50bda22f44878353119103d6748863b1d3901de74f863b1d8100fe05d802b03e6021c75b8e631d32400417688bc802b02ec7698015007e1b041b3403f838200fc03b81251d2e03d434985070d9a021c041890311f6137476a85391cd903d630180151da602ec07a41c19da6005405d80870106152c34786930c0603d61b381e50d9a514448440778bce3a5c0438081005a006403b80f51ca6398c01f853325ea07041dc8e6083830dec22e83e1087246b41e2403f81ea3b4c74b80bd005a00642c88595007e1afc1dd81c10b460ee49bc88ea838324240e281c08777129c28f850281eb005476980bd005a006407a84f509d64b9c2c8803f121207149e581c0838b4bdc7bd41c191f2242474b802d00320eec47a839f11d60fac76340f5817a021c0148083026e1654179951129c901de03b8ed3002a02ec1b382f30c0101de2f38e97010e020401680190106396c7298e671cc614f4231818506f601dc20687a50f4e454439483cb078a4d0426c83e11cb2399473084cb077101de0438e630102394c0168019085e10e41db8e60802b43e400a403f817a16449418594802b3b4c48c8e9700ae02ec043808100ee02140158083038222c419d88cf17a6230c97583531cbe395475b8e6b1d3e03d4175837b1d2a07ac0fa8e87007e06a412780150e7607125e9c9090d8251b4a2841c1921202140418bd30d82525ca3688cf111607047438e6906463a0a769ced3260d51b60f286030d2a0bf2769c0bb26be3b4c458833b06c24d7c484860103ca5146445862711d550061a082b104513b4e9af8ed3118618040f288db0626222a769d35f060e236a488c899122208cc4664ecb8d7217142fe4ea18646233a74bce9721f2021475080871d9647d4489863b1da53dee7bd89169d2f500474b89090c1a23aa74bc6cd017600ac35b81f31da617ac74b5401921a02ec015929903e622f474b80bb26be0d9c1738eb4a7b34a44909844ca6af0eac9ab926a99c71ae49ec4aa98c461a845704aa599c62aa42ab8aa499c7156c2af8ce2a77700c425a9253829a152a70ccac515924f945604db79a36156c55b4ae195c24c82697c6232ae52c7e57e8557163d) (ReplayFast.packedGroup 6 0x6ac17686df83b21c8499c465f8cde466228bcf0108ca119c2308ef51dfa3bdc2748efb2ad213a487392710af6161c86286df0cba30fc6c38e350a2e380211bc461046d0bde77181891dfa02b42f384d503563bec7b08ef104f63bbc78086bf0a063bfc17b865f080639427b0c261030e0bb49d081d89ea743347284f4182f605f4792cee305e63bc278bc1012a050bbe0768ef908b63c02136c0e51ca200ec0748ee701da3be406380b702f63c5c775826d08aa115c7928ef71dea07b40f98ee103ea0b7c26a8063225204b2136c0c701ca39440748ee71e2e3bac0bd803b00fa02e405b8f531dea3d040f681f303ea0b7c031881f0df609b438d8ef1025a0bbc17a84d5294d3d4e0748ee701ca39440bd807d00a203b477c80c707d2555c37d87c91e8b09bc7804f41806602e41ea4f2588aa115c22c8ef71dea3bf427c8ee09e2f05ec13591be9e1f04cc7714f0987de3bfa783cefb0da21b244ac4f0389f63bf276ac45921813b4e22d8ef89d6f152c2ca4ea38c72091a74fc4d51d463a7c2f58efe9d471d0c86e82eb02593a7e13982eb03ad0046008801302521c840ea4e9d8f2e1e6486e91250252003c0ea4e998f5e1eac89f951a90ef016443b4e9787d20fb477c85a31df53a461f7821d078a46c40354e8780fa09b48a94e83870e42b2736c21d1dfd39aeaa58ee89cd34abc7804e678b4a3fc2732c17b02f23b8c77284eb2229398e1798eea9cc30dc40cb4e5b8bda3bfa72cc03b2489395677481b125552d0e7768ee91dde097c1258b428363007401981b3036239540d780b901c6039c0728eef04be39625a1c20f168539660d78eed04963bec77c8ee70b4200cc1e984f90b623bfc1078b409cab23a41e980b900d9394e1348f009c4311947804deb863e0da26edc0d100cd369e8678ef306ee3c043358ee9042618ca6a4c0d70ce21212696cbb91e0133de1f483dd1ca2433c77946338bd23bcc0e283e1255e51f43194cf5843a01a2676c37b10161e948a892af07c20fbc77991b91ca1334e1f390d91de932f6237860098d701f49bf4c5f84063bfa62ec0d704e608041f493c898b711046ed4c3181a605fc45f4bd3802a3bfa3d8c4411de50bde14182f7117e034c773867b17a50bde239866d0bd6080c13282f71dca06048f58ee285ef0bdc7768a6d0e8e1e1433086390c763bdc2a0c54321cd0bde239805904fe4aec19b80e30a823b9c0bd8ee309f648c495382f7068a554a32fc0a30bd6080c53687470f0a197c31c863b1dee1ec4873465f8cda17ac101801504ca478432f845308ca116c23384610daa3bd477c8efd1dee017c62d81ab1dda09fc9208ee71862075c16f836698b70e1c77e866d0bd6080c13281cf03aa1d1c3ef863718b6394485690b3086e13cca6d8efb099e171461f941298b744c437d9558986345843af918a917f19b42f5820304ca07dc03e807b00163bb477290e303aa0cdc13f82490e8e090c3c286390cc107de0fb8ee88e3317ac38c88be8f63080c3d8847517be4afc773817902fe30c25efc46f00be4aec77681ab21c6092c77447b1815a3be45dc8ef50f62316c5ef8ef098b7062c0c18c319dfa150c77247b1870e11bc33690bf085a10bc31c848323c21f143d84bdf9df22ee477a838700be19b42f580ad002a09945ef8ee5030206147718efd09f614fc77081350272006c16f8c7103ae17143a384d70f6610bc8da4bdf8bd602b42a18efd031205fc7718ee701fe05a49698eed14da1d1c3d98785090a15b433247198002002c38c4bdb80fe11548d447458e8a3b8a5e9c0d7218e3be25e5d1a31dc52f1677f8bb9843217a41f3866f01ae115c5e283c522a22ee25e2c66f01ae0f9c22b8bc517731ebc5dc4bc5802619bc13480d7178a0a6412485e907ce115c8b081d51dd63ba41258eed21e218e491787a10f562ee25e2c5e907ce09a433780d708ae1d7c3ad876322a21e843d992af079248bc33291b5090a0dd41bd856b0c7210bc77b94471df92f0e030822a977346d42ac8484976f0a6c5b0c3711dcd26f609c813309d6006c77d83e507da3be44cad0b11ca124560fc8ee8922309d422d83d307aa135427d84ef0bce3bf477d86d7031619942bb87bd0fd9243e00a866b0cda3be4777827b100124362f7837708ca0f2a485c32d068a43ca484c0c50dc211b433f490785521a04073822a9203240476383e920dd24061ee83e31dad14666f5851927c2147450148ff8a3a55e247dc5551b4d15a636d869d0ad123e659585551c4123de10d820d1fd923c66a48cf50696330a477ccbd1a860d2c67948ed91da31ac1a98cd291db0d441a78c5a91d735241a8834f18b923a627684e50d31238e4718bb9178a0d4c5ed48e3976e2f0c1a58bca89f313cc27c910c91ab22ac4de89d483e308ac0f848ab915626ba469cc5f19ed23461878cbc8e6b16dc39a443d9c1649d221cc9fb12fe0c544e0443188623d4c21c8ef8886310f42188ef6919b3c444388cdd14c1166606891bd0b31232e1b68b609193115c2d083e50909231600f83d49187160c37047ad8862166431d87ad0f46103a2ccc4310b3122fe1398209235122f6023806c916322c47e3821d1d0122c610882131d3522b67b38ffc915726544cb47878f0e1b32454c34f06a23162453c5570ab62932450c94f1286063c48d4845820a05323c3c6790f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b467e81f51ca200ec8c78126a353008c01480e72365468e20387ab19a60984017923b03e5466677e933b1ded1eae6698f0104de3bb49eb82750f55461e16680ff05e643c619e90f10671334e2b68eea8f570cb4778456d84e63c02241c6e103f71a3432341a58bd609cc10481d50e8e1ecc3c2856c804b00bc787845b01a217242f3803300a600940d28eeb04f206bc0ef85fb267a3bb477f807d04de19ac38987c90f8a1eac33086390c763bdc23792b9084e12bc2178cd30905069601280d1034a00ac139919900fa01fc7768ef704ee11bc77488771ca207ec0ea91310df6461a8ccc27300a6116c06881a522a6458417581d8804b00ac012818902f6061c77e8ee71de211cc9e846df84e613742f786de9cc7014c02a8e631dc5462e22d846508c23be477a8ef7010e20028bdcee702f648ac0938ef105be0d848a2d4cd06764d7c45741918e021cc40c3836d0322156c0cb5087a10e01928a1c45b04ea454a863c2012a7123260688eeb1dea069c38387470f6601bc773876f11913d6606680649d3f1d1c898879b0df60f14003806897c7087c3004b439dfe23cc77448cb80fa092c8ab43eb88da039c1f58efb0b4612742b98ef500de3b9c02c8eff002a031478085e916863bbc8d291f705423bac3008ef1040e232a5a1c46d01ce0fac77d85a3093a0a0c33d43eb88da15cc77a8eff07d62d0c7778eff1dea3c043368be300e23ba4107863297c73bfc77a8f010bd23bbc02c80e7002a0314111953b03c63bb412f8ee904962f8a5a1c05908da039c77f80151dea01bc77391a523ee3bac7788f590c020db468045739dfe15cc1c3837f1de62d0c77c844b08620fcc4eb4b438ae6039c6d3457388e601bc7738059205e0f4c26a84e909f63bec7718e9f1dd63c0477f80152182431c77c80e70ae62d0a863c45b218d4306130826921812d0e77f801500b2039c038953b234a4dcc0e28b42a18f05ec02980d10b4219ac1fe8e990909430643b8eee84e30bb49d0827083fb07f47744e9f88e60f4c27d8e9f1e0142de89287529d3f01bc7738ee302f6245474f508788023bfa06ac4d507a5034606880d5210d42ce10286eaa163091c216831f23f5426606980cf210f3b9c0378e509f8f09a47e3507f9de642ec77a50198a5e3bea808c03b1dd1086610c8eeea003119423384611dea3ff677e84371ded3fce26e83c89fe31bec38d922a9fbb0ba47784fc78cda0a6a7bdd4ff07a52f7e8f28ef297b7017c00a80c525760984140827b1dda3bac77781ab1222075406787470f0a478431d8bdf1ded15b6139820908a611cc235846f0cca3bf477c8ef7080203445ed856d090926e62f483ef13720f22734c06d1ca1399e00a8f451dda02bc052826101da469440084691dea3c0477b85e906f6399c7488e509ccf06bc67ec0e5043e09e40f6806d1dfe011c9b98047038a3ba410f821312a12bce07491fe91e7115c01d84011bb61c143d980d11e0219ac24287df8ab2120a3bec0d122f51dbe3358efe8c673bcc1bb86328e97087c31acbc51ddd18c61f38d48874709d4780429785d23b8a037d0cf0c624e540378ef501c63bfc10f8eef1fba3bca037c06f01c73bfc1098ee880df18c40378eef043e4e52037ceff0c620e8c78090cf00de3bc43368297272a0dac07142979dfe3c04336826705063bcc229847308d611bc77e8ef90cfa3bdc225843103160fcc03f88f30cbd038e3188ee900de3bc41338eff002a038c02c80c52a7607847769235049606a477282970e9608d21d1c63100de3bc477f801501c63b8c1d18efd1cce11cc77d91a51dde18d4174836b063918d6318805901c63bfc00a80c51e024694777826100de3bc43b7875f0ed61c6c3be818705d20dac1ac8af3025a1b5477c84d50b4e164a1d1c63100de3bc477181871e0209d436b9395043e0e8c777876b05d20dac3be8358874718c40378ef11dfe087c77782e906d60e8c18e8efa8c63433c77f8eeb1e024e540fa8ef30c6a18c477d83f719f918c678086351de63bfc77585eb272a07d477481c519fa4d341f987471df21f7c2d486310d8e39da31acef31dfe3bac2f5939503ea19a43358ef91dd207149a687470f361f7c31a8efb0b5242dc77a83e106ee39a231ac3f70d9218d267ecee9038a33f26d3c01f219901be7e38eff1ef63bd46d3806f1df13f1e0238ef31f8e07d410f8eef1dfe3dec77a8fdd86ee3c0433686329f8f3bfc140801d03da011c7798ee91ef6071410993731dea0f845b24f7b80b2038c00a8281018a11ac77c8f010cd611bc77b8f7b0cfa433c779844b086a0fcc6ad4f7b80b2038c00a8281018a11ac10f86792299361e9488ef68f1f0fec32bc3d506fe3bca1d1c18704ce0dac1d18e51019e46fc10b8eeb22861e0c3b0835906ae0a5414d831f049242ac776807d228a195c78043a3830e038c73390cf219a3bf47798ee9003e0e8c3bf8d86874744fc3c78f7b09aa43648568ef71df23bfc1bc83a29ef7061c0964d8784ce0dac1ac86d71e0124462f58f0081af3c04337845b01ae179c13080c309aa24447718053030e3dac775827d0bf23bb496f87c50cc2199431d86d71dee3bf495c84e91b0d3dae0c3805305da3d9c8a9915d22c2003c0ec4f678012002c8434911879e24427b0c07d03ed361e2bd92811df6431428c4c3f84c209e413d8eeb1de2) (ReplayFast.packedGroup 6 0x1f1477e819d05be004c31c83cb0cce15bc36a8deb02890cb6780826f0052008c11a80c5018e015c775805501fe3b9403d80ab01de00bc230832d0daa104c77a85ef0aea3b9c0bc80b10e260ce463587290f8a3bf4776933b1cb2199a2bac0c700de4afc2a6ccf727923942209c23500620f4c19686d51e0211840148023046a031406380571dd6015407f8ee500f6040405584d521d23bf40c2853d01621ef42bc432d9e0211840148023046a0314063818d1de2015c775805501fe3b9403d8101015603bc2098ef5065a04c487483691dfa0c7c0c2912f26750cb62098ef51e021184203826f0052008c11a80c5018e063477880571dd603fc7728103015603bc01883db0bce0cb475b8efc88273c0402b8eeb0bde09bc0148023046a0314063818d1de2015c77580ff1dca02ac077845d065a3bf419c81791dce01bc95f8cf70dd6394219cc07b214e2f8416f89bc865b015403d8185214e02c416f872906d20c7c99d426f805208d402b8eeb04063bfa11ac0571dd6245402b8eeb065a08d47768453031a3bc407f8ee504de3bd4239846f1dfa3bdc78081850c764672137c3391df2015c775832d046a3bb478081ab08a603fc77280ab00361c1c2f7874718d61e6c0c2826f1dfa0dec2388ef686730cb411a8eed08a6015c77580ff1dca02ac235846d1dea3c0477e85ef030a31aa196c05701fe040c0688ef908da11a42a68ee501a23be42348ef708da3bf429e846b1e02180477580d11df211ac77a85ef144508d622980571dd603fc77280ab046a06140bc8efd1dce11cc236806f1e023bd477c8e510bde33dc859423588a602e40c68ef100ae3bac02a80ff1dca01ec055801b0e26454c89287c522a23c0411a846f08d23bd477c85ef04de004c38381f518be3bbc196863922561982196c02f065a091a137c0b90fe63d4a11ac0ff1dca01ec055845300ae3bac02a80b10e523c048a99151017203bc00d802f1dee08d4123831f26763bf4239846d1dea3be42f7919b1ea508d677b8f0108a601ec05580550e2a1ea48a991510e261f1431c9267046a14f477e847308da3bd477c85ef06f619841e2847b081d08d622980310036104c2088379085e0edc77942038406082477788771ca106762a3842c831b03fc772818300ae3bac05580ef004600a40178f01046a031c06880c51df211ac23684691dea3bf477b85ef0dae14f40c687ed0f4e1efc405863926a63bb20c6c0d11df211b477e84691dee14f405387290f7a050c2ba81570b2e06340ce8ee6846b3c0411a80571dd6015407f8ee500f602ac0c1826f0e26449417393b31dd109be08080ff08ce11942308efd1dea3bdc8748ee0846b08d435f86c1027108d62f38f0101fe3b940c1834900ae3bac02a807b0206040405580ef006200bc34c85c50b7a4d4c776833903560c8c1378235047218ec77b83bf016231ac39481450a663ba486b81bf1dfa1ba436b8cf2877f040407f803108ce116c2328efd1df23bd487490ac84df01ec05580ef0e9e44ec394870d028a119423085331dea439c77b405781fe3b9403d8103020202ac13782df05f20bcc34c8ef103060efc77a80570f5607942e28f01230e4f5c2328eed06462d543898783226a0dac1b68eef178748147734b55a7ae3bb400d80230052031c06880c500da3be42348e511dee39b431d8b548f570efc77a826f05e63bc409882f901fe3b94081802300521eac06380d1018a3be4234846d1dee15347808efd0dd214f436b8d6f1c191eae01781ed077e3bd407f8ee504de0bcc77882df1e0207d402b818300f602ac0118029005e119438980b10f061d8439487bd0e963be43d580c5257e03b47738eef22660db491f8249226a0c7c11f8eec8f573be4232818301de11a42368ef71dfa14f436b81430ab615d23a5c46503ea1d2c72883e90dda1e4e2f48efe877f03fc772826f05e63bc4080810305f21a6409880310bf23b841ed8f011dee11cc77e854d0dd214f436b8a2684df040c080802f03e609bc77a82758bf217ec34c426f805e07cc78085e703d603fc77280ab077e09bc6698e510f261eac0c28efd08e23bdc13a8bc28f271194077802f01a23be4234846d1dee3bf477f837b0a7a0fbc1e28ced0f263bb439387a32676104c72cc31f1d451eae6698e511e0211940fa85e700f61eaa669cf0108ca015c1df81f500f601bc5f18ee71dde3bfc0bc837101a61c4c3b08fc684df00bc78081eb004600a4062826f1ca21d2c0738ef884df00a401180c5018e00bc0f98f0108ca07ac0fa85e701fe3b9403d80ab04de1eae78486ec84df00a401181791dce4b3c5e140ab81563c02057cef901da039c7778e5107de5562055c0ab1dea1eac66980af014a098401782691dde09bc77b837b247607b410f8e511dfe17a474842759dea07cc0f585e703ea2f8c7748e511cb23bfa137c2751de202ac3d58cd304c200bc13781f31d960d9a137c7ab04de3bb432282691dde09d477880ab19a60294130802f05be0b3417982f50d323b8c0838ee50bfa07b40fa821f1dd2394401d918281573c0413a8ef10052098401180ab1dee11bc0628cd3005e09bc1348eed1dde3dec0f582a3228a08fa7bdc0ab1dee11bc3d5826f1dda191401882cd1ef502ae3d58cd30156029413080ef005e101c8d182df07463bc41798ee31e0209a47778ee92476)) (q (ReplayFast.packedGroup 6 0x46a477c80d10ae23bac10f8f011dd23bbc3b783710ae6232c3e88eed00f654fc772457180ae3b8c17581028a83179c13d81e304fe3bbc7758eed21323d82196c10305be015c771801b005e01b405b81eb0525035608180571dc63f7406a8e5108a60a5c0188023065a4aec28b8f01215a3b4a196c0e70ae63be422c8efc81ab0354229810305be00a4017832d016e3bfc10d82091dde4694775432d83ea07ac775812984123bfa06ac0d5014e01ac7808eff20020cb206ac03108a603bc05680571dc61bec38d80d5025114f677892bb1dd9117e02b8ee3004600a422f429780620a5c1ea445fa3ee03b477891a505da3baa209c66f1e010a5e08182df00ae3b8c01780c303e60a4e1758eea8207040c2398efd00ae3b8c229818908d63be406880ef015611bc77b807f2271040e00d82971df226540818eef00620f4c25984d507aa015c77180ef052613a477e8189025e437484c85e700ae3b8c05595551dd609d40828f011dca119c96c429382063bbc84c803107a63bec14990dd0e023bfc201955882070a5c77c803107aa0f4c011810301da46ac28b429780620f542f383d3015603442098efd09d23bec2b98e5108be0a4c1ff8eef0e46437414b91250e023bac032800503b1117e01883d308263bf42748efb052643741ff87010815104e068803107aa179c1e984b309aa015c77180ab01de062422c915d00f63d9c7728eeb020a09d2205d0992ab23bfa14bc10304f20a5a1dfc201218e00140e9429380ae3b8c07784d50255040e02b8ee301de00c4081827904f609dc7758ef11dda0f4c1ea84d50bce0a4c1adc7210ea5040e02b8ee3015603bc0118029018a200443b80c701d23be47288ee702f6049c89c90dd00021c04843410180fa015c77180ab01de061c0808eef02063bac13c823522720a5e8c58f00846b015c14b410380ae3b8c0c3807d00a602ac176810308a611cc0588efd1e021e048ca410380ae3b8c17681ab030e01f402980ab01de00c4081874d0efe454c11c835b0cba3c02080c0571dc6061c03e8053015603bc01881011dca08d477b83bf1dd60bb420581030efe454c1ad923f08aa117c36a8ee71df23bf48fc81472169102e229847325be3bf42058f00877f04047728107020a015c771818700a600bc13a83bf0186114c23981f325be3bf478082df08171e0c8ca43bf82023b94082810704ea471211ac1011dca041c082803108de08d4775823784ea0f5211ac46f02023b9402b8ee3030e01f402980ab01de00c40d582ed02061d343bf9153047245dc1ab835b0c720a1c2a08e251dfa1d0c2b890dd0525040e89f9161025e472c3a9410180ae3b8c0c38349045a03bc09d8101028a14cc0c681031dd608d477b90e70c72317c8b1423581de015c771818702020514055807d0a6606340818eeb05da06ac0298031046a0f6c26a915d2672102c8b842358bce08dc780418d88e611bc77e853d1ded040e03e80ab00ae3b8c0c38053045a04ec08192df0f8a3c040c685e70bf24ae477f8ef70cda18ec330418d80ae3b8c0c380ab01de00c41ed84d505d24572081c4531e02119c2308efd1dee54f495c869521d1040602b8ee3030e08b403e8053015600c439480b108a60f5422980310a2e0f4a07fc1f307b60b7c26a933880af3c0402b81011dde09ec13b82791de23bb477580ff0e7e040c2f382e70ea5040e07f873f00ae040477782791dd609ec77882771dda040c77a82e7100d040e02b80c3238903fe07f8ee500ae0404777827b1de209dc776832304f23bac0d5818d018602ac077803122761c9c11c81450c7218ec299842d1ded040602b80c302060404018802f046a3bac1df8ef5082609d41ed813103dd104e1df8ef5046a3bac02b80c30062078c1ea43bf846a3bac1df8e51042e014407f8ee500ae0a047789099031a01ec05584650e261d841b590991f8e3bfa1dfc0ff1dca015c11a8eeb05023bc413e8eed064602dc00d92011de201bc773836f21324acc774423580ae02dc00d823503ea08047344235831a015c06180ff1dca01ec0558031046a3bf423383391dea47b484c8c6b1dda09fc9cb8ef0867342642f781f6865b100c77d426f807a195a11ac031046a116c2328ef904de3bd211ad099031a08d4778818d01fe3b9403d8057018600c48ec8ef50bde4e5a11ad099117e3bfa0c6c057018602dc07f8ee50156008c01480a3015a05e40c18ee71de201bc9e882811e0239447778eeb0402063477a93c918ba0fb477c915b1df506365ed8efe80af03fc7728031046a0ce477a8057030a476477e40578052008c11a80c5031a3b9c95f8f0115e63bbc22d80c700ae3bac07f8ee500f6104c0fb418d9e020efc0c6426f89f642b20c6c0ff1dca05e4209832d1dee3c041378029004608d406280c700ae3bac02a807b015603bc018802f01621c4c39487c5031a31ac3338eed0c7242c2209c3391dea08d401891ec831b03fc7728179046a0ce477a80310daa47b402b8eeb00aa03fc772807b015600a40118235018a031c38987c501621ca419c8ef5065a3bdc780826f031a3bc40778031214e0b7c1b4831f028a14cc21686390cc2243c77f4339865a3bdc780826f0052008c11a80c5018e063477880571dd6015407f8ee500f6040c05580ef006217bc23285751dce05e405887130672429c92591370e52) (ReplayFast.packedGroup 6 0x14c0008eeb01aa3bd402b8ee3015617bc7b592dd1de218ec13f8eec80cb030c02980b11dfa015c77180ef0146034484c8ef91dde117c13b812f1e023bb438e87a3015d014e0008eeb01623bf406a8ef500ae3b8c26a84db1df6014c0689099020e3be477780c30b46117c13b858d1e023bb42f7875326e202ba029c0d51dea015c77184db1df613540008eeb01623bf403b8ee50156008c014805302f63b9c0378e511e0201949208ef919ee08149e440658b4a02dc061858d028e0682029c0571dc6000477582eb09aa3c0403280011dd6035477a80571dc6014c05585ef0206454c8b081d90257069c774410381aa3bd40008eeb0bde02c477e80771dca00c4011802900fa01fc42b8eed1dee11c42a1842d018a5264322940c80cb000477580b11dfa01dc77280d51dea00c4061806500fa01fc7768ef70a8610b478085950c8a17bca06885680cb019477780011dd6015c77180530156454c8b08f0101aa3bd405585ef18be075a032c0011dd6035477a80571dc6014c05582771e023bb42f7807d223e1d4a000c0b11dfa000413e8eed1e0201f405582791dde426402b8ee300a60a0477881870e2a1ea405787c90e56030c07780651dce0dbc89e818709aa16342cb8196815f01dc77280d51dea14cc2a1880b1ded0196000827d1dda01f405582791dde426402b8ee300a60a0477881870e2a1ea478080c301623bf403b8ee501aa3bd405784d509b63bec2d280650b1a3bdc299880a815f000413c8eef2132015c77182811de2061c13e8eed00fa0a5a000cf01000202bc0588efd020e035477a80571dc603bc01781031ca20fa40a085e707921e5c3cd90dd0e0a08d40f582df025508d606a8ef507d207d403541418206394406a8ef5005e07b40fa8b42800302bc0008e511e02040e06a8ef5005e3bfc67e8bb91ddd000606a8ef500ae3b8c26d8efb09aa02bc0588efd020e02ac077802f000205040bd8ee7046a02e405881031df908d606a8ef51e02008c01492cf0c6901962388a208003035477a83e901623bf403b8ee5006201fc0008ef700ca11c42a184250e0a163421787b30b2e12020a0c05322721c5438582df0f36001c0f985e70fe502be0588efd020e01dc77280d51dea015c77180530156008c0148ef9248211b477380c502f6039c728814109aa136c77d85a30b1a150c77b807f0f921bec0578efe828302c477e80771dca035477a80571dc602ac077913d0f2a01fc1f18ef71de6150c8574107804600a406380d1018a11b477c40b181aa3bd402b8ee3005e13740a08eeb046a0a0405882df03d607d4780810721323bbc10f8ee91dfe394401d89b8820f01dc7728565046a02c416f802f02823bac14081f3020a3bb403e82ce820b4cac92640b182823bac11a828100ae3b8c0c480d51dea137403b8ee5020e041405580ef005e473c392879b0162457403e807f001a3bb477b83cb066e179c9eb81f30c8a0bd434c40b181aa02c477a423582823bac06a8ef51de208d414990991dde09e4058cf010f2602c2149cef101aa3bd407780571dc608d48e787250f3644fc0a08eeb0312137403b8ee5020a014c055802f22ba3a1c0068eed079609f42f381f31e020bfc93a86bd0dae23f20a0c29302823bbc06a8ef51e0217bc19680571dc6062426e80ab01de02c47b3915c865b035477a80571dc603bc13b827b1dda3bc4176835b239d0b3e02b8ee30312035477a84dd052f02ac077913c82833c0484c80571dc6062406a8ef509ba02ac2f78c5f0203492c3ff83ca80ef3c0403b8eeb00ae3b8c0c0807b01aa3bd4232810106723bba080c1410186035477a80771dd617bc02b8ee3030203bc13b827b1dda3bc40d58c3f06460bb436f84d509b6201c0808efd1df61cfc06887271df24e4c0a2414181aa3bd403b8eeb0bde015c771814105d602c20a0c0571dc601dc77582eb0203035477a8465028102c606a8ef500ae3b8c07780230052031c06880c51df211b42348efd21be3bda03bc0d51dea015c77180ef004600a401780770162031c06890991df23bbc13c91a5151207cc2348f011dfa0b7c77b8eff0bd2437a058c29700ae3b8c058827d050209e47768ef11dde0ba408040b19e0201ec02b8ee3030202ac029813b00ee0a5c05890dd01aa3bd4077802f03e607b416f82cd0e9645748e781091df2135426d8efd096e3bec23685a30b190a5e06a8e211de9050602b8ee3030201ec05580ef2271040e2d281a28203035477a80571dc601ec0c080ef0156457426d8efb09ba3bf4029870d0e4e050419181572472470c77340778276035402b889d00ee17f4349810881ab040c06a82351de1035602b8ee300a6035414b85711dd60cb47728181015601ec2ba87130f8a1c343938eff1e0204040f185fb0bf2179c08182df01de00c400d8023005200bc4878369063e0b3c9fd8275096e05143328661031a18e487386d50b2a46622bac101052e15c477581e3004600a406380d1018a15062358ef886d30da436a86e10cca11cc3c280c5018e1c52196c105020e09d2149c05705d63b8a080c10300ae3b8c149832d1ca2035408182df00ae3b8c029802f22e64a240f58f011dfe3bbc77682810cda426410d8ef1030e040496f834b0ec250aa196c10300ae3b8c7ee80571dc601bc773817b01aa0a5c08182df00a602ac19681f50a82))) (q (q (ReplayFast.packedGroup 6 0x1354094405581523bbc10f8eeb0ada3c0477f801501523bbc0c8887708a6087c77580551dd207d40378ee70bd64d348b0819722a605fc77e846d1cca11cc77c88c91df5065e77f8eeb0bd601fc42b8cbd1ded06460548eef043e3bac0fa8eff00de3b9c130827b04ee3c047788eed0bd605f4635845b08ce09b477c40a99dfe3c04336801500b202a477c80e7032211ac062826121320a0c0fa806f1dce3ba40cb8eeb2a76078c776825f06e209c403e824b22b2223c8ab865b17ad065e77f866d04c242640378ee70bd6069c0ea90e322c2092c3af8eed102e09fc77841919e023bd40548ef903ea3bfc33691b90c6504162f48f00815307d40378ee706e202a4771817b042a3bfc84c806f1dce04140cb87330ec23f1c780410580de3b9c2cf8104815301bc77380a91dd60dc477f867103ea00040c881331e820bcc7788267102e08d43b18ef50f66115c31840a99dfe19c40fa806f1dce000413280a91dc6064414b8ef505361d8c3d993511df60ff440c92211df90a6e84c806f176d0a5e132845707ce17b46a487af22a245848f340a984ca42640fa8eff00de3b9c0bd80a91dea115c1f3956081530a5c0378ee702f6099402a8eff0ce242640fa80a905363bec8c6845508b23ff214dc0a900de3b9c0bd826500aa3bfc338909907fa3b54082c5731df902a60378ee702f6099402a90991dfe01fc054800b1dee0e1c23781051df60ff46a487af1d32458426a91c903a9041603f8ef700f63b9403e8eed015201bc773817b04ca426421b90d9252213542f38f671ed60b7c0828ef0852f01bc773817b1dfe165c2cf85a11dfa3bec14b807f00f602a477b8ee508e2150c2c684d509d239e477a429780de3b9c2cf8efd02f6099402a8eff0ce242640fa83710ae60a6c77a91910eb50a4e84c8e6084e301bc773817f04db0fac77e4269800204d211acee701a211d4000813509de13ec77e85b108b2213c425912c832301bc77380010b3e16840c842159dea2f14780420f82fe3b9a104ceef0ce211d484c846f1e0219f477b8209035e3ba4776820f257908262378ef700fe11cc77e8f010ce2114c84c800103e607b40fa8203025a39440378ee706e2235c3e8412d880204b2101c18903163c92096c05100fe09a4229865f232e10d401b837f21b503fe07f8efd08b20344774803b040611bc7808ef71dfe100410a866b00ce166437d87051de61c6c3d9837f090a166c77d83d709aa13bc27284ed1dc644340c481f305be04b207fc47301fe080e5e981d881ff4a9477d83ff08e601740288eef04060f6c27d84f91dc6102c37d86ff0e36082407f8ee5010603140978efe84130344140827d1de23bb4780818700fa450a101d2a51df60ffc068837506fe0e1c7798ef708aa080c0fa92e11dda3c0433787ac84070dfc779803d070e3bdc9528efb07fe104c2cc41d9a34a036e774800101b64274776826d1e1d036e77f80ed1df203a477382df1dd2031c0008215080201ac38087310ee2036c77182f31de20db418e877d03233bec0a0d17f1df9036e06380ed1df21004774821500d61bec38d80e91dce0b7c01d826d01b63bb4772819125c206bc77882a3056904be777821b025e1c043b880610a1202dc36481f105be0c741b58ef105ea1b444f4412f9dd200ec0638f5900ce3b9c10680e91ddd04a609a8ee2820f080484c91928207352477f40d59de600f41ff8201082616646c340b19dc6061c5e540af87da0fe483f40ab800204ca053c7451ca101de03090991dde034477c80a7002a01a44008f011dea01dc10e9011137101de00091f08023005484c8eef01a23be4030806910023bd41f780a7014a3b8c00884dd1dfa2a2402e821d1dd617b41758e9f03ad0046771801521323bbc0688ef900c201a44008ef507de029c05180a500ee3bf4544846d00ba3bac10185ed00223a741e240779dc6005484c8eef01a23be4030806910023bd41f780a700ee01947f9805d0bda3baa03bc3ef0f2e1e6c86e87052722000c67a40699ca2426477780a704f209dc7808eeb1dda17ac1048a6d00d23bd41f78e9e80d3394484c8eef04f23bac1048f010bd609dc7768a6d0e861ef43c0827b1de201a400081350266135427d82df1dfa1b5c8ca880910360c7c299805280d33b8c84c8eef04f23bac1048f010bd609dc7768a6d22621bec3a190dd04f63bc40688ef9014609c491584d5000601a41fd93991de5019606380d11df2005484c8eef1e0220040628ef508d2008c1bd8ef680af242c969405382aa3b92011c3ef255d000606a8ef51c423c040588efd00ca041c02980771dca035477a80571dc6006c01180af1dde46ec77c80ab03ea000477387fd180a3942000c0ab00023bac03781291ca102ae03280b11dfa008c03b8ee5015e3bbc8dd8ef901aa3bd40008eeb0bde041c02980571dc602ac080817b1dce01bc2a640af81aa3bd40008eeb0bde02c477e8065020e014c02b8ee30156008c0148c5f020205ec773806f2482394462e8ef880cb014c0008eeb01aa3bd402b8ee3015601940578f010bde3dac778827b04fe3bbc7768c5f178a29b477c87470f364b6c4868ef7215e3bca057c0c300a6000477580b11dfa035477a80571dc603bc05180d121323be4777845f04ee04bc7808eed0e4617bc85b40659e02019403b8ee501623bf42a18ef70a66) (ReplayFast.packedGroup 6 0x19c77a846b00e2017c00880231dd6099402a8e51040242640548c6b014e14f2054c01100463bac132909900ee3bdc03f80551ca2014403880671dea08042f390bb1de600f488b40a780e200440118eeb04ca015472882012132000485382df05da3c3a051cef108d6061c0c5817d1dc63bf477391dd09f6169c983859280ef019c77a92910bce008c0338ef500223c0403b8ef100e23bac13280551ca2080484c90d909aa3dac77184ef09f63bec77e818b1dfe100c38c407780ce3bd41c3846b00e2017c02a8e510022008c775820121324aec77690ad2522179c03b8a6d1ec23bcc898803d0df6431c1fc8efb09de10dc77181891df901c60338ef500e23c042308d8680e3019c77a805f1e02118477b84530022008c775826521320154728820100e202c477892bb0a2e4362038c0671dea000409a84fb1dfa119c7804067800201c4056806680e3008c7758e5b00aa3944008820104ca42640388efe80cf028c8f880a708ba118c77b80671df9029e00880231dd6099402a8e5104024264052ce5b0201019e0338ef908da015472880a507c63a5c3d88496814b00440118eeb04ca0154728820121324f2478040a38022008c7758055014d019e00880231dd601547288c5d1e01008e0118f010022029477c82811de209f47768261213201547288eff08023ba403e80510076083412581a900ce1bec38187490ec24ac48bb80a3052a0d3432987c8814b008c13e8eed1e02004484c80551ca23bfc10d866d1dd2456405186390c761d7c77b86ff18b648f47794077aad2316a011c05d00ee3be48a08ef7014a008c77a40a580ee3be402e846b17a60312011c0551ca23c2477f837b0022426402a8e511e02008c3cd87052ab101de02e801105063bfc00a80c500ee08246968ef480ef01547288eff08020044338821b08ea42641418001014a3bd4239846f07a23c0433e8efd1dee2da40f281df026e01dc09640a59a5a0042051c2630145004677780111dfd01de0c48ee280d30fa46ed406588ea0fd4218859906f2376c32786fb0f16103a012c73b0e05004602a8e51002a00442f380251dd6076403281051de9019613c80551ca203fc2a040259222004600880551ca2017c77a83ef11ca004402f805d00b61364a34801100be017402a8e511dea0fbc775805b116a3b8a008c0551ca20874780801500aa394403b80111dd6180403291ab018a3bb4034827b00fa29b4778916122621bec03580551ca20fec2018ef31df6475480092d51df9004603b8f01002a01547288001234a114c0128ef5014a3be4234846d1cce3bdc77e80cd1dd202a40998010819b0154728807f07de09e40f282030dda03345e140a581a202a4774402588a609e400a8001100211cc1e683d11df23bf4052803721b6079c01240a580aa394413c801510023be4200866b01a2376c38187050f861ecc31b84850d8e165c2cd901880ef005402a8e51014a3bac0ec82791dd201dc0548ef5100203fc77c407780aa394403b8010825344340f640a980aa394401d92451dee11a44798ef8814b3c0400a80551ca209cc03291ab018a3bb40348a6d22621bec0528ef508ca01c2052c0551ca21e3c02a8e5104de019a032c273002a015472880c308a601940388ef510023be4335812b034901c61f786ea80cb01547288001002201943cc912523c604ca02ac0551e0101be7818ee280ab3ba477f806f0bd23bd42f58eeb0bce015403880b7036207b2038ceff00aa01bc2f385e91dea17ac0388eea8147092c14c407180da4ab4462406f81463be477f806f1dea01540388ef307c201540388eff1dd207141098b6526e62d9a051c06f1dea3bfc5dc8eef01ca19ac02a88bd1dd2084c319406f80aa3bfc05180b908d611bc77c8ef700de22f4779844b086a4dcc0e283f31aad01be0518eff00de01540fe92ad1dd501be0378ee708e63bf42358ef90b3e015405285af171d02962378ef708d63be405c80551dfe22f40e2844b086a4dcc5b940a39dfe028c10c80a31dfe005407291a503fa3baa051ceff002a028c77580a51dde03948d240a580aa028c7758e5500de3b9c0528efd01523bc40be836f03223be422d812883230154a1341299dfe19b414180551df219f444488870fa102a677f866d0506015400a806f1dce0a0438f81eb1df219f47a08e6308b602a2052ceff0cda0a0c00a90c100aa01bc773805908ce05fc0528ef1050203140f580e71cc63be433e80a991120dc43e840a588ce1b5c40b86650f421d6a051ceff00de3b9c2b98efd014a3bc40548eef0cda028c40b40a98ae63bf40528ef10dae01bc773817f08ce3bfc00a90c100b203948d58eed14da31ac3a1874701a21ef43c28ef90cca1efc334863b093a3bdc2cb92231d0502962338eff002a01bc7738c311dde09ec43b40a38ebe45849a68ee880ab3bfc00a806f1dce07d40548eef043e3ba47758055014a028c0688ef91e0217ac9a687430f0204a4400827b1de20b9c1b683590dae09b2094c1f501523bbc774821f1dd63bfc00a805900aa3c042f5934d0e861e0405180a501ca01bc773800117c604a48d588771dda09ec14e8ef105ce0db488d835706b23b9418f86d702aa335477e85430c9504a677a81f501523bbc774821f1dd63bfc02a80d11df23c042f5934d0e8e1e6c000846908da3bdc77e92db100a)) (q (ReplayFast.packedGroup 6 0x3bac07180071dc6015472880090006002c06380b700023ba401d8f4500c63bb437d81af0e36015c078917a8023000c0088f451dd900460088ef1001e3bac07180071dc60154728800b018e00040d780571dca40448c140118746000a007c56d00050026001800b01d2394c7774003801e015472880091dde000c00580c71dfe3c0480080111df61d7c2019192801f003c00140098012000a008c00b018e116c7e392bf16c1003e02a8e5100120044777400985de002a001c0e3000e3b8c01e80a900164afc01e800f0e0a1ecc00480131dd6008c0018eef018e01547288eff0ce210043ef8d48807b00240098eeb0046002c06380551ca2014480891168047000403e807b1dda3b940d780568027001c77189151dd2069c00986fb22620bac0e940139dd20154728803b122a002c0638062801f002c0038ee302f63b9c95f81891dfa031c02a8e5126b601ac7798cf707fe3bd48ea8efa8007001c771800b01d23b9c0bd80ed1df2031c05c80551ca201443e491170df6000c01e806b227a3bcc1f484d523ca3bd2004c0071dc60154728800b001e3bbc0748ee71de2031c774803b01c6207c03180091fe1003e02a8e51001e00461068ee8801f01547289011000e3b8c778818700aa3944028800b018e445c7748ef100aa394400480071dc6061c00580c705d2049c894954a801b073c17d4007800e3bac05582df0016031c02a8e511dd215b4907400780aa3944005800701d23b9c05582f31de20db406d81e51dd208444a1400784d2001c77a84ef1df63bbc0078eeb04ca015472882010016031c00883ff1df2003405787310bce48da008c269000e3bd427d8efd09de3bec02a8e511dde003c77581070e5e1ebc0068ef908b2166c081400d84d2001c77a84fb1dfa13bc77d8eef001603ac773817f0b3a0a4a003ceef001e3bac13280551ca2080413484d5000e1bec3c89131001a396c0ea8013078d003600386fb1dde003c775826504d2135402a8e5107da3bec72d84eb001a3bf2003c001026601547288eef001e3bac100826909aa002c06382df000e3bf42758efb07da01aa003c26500aa3944100800b08c600440bf8ee7257e33dc03483bf000e48643a340118016031c052400f9dde002c06380551ca2003c37d8e6a801f003c77a80551ca23bbc0008133042e0bcc778826704d2135400580c700a21e4477f83ef002204bc77d917f1dfa118c10193b88023000409982690d8613542f381e5001a0504783400f800204cc17882690d86002c05c84f7243608da006c4630f22002c06380551ca201441e483cb07d2003495f820f0f91002e00080671dea002c00784731dfa062477181350016019c77a800f08e63bf40c4806f1dc5003e0338ef500aa39440118eeb0016003c77181871de2017c95d8eed00ee1bec8989214801f003c0298ef900e2019c77a801100463bac13280551ca20804000813705be01dc37d913103a6075c00285e71dc2473477b8ef300ca3c0203bc00f00a63be40338ef500aa394400880231dd6080403b8bde801f014c77c80671dea017c02a8e510022008c77582012132003c77892bb1dda01fc2f38a6d22621bec05184ef23a23bea051c0231dd6019c77a805f001e3bc495d8eed00fe002c771818103123b9477e808309e613a417b80c480ff002c0298ef900ce3bd402a8e510022008c775806f1dc6062477e84e91df642e406a406f80a63be403880671dea008c775801100aa394427784fb1df63bf41ff859b020e1ebc081400f8016019c77a8187031601ba005c0531df201c40338ef500be00440118eeb04ca015472882012132028c776800f1de600f41fa8077232e1bec03f800b22623bdc0e9846f25760b9c778400f81463bb404280531df201c40338ef500be00440118eeb04ca0154728909900a20dfc007915300fe3bdc23792bb018a3bc405380d721b1029e0338ef500fe3bdc23790b8801f028c776808500a63be40338ef500be004400783d5257603141e980d71de1003e8b0807100ce3bd400880231dd642642378ef700fe003c1eb85e703ed003e02a8e5100a2004484c807100463bac13280671dea11bc77b807f0e1a1c9c10080c301463bb40538ef1015a1b541b3925f05be0c7c19b81d31dca003c0c68144815b135400880231dd6099484c80551ca2014403880671dea11bc77b807f0e2a1e143e3820100a63be4780866f22ae09242398efd0186028c77685770cc63bec31c84e509da0902053c01100463bac132909900aa394402880671dea11bc77b84731dfa4b5c3ad80531df23c0433793588147014c77c807100ce3bd400880231dd6099402a8e5104024264028807d035631ac96f91530bce1d443e286ff00ee3bcc1bf929107aa3bdc78080c30c7619bc3e882390cc60d3c8ce8ef080ef00f41fa8dda80a7019c77a80551ca200440118eeb0402426402985e721763bcc01e807722961e9203bc0671dea11ac02985e707aa0dd4aae80771dee3c0402f80a701464aec776863b00e20004409840f0a6610bc8eb80ad1dfa05fc0c28ee71dca05a40a740ad89f6169c9b740a982f63b9a029c0771dee3c040338ef508d6017c05380a325763bb431d80231dd606ac038801104ca01547288201000229b439f874722761e8c3c282390cc20c7c3348499085e1044299813f00a5029e03b8ef700fe) (q (ReplayFast.packedGroup 6 0x1666249867e8b170d3c36e45799b160c5461641838a5e08920c0c1dd044105ee0c1818102f6061c7be41838af205e40c18f5e8af355347ad4577a13a19222bad0ab223a0bf22b9c50f141510de21b8ae90ab636e219ac335108911666ac8d99073636fa218c45908622ac22b8d4091022503a013c0270c81118623090d08adb0bac7ba44bd80b2011425e454d8ac2157456645418ac227aa29ec97112ea25b44b38b0312c514eea25855f0aba2baa28bc861200d141625484b7023908569e289e8842708541094501891a1a0422680df09ff11349a5844889f7154458944f98c1a16dc83b44f3883e48ea277d57f0d2649aa276c60d0fa61e7ca2e840488cb17340dc44538a9e261213ac27508ca114a12dc25b0bc64a2c32644df8d760dfc2c583d484eb119413a83450682137c53e44e99c1600d42e6932689cb154455d44df868a119418a827515050a96152867a89b70d9413d867e88d711ac88844d58b02111a240cf0b10f111962328341068a09d49418480893b26042af891c8903120418a8485944a155449b4481923a15544c2445f8d86117a239cf7f137511be312862f19fd119e5af862316b511961a0834504ea4a0c9a184638aaa271a230d02f26e9117e281826d80f60a04136445b8176382c22d44598e1e10c621884591591116e3619123087911661a98a8a8193032497644578aa22892223d003033616b213ac345067a111c80692310af64d8c2578341115e1b0c93b931f108a09d2086ca0d126e04344c844558a3e0e3497d4447888e114e1a29363089728c42ad8936888f112c22383450ab62482225c9c9088f0d0418a8987062a0d141a0855b123910de2ac856116390c9e1a58326886b519c57f4431869e0d2c5504425a21e5132209c55f28c110462088f9d0cda3efa208c6710cd63e8a207cdb70abe5192205d169268e509c22843eb8bc6481c26b43cb895e0f2c2a243db895e161c9d886bb2462140213ac27506010f36aa2925284cf099c51643cb895e4a5c91884fe87934274a8c43c7877e4c7a1e2c14d20190efe2759231252d0e8e51c837b86f626221c7c8ed11dd0e36806857b11650e1e1a7953286f70c544e543798d2a1a449eb85fe86eb12942b784de86e71a8c34e8ca486df1aa43578cc8841f1a9410742018c120802184c30903490da6353947a86b70f9c43e435988364eea1a6c69f0e690ad601782b485370a6c983433985e60412083c279020d0cb610f914c864717146c2431f8d7e14ea14bc6c7052d0c7635d858a85ef129cab842f181c2111a177c02d25990bb687594f685b31b0c1c642cf859a541215ac01b1a790a6e9b094b8853320d442f42978d3a384a14ac1f71b990a4ea7794f084fb165ca5a42738b823122138c2cb27c509be311942e84db1a3c9da406f80de24041f683e507be3b12037c06f04da0fe41f88ecc84db41a41ff8ec280df01bc83540db8d1a1a5406d4269820a4c1a133d423139d0996254940a82df152c0b7844c84c70eac58785dd0d26170c268925d2851096632a81fc84a314bc940424b83ce06e2120c3c1211108f69498c5b0c81075e0eb84cc847312ac03e94bc846f1b04a3642358b6e4a1a037c06f20f1087680184990b55086e14686110caa1fec6ff404b8772012c226421983864a7210ac2151c8e196472542158ca2195472242139c92393c3278e4c80f3106c1d3844e80a301e40289148841f16ec32c85f2841b169c7cf42098d7a544a101c41f2b1612dc08e804d00924c62100c5b71bfe0a9c9c441fda5fe19ca0fbc1f70a2a27fa0fbc9d90a1e276a0f5d3d52902280a0ecc4a925ea4bec28f857b201a48a4ab880f925820e0427f875d24621414164949f2521075e85e85aa83ab140c07b94d682530bfc18082810251074e14081f2838b1a3c26386ce83630af440141af8b0e12bc93241ab83861f343b282d90bad069e01e869324d903561a7916a81a3034406a41a5861a25ea0d0c60d078242120cbc07d0b9e43d400e811a832312a420f958b09a1063635c88c2814b11c4052418980be4fb20c2c999061a26fa0bed21b07a505a600e802f0239053e05b819a828b05ec8af4141809a47a209fc931140e04344c54137809647a2097d44f025b4554990412b8ca252c2083c21f03d904161408360820711a421241018166068207fc233281d03c607e941881d714541e09471221103a631f87790649038e091918481b7486c1eb40d798ae3192068c2071161000e00193ab01a2188c30b8e3c81a34eac0688e4281ab22c410281f91d1d03462e893ab298d03360198a47048902c620f864a815f09642eb40ad871e10aa055c3ad09a1029e05391810d422842054c33b06c9029e34e8a26814b0e0421640a3851a0dcc3c4867480ff15746d4407d8062007c08d4007800e3c8c789824b1e3501ee347869705fd01de1e085f680e351542dd948480df24041fa8ece80d712a434e928109a21424034c39315c1019e09d83230a96101ca4e4065894e55fa031c64f0c2619ca02bc2332ad9015629784ce80a700d42e6823d007b107c3264023963e157ca3a40218892113c009c0e10131004634a868d05f9003e17d93c3292e1b0c88a400b8c9e16ec0104009915623541a883531361001e003900f049e3f6a003c251049a3f32001d2c925964e8c6c54001800e3b8c0088fdd001e) (ReplayFast.packedGroup 6 0x4c4281c0350e9a0e9c2ee446181822a0400a84610a0620642ee4835802a1cce2f283a70e6520c636384670ece14c240fcbad1799206e244868088c317042304819a17619e2244c4910912031240bd37708cd204e87a80fa8c171d842cc44678c16119c51a861713c1182e311860b08ce278a3d6c7ad14292046503850f142d202e2ae8ae48d93005436448098ec243f40624807a1ea363a402c315188120062b38f548f334e7c23887fa8c4b1734324426f84de1894137879916c91ffe0db864a8ffb49f4aa3939e8ff712a4ac547f38e4a1a623f6c0b90b211f7e25486988fab0114268474f8e4a1d3a3e9c35f0189152625a84b7084e05342a442ef803e0bba3dec51512951ebe08c87ae8e3b0b249e1871d21e104de22481370899119e3de84670632254431189448f9315842a98af08f870bdc3e4446faade133a233c46f08cd1ef63e187bd03ca0b043d9932b275218023e8c9cb0c4626fa3e4c3b724211f0e3e187bd0f67079436087b28f8f260428789828f8b287c2878a0e8f870794360932b0f7f17fc30085c723b51ef636394210c460dea3d9c2c106760bf48bc822282a703e40a947b18ade4da23d7c11300691eb62878a0489ef13dc34c47ab9a824a546a142cf859e544a3d4c1dd044d18ce67086328f2b2acc2b08cf8896312c43ac470d8e4a03ca385c70b0e191c4e531856117b919c6338879515a11536389854d1aa51e96546855f18e9075e25381d68f47147c90841d7a5f6147c0eb47a184661f8a3cfc651299117ae2f58acc8f3706d412247998c3235da29fc539249d056637186e10a7e056236fc5c524761ae436f4797894e1d623c9c79312451e562a98aca8f231ae43ad86988ecb4d7c3c887650f27156c4ef47918eca199c35e855526662772333c667137d1d963b289228f1f08cc92743c78b0e0f1a151c29d054603123c5ca4707a63b2a3c4c14f14b61b9a3c2c0b903351e0e20f92f08ecb4d7c3b2478192fa0c1c4cc477f8a4a43223bec35f260d1de688e86e88ee3089c8f982228edf089c44182228ecb0d0ca1046898d261a223b1c22310ee089a312c6250c162d9a2f5cad70a1e2b3a04fc0df013d016602c85ea8c630164318450380b2140a2f3c0590bcd13a602c84e888b7016422d426380b2098a3b0c059287903c602c80f08ebf016492c475b80b24e6a3acc059297d1d4e02c9140887b016421e475180b224223a7c05918e11d3602c925a8e970164790474980b254b23a3c0591ac91d1602c94dc8e870164963473f80b2382a39dc05914e91cd602c88c08e670164930473180b24e72177c05905dd1cae02c92ce8e53016454440c580b2031201ac05900691c9602c90a28e471f943ec472186ba482238fc5cb29111c7688a82fe8e3715fc93247198afe1c5c6e985488dd7107c058936b036e1a3437547158dce1b84347868d0d7a151c9508648878f1aec1e383da8e27157c2ae8aca8e1f15fc99985ad0dce1a3c35e864925421c5a386cd610ab62b32385c55f0aae2b4a383c55f1245130626081aa8e0b08cc0744703861e340a380c30f1a011bfe35e93328df754a433d46ed8d221a5416286e321e61922123c2470dd709fc37140dd891a516c2d9841501ba467c27f801f21ad13c62e284f08dbf4364278425384a63d1a36ed2572991094e12987d4853f01644619251053d14fe13f81b70a7e553a0acc64b02b21922364c67b0d5219e2357c4092625120e02c86790cf63d24241864723ee1a3437146a980b21af499f91f70dc119f676590bf247514fe347853f0dc119c62b085551aa9014e1d283ad00a50cde058833724d919b620f803d2aa215220cac0590bce065401a45ad8d1a4cca029c059076e49b40a5805288ff1a640bcc059238d05662e5847e821f15fc2d6404b809643ba079c3a50999034e07980d302f205641b8810e8cd7501431492c32605199e4f4830f1331197e07691a487433c5c09a43778b763512174c377074102fe1f18fb48137193ca31405f8d2e134202ec09b02ed016641e805900be4aa402e405faa6a217202ec831107a016418a885c80b34a6402c405b8b6e0f042ea929b2711016605f935f06ce017c02e805b0cd6199c174865f00b20fbc331cff91edd016602e805b00b23a541758e5e85d3017c02e805b00b2198c17482e71cba0fbc7b14667817e4d7c1b38667035a22ea335c667035a2382333c8410d9a1acc35a88550c1a199c33188368ccf017c32f904d078222e2332c1ff1d09198e02e805b0cc30ba41738f688cbf017402d856d8ada3ffa32ec64f0ce5196e9b5869324c9189e2db86090ba9186e32d861b1c7e189c6c0461b8c36183c6bd465b96d62e6c3068b9e8caf0d6c76c953120f5194e7c082eb1eb91916109906686b746841ad8ed08c73052c1a344778ca611dc3394637a0ce414431d90148c6b33846f186338abe2c5a318c0830189094e3ac82528c431884a6293a71af218bc5cc46218c42362caaf8ba68c434e949d3862116d517ee9bb83b88bf338dc2a78e268a7f14fc23895148bef0ba482645e99f423c8c0ad8f848a071b0c28193750d2e17a22f6c2870522302a1b9c6a106e517ae85184d08bd3520c70d45e7896e12d401a45d78b8a1a622cac6e30b29169e5d38b47051a2d8a2d0c21114d5167e26490d28af315e4681459d9482166e4e88315131d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ee701855f166d29e6507855f127129d668b855f157129765de855f14b91eae1c787aa8de715542b08daa8b0b1bcc2c24a6d861e247c2ad89a294d74a4c44284cd09a6298e25587ae94b728a42ad892e94ab156c592416582ca16c2525cdc30ac22caa502ca050abe24ba523cc470aae30e251dce0319d6349c9c58c009457449c51b48fb8062109a45fc8bf0ac223ea513c55d1249288e4538d268ae715cc50d49db8aaa364a433c8670aae157c58c48679bca156c57b480b93b6219c40548f191e22be42ae8ae691e3157c2b08d9a9097212c4784a219906158454c4a07940e2bec2ad8de8940f155c2af8b1c93e724bc2b089f291e336742b08afa91d723ac478422983e208a24ffca55168a022c5ba49df861e34dc2ab8d1c917722ec4ef474f8d3e1d3a430c69310c21d324f3c911061e21024efcd9715e9276e4338af6908b2114a5249bd9666157c6fe49b9985e30dc2ae8c32932b321c2ae8c98869722942ae8c871a2a0d2c66f4975935e0c3c4ea48b99172265a4a9c95319021574646496d995e155c649495783be4d524a9c5590aae31f249fcd3f0aae349a462c68f2981211618788450ab6231248ac91515fe157457649158abe15846d04911a892157c5f3490d921a0c3c487c99d0abe247a486c6c72ac6242e2af89c291e72a2c2af8c629197103c1878835906a32342ad8a909193156c2ac8a4a9177157c6c848a7914e2f4245cc9cf12be015c4d848a7999a015c69048839996015c6884845951e156454b4841908231f42b08a909083157c2ae8a8e8e0722ec2af88b88e0334342b08abe8c6721144538b7c8c2318cc42088cb0e02184438188f28e0321044658700908318a43198617119603e4660830f1a8d1c1615e87048e0303e43808c788c6703e43e888c9068618ca40ccb230ac236fa3a7c6a10d46327a319c633119200543a78b0f2a5e2a043a287af05b918ce30b88cb0c66220c4058af68c67185c31188cb0d8e511420786330bca206428c8531033e11847dd8fb723722102319c6331bdd242618789cc920315ec0eb48fd8aa6156470b4459872e1162479c0f918f2184463d48ef9922157c54d48cb919603e43e848ed9ab6158456a48e595b215846ae48e193560c3c4e848d791ae2ba42a98b1091af15842aa8dac866b15fc19a86e4807f00fc9bc8ec307e63b3246ac943061e24fa468c0150c1523362b0855518fd232e9bb874e919303e4a6848c58ac2320245fcb0b0aa62b8a3a7c6230e9d212e2af855d15d121162af855714a120de2af8557164120d62af9476902f23446a14801861e272a3e8c6c70ccd1d3e07c89a5061e1f42354c1e3044518be647855f153115e628d8a0488cf1d6c2ff43d186760d8a084c3d10c0103e623380f9118a200207cc46724aa15e408486bd08ce1b1c40080f926661af416082dd06861794026811d01ee0bfc1af8341002a212c29687430dc216cc8cf841481f32114233880105820d0c08485790d8e142c29586bd05ba1794026811d01ee1b2418080f9068205a419d82450bbe1a4c40b884b01b61d3c3179169219a4e1405c93308c5f005411586a90c5d1d3e363854b18b64a2c317821f1e2225b430b861117c918be3f5937b13cd09f613e8bf70aa2300a305c60b018903ee07d811c8af320dc233862f0e9e15e446288be8e9f129c00a85bd0e9d104e209946f14f518be41b862f08ce15e408486c7117e212c2f288350a62160490e4837908a2324084462f88ce18bc42245878b0e4c7a41ac3a7106a18ae25988308af320dc315810911920b4c18a85790c2218a468048c9802a0c743b0867a906f18ac41b48bd86be4cfa315c467002a16f431584a70e9f09c43a785dc8c57119c315862f83ca0c7c9b985fb008e089a315c62f0c520054084829b062a18aa317c01502120a6c45e862f13cd231693785e51096132c27748bf918a184461548ab8e4a1332084c8bf1192042445f88aa9193184431489e2917f22fc63b846691832304a4648c5989e185c61648ab9476185c4f345798d8e15e430b88aa918351542b29548917f042440b8614917b255c4a248bb96de158452648b98aba292a45ac5c10b861eba459c68d0d2a1a4c9a481289157501c627461591561b1c30a8b690c3235fa455c62f0c52185c5ce474f961e1d3a315cb5b0c56340a3a7c5bd07621d3a44ed41b1301042633c846702121b1c00b848d10961b1c447c439111315849a148878aaa15846d448838a9a185c433487d8916031243bc36524e9218608884d090bb159c79d8edb1ef254dc7c64857a5c2192242acdbb03d9213e18c891a8213119c084880110972a0400a82c10bca177c16e85c10f5e453a400d381102e2002420c3ef1cf520c636191c088c324c40c78a2a85e70c5453c413f802a17942ef83b10e99042640b846108ce211436380171062067c9e2810908ce2a04060813f01ee445401883d70d8e00542f292550ede21048c381e105e64f5c244942522d2087c12f88cc9003185c281c98b062a273209fc0150a05042623388450bca177c3b7952703c202a423385df2a4e21142f2876f03c21a54349881708c220d43638017106213bc9e2811f02120d940a5858f100204fc30b9380908b205c41b4841906a20f607b926e906f20dc30c862f13c520de4a2861712a51186418881708ce005454080c108c2) (ReplayFast.packedGroup 6 0x9e40f947b3861e06c23d5c55f144d06c698b82e30c221b2c407931729a204bc0d88c630abe0d0c3cc41b1921216ec4e189c5094606c43d54789919a50e239acd9512390b8e17185f186865342171c7350e9e184436588150fba1b1c333879905c620e42f88c6d18de31941bb85610ab62384630855518d2319c24684a9082e1b9e3b0867e8be31e64a68874f0c22267c4d489a70ac20ddc1e085bb133623842f8865914da15544d7848d067626846b1857f0f11138e1a094d085c7534436386670e9e1844365880d0f6e20543ee830f1212273c4e285bb078203ac2fa865905c60bac4ea86f109c612942b289c70dce4e7c3208139254243641a08f6d12be08cc3d5c33b13611e6636395628ec749ac44588b526ad1d6665d8cb719720ddc64e461b925e50b44e5426f84de186a1b7c6a106dd137e26f94ca86eb1a9c1ba43358d220cd22cfc48d08a10e0e1c1859e8b4300ec2d042b580620ad216cc03105b101c632c807081d7185c0754619902228f206cc61901b10dde35583768e6b04bca6846f3809241f2354c9c30a3626fa287c9b30a1e26d2300d04d1d7e0f8c82144fd93ee158449942b985724c8427e8abc8af31bcc57345638ff6109c0918798825f0d04097429d853a088a19ac697066a1c5a1e7c39b073227aa1e5c6b90ac504be9bb812e84d31a648c484c9229d04be09782c10d82079417e826906760dce1b291790d5109a636081e5265618049d487be825f0cec1e7812f079615e4134944506c60dcc30886c70a5a0a5433383b30d9641cc82f8735101e0e3c3e68759073631f22bcd263288a1b1c3338611076615e439a89950d3a269498d880f0f9a1d6463e957319091d66308855d07324c8464947358c221a8c365880f0eea1d6418788a70aba1cd23acc3630c22205c1a593eb147515e61b185790a3600244f5839920850f3e19d83ce8e0314544e2440d894e4bec17b81130eb10f3e1e5812f0d8e0f3c333834304d21034380944514421d8c5498a9d151e0e6455447638ac2266a380d4450c220dcc20686cb101e1dd4187870108aa1cd42b0839915c22b0a39ac883179d187622a88e30862158444144559592158468a43cf8d7e129c87f92fb08aa147c0ea83cf01ba1f0a1e5c33b07961844363826906c64f14297800920bd0f2e169812f079602cc0d1886c87970d0c0978a6d294a2a0c14487610d021aa42444269a6561ae413487be825f1cd416086c103ca0c0409782bd0ec60f2c3d982c10d82079417e835f0c391d8e16087b310b62b2a39ac12f11c1171e65885571929158e3ad87f287970d0c50341638b8e5222054c0bb015104be09781630f650af641e81348313379c2ad8af8825f04bc0b1833b0d8e199c15e81f512ea18440c4832b954226a215ec515143e26d44cf8967142a286415e8353046619442dc80e8851f37d42ab8e2c83134c6c40787e50d3a4f9c32892c5071e238ca58828f21520a3411992b2825f04bc363866702c6062419d832b0c22158c98d880f0f9a0f2c4d289a91fc226721e5c6110ac64c6c40787750e6a0f2ca5b8551295e403409d9167061e335a39ac61126362034852869d061e1eaa2b1c817135e184435186cb101e0f2c1878d4c87971dd43e68fe114450cae28d8d6b0af22fcc4ce89b3141e08cc35183530ca21f8a0c4c6bf21fe147c25392fb05ee133408981d503b206244158555109106260c48758825f0d0c0b1812f067618443638519106a1a8c365880d214a032ca268531154a0d641e5856514f20d4c883412f86760d0c09792f5159d04be0b186c70cce04bc2538611159e158c39a880f0f9a0cac422875506b22b4a39ad40526361a8c5368c728ac718441c7881727ce158a052d0e7014a141a195c5b50b8e17242ea87af10c904be25386bf0c221424a86851d11fe49c423789a312d628b45148a330726044c0ea8651262a04bc46c875b079e062429a82330fbe1cd44db416382c60cac0f282c10d720c0441e820882c70cac16086b903ca0bf41af81630c3b06343b180190166433430e416386560b040f286b905fa0d7436381630a620d0c56a416385822b2c97a816313bf153c424432b86760caa3d3c7a70abe154454a47a79916155454840ab8d2e52f4055456394aa38a2195cad10d720cac9998563068626842aa891e8e772a642aa8ca88ac71ae4568832b266618443b2840d06861cec35186cb101e0c3c2b185b9138e155455c8aa3094a06c239dc30f158615546994563957e1554698440d8a2a267c18789c486571d9430886c7156614bc39d832b12da1a8c36588150dee058c2ab847d1a424284a3f432b8c220cac29988cb02ae103423b85630aae26722b1cc9b2ae6323223bcc8f0aae32aa206c6110d461b2c40788150f9a1f9437b847713be16e49908fe1263a0e54504947f249e10343d3856308fa42844e1432b8c222a3413e86a30d96203c3e687750fca277c195949115090cae7f0832b15351cee1a18acf25ea12a494092932b1a11bc089873b07021d1256ac3db01952b4e055884495a30d0c56840ab858a1ebc055874495a346048d78acf94da2a0a565c4a70eaa338c16e85c70f5d2ace28e816295430c3c4e74a23861e288a29fc34f27cd0cae15e938b04660cac29f8d18941351fc504823315370c3c6664a8d9bae155c6534a89861e270a542ca851bcd)) (q (ReplayFast.packedGroup 6 0xfc20187ea88f3125423c86151e72407484590930c7627fa30ac61511dd24ce4ed8f3691cf4234499901e8807132ca5943fd971a155452b43f7941e239c20183f707fa3b1247fcfd727064e1c47f49dd942e27741f183f5208d285e81e8eb307d240e2477c8ef174d28562e284b19f9212c401a4a1387ea0fa48154a118b8a1d52507c8e7141e0fe41f88ed8941f3b241ff90709417146c4a448939d26001c4494a099ad625ca4fcc449252200fa23cc9f908f211f45bb49f9972211ec5b849f792b214744a749f19d5a40cc1f4903093df16f445949ed848606e2473c8e713da0fcc1fa8edc93db3b5c1fd909093cb02e427f491fa0e63f5c48f8edc93bb3ad41ee8eb893b70ffc1f48f3493af275c517847b13e1276686c926691fb290430f8a3891172874512856f1485085647e82148f7b1ef44ac47078e0e222a4ebc47908fa27e24dbc3a51ad21eba47ed3c511f926d684d8dc91c0a52ec71b49b3923626762af8948932b1924325808702f1239e839906f08023b1a46fc04d01f523767458feb07d23fa2463c04d0771224e522855f167921a647388dd118e224c434888111bd0bae4ca82eb05ce3dc24cacf651ff525d659a855f1c0125ae8398edd1fae0fd4aae9090926718ec84b49258062007c08e491f87ea42b48484025804a072a486c4951e861cca484c0c30b29240610b8211040a3f12470cea707ba3aa2383cd8311c1195e38389d8807f00fc32b48ffa7063ec21b7ca1d14860dbc32881fc91fb28c42888a1c91e702e486648ef8c262e7a382ca1712ce267c4da85bb0c9e1c12391c3770e4603fa470d3ff1b1923361198bfe89f7157c27d48b98736128c50948a7943227942888a2c911735f46c448859bba155457d48478e9a1cfc9934843908e145442148618762045493e479591160eac43040a78ce2029c44287951172229c9fc855515d922e66d1855515b922d6ab2842d21ae1e14a2f488791fa36a42a78db4910b154c2b08b1516024fe45864795910e2b9222ac4550f2a22142b08ab927f22b02453cdb11aaa4fe46d448859a2a341c67c93f91a1d220e4bf855313091f263e489db15b5076657f85551bc1059697d87a3245240342bd81d918b60592432c8650ac2154c534486594ca15545f440a78d42029c2aa855315b91f0e3e18d090aaa2ad2424ca4f0aa2293241ecab70aaa346241ccac90abe349a36ec7cd0fca1b74990482b96e2158452848178d3e1a846954813a4664ec420d8147006920461b586748fe7194432c8cc082e305c404c848f0b651f465de85571781017e02f82dc831306242ab855f163515c6119851b0ae113962af84e48f8715842a98aba8f671ecc68285591a351ece2ab855d1a151e9693481710b3d1e2616382c50bc60e9c1d780348eb34bd444245eb8d8e2bbc28a85ea8e772bbc57b83c115991aa65d78557176517c6609855718290cae2af8aa2813712a4a84939e80d30cac034809b0be2267428d89988be3026c03485090e761aa4032899b0be2158448f473b8136265c36389a50d5217c448f94d1052604bc4d38a6d0f4646041c989af1b661554203922913411aa604d94fd00d1026e187809b0d5201a204dc30f0be2026c49094d10ec615844e044e389c614544f685531421138e4eb855313b9026e187809a86170c2c2b0855513dd0c2e49585531249026e27186111396026c39d87a323020e4c4ea93210f960c2c3b9897b067622e204dc09b00d11cee0348701137d026e4e4851d137d01a6034809b29de265a04dc06901351a8e2de87548c5f282c2af89348c3b29242af8b5c83ab0ea43a241b1a7e6270a04dc6c70526026a0b3c11502221d3204dc311128501a603489a900d206c430885f10d461d640b381d529a204bc317861d102a1e2437b809a8c5f18bc3b188f283ab01a40b387590d4617c40d8861129a204bc0ea861d101e20543e686f70e76026e4778a5d01364cd454f41d5836201a42f887a50d45059e0d885f10d46059ca22806929a2177c349868d1082147c97d82f703aa044c139462f95161584630416780d21d6435185f103621844a68812f0c3a203c3e6873b108218bc3d3833b264215ec80683c50726517c00d81670b3d1e96545855511e62404633473b8f460e4c99081d90e751e2628f87a300ca07643c446a380d217c45368c690ab62a2a30ed329134d01a60348aa085c743d4a1841d790260472034c0690be22432034c30f0362075c03494d109c61d8c30886a30d96203c3ba812f0be22744171845527ce0cec30e475984ea06c20ebc30f00d253442f881d7081e511448841d7825e177c2e0868d0d2606c43b194a50a3e4bec0eb902f03a90b8e8c082e315051d3e5e88d231a3e03fc66644bb88fa1972034c5f100d212ec48640699512534418786a30362184440083430f32161c03487a28b0f156c4e442e38d76161c91a93b0836306c44d48aa103630b8c30886c7036214b43d994d1025e1d3c36588150fba1bdc3ac84e30f4a1fcc40888e106ee269a3d2c6110bca532c84083430f4a1f0c64483c119211d6630894d1025e1d3c365880d0f6e20543ee880f0f9a1ecc17186c70a5a1d643e8899d1fc2327465b84a30aba4414641856528b611da3acc74f0fa21d64697899c902331e45dd809b18f51fce6508c9f01362efa3e1c8410abe155ca228a968f7f) (ReplayFast.packedGroup 6 0x5c41e4844c87e34ddc0438c5b07020fe426583f1228e16ca1fcc08705ba02ac19843f189961ebc2d981df23fa08821efd37701e200e487c83df00be1e8c19d806911a60d0c3fd83c900d21124a6743df80721e8c9bb90f9067603c403488d306820d8c1a190d907be017c03488d306c6046428390cd278e1fb21efc7a313ba0f2623a836f947e18a41b741eb8852089409185a3273d078e3d384e4833b0fe41ef8eb481e30cec1a080f105ba1a442e283c321561922078d25501e20cec2e283410686067406688c70b8a141c0f581e306431d5411541eb8a0e05862188160833b03c41a190f913ce14ea0c7c3cf117503c6078803925f60cec2e2834105ba1a4432390d909e103c608c833b068203c40ef877082c31d54283822081e3171432490ab047e548c05b94fa814701a470e403982c235a401c82dd0d2a1e24051803905ba05846b480ab01e21a4419d806906c60d0c41e86cd090103c6034834321f2008a051c34302c235a401c82dd01561a541e486468073149c0ce8069007203c419d836306820d0c05181ad0426234c51d40a383d614a4051818f0d9e048c34789fe833b00e4078816106760d0c29481eb1255063e1b18a28807303c4293816106760d8c1a0834303ea046408991ef14f2056c0048793031e532c26580390ff6316c1f48a33114e38bc2888705143500e60cf81530b1e0fc42b382f10071063e1b184032aba54ac091939f031d056e39e9385219a141c22680b929460e942648123033903c629382db02c20d041a1833b0c8a056c0d686b5028224940b480f10b9e1a6407d84af0de503c628389251aa205a410180f10641141e39e938508a10c862c8850681e335a434980f1142e012405b832082b719141a188a902c2191419d83410a4e23cc90383af0686056a1e4c41f0195056e2df8363033e14c428c8169023a285c1e480f72a4a056a479c52706760d8c1a18003107a14c428c905e8c8b149c0b0833b06c61d8c887811902261dc484e899500d2234c240452782c20cec1a190f926ee191447988a90a16149c495c83d06c6080c51048f386760d8c1a083430a5e08540048a210ff6107c0514645867643e416d836306860d2c41e8645115301a401146458d7e171434c84af02a614c432247559c560ac407684508c8b067c28c80fb009224aa1a5c2db14221d520b0c16106961096a2c82dc86970d0c1a5944c880727741ec83d7018602e4019892c86970d0c3c9816106961b4a1f8c58f0ace19121a5c34b068610940b090f9092a0cec1b1840307e200cc45443f18686100c1a58119084a058487c849506760d8c2e587bf11e60f621a5c33b06860d2a1f2d43507e240f41f2903887e30f7c1f8904691530f5c2e547ff82f21f060428994884b0d0c212816086630cc43e087fc88635494110434b88625294a47855b1151058619d8343068212541a582dd0d2e199c004944d06c61344987819f13ae3d3c7d38f2b02bf05840af893682c305843cc434b86860d2c517475580d20b6c1a0833b0eaa046408989170eb50d2e1a592550686513419d83430a5e0894516438ba5221ffc1c58646869729b41a5833b24aa12541b186670006275c82c4a6d85b60d0c508944c86970b6c1a1833b14da0d2c542c119022629e63b8909d132929b6508834a94cb27ec52ec55d141929561fd84012079152e7d98fb907c639fa0cac57b032912d68098fdf049e3c9a211d3850b6505260a484b50846152a528c015010e02141b1891311a618da48bc08506c6244c44d88cf1232245c469929e949f419c82783ef1d810fa6827905b07d23b0251dc52903d64182466ce01119a33a247eca4f1bf237da0e3cdef1bea19546f84005838e00140e645cb8b9623f481c83f3208d172e8268a3b20b110762e580cd819a1072451c5cb0c8d035e45180d706a6315c6674a4f9c0e4fa470147f38fe632fa3d3c30f0f4d188e30b86231bdd0e462118390949b3afc82c83e92099191675e904b07d2415a240c0030c890e5e24083971be52926311860d09023c9c6e28c0901162cc241ec4310abe229227dc4fb1bbe155457e44e589ca20f2452c8a529da0d3c1a88c548f7f08ac3df8226872f0e5c1cd8dc089030e641cd8d9e8203040424047ed947e26ec5208973253e290a2c8c5910fda030c496424da02a40a41268f3080733e2c7d58ebd1ee600e47974851a5ea214251dc3dd208523f61f383e1207918a631488fc908340fc75d83fb20bd0d2e488834b06a22102314c6290c4628da519d0551d760fa482449df80d2533a428c9df10a1089611287fa945f01a4a544a15a21e52a20c7c5671d7a41041f1904a814700240348667147e25cc49b8a41148628c44e988fd0ca2063c05149978a524d8c29847ff87aa4a4406187fe92573cb4ab14801aad2171478a923a85d728e440089a482b733741758996828b00c450a40398072056c4958144945b0d8c10a852f145300245104a2788c22732511cebb07c64122510c58f0ace4172496c2b11259287e7cd8fad0cde3e9a495c54f1255286621187fa942f08fc3244a158846494a507ce090abe2cea500ca010abe154449542598d4a096220ec41d0c9927fe6b9854686df0dbc52049db8b0a10dca5492c5291d07fe80281ff20690eee3d18113077646249a248efa3ea285231dcd6902f1141e3ae85068c2b))) (q (q (ReplayFast.packedGroup 6 0x6740af8f272ac616a42d2815d13ba3e1c9489224833b027c921867e831f063c333415f9e4e3d340af8fa482c3199c1b1819f132e002428c903f1f52186cab1839b0ab6280a078c05f014703c402680a5006e0d0c0b0804f09961b4c1a180f1006e02940268161009e00dc05280f1009a058405182db06820d0c19d84cb033a00ac8e9848d0b66053c3c2872b0cfd06762658113009a1d2c0ce86c523120edc97b8034833b1fec3ae83bb0d1a191c03480dd299d05865408e1e814703c41a1804f01e2013401b816101e2132c19d8667009a029401b83410686241c3df876f013200cc8e9909d03664f643f584410c921fec05140f1868603c40b480a5006e241c87087be81e300dc0528119033a03c43d186670d8a241c3b890cd0f7e00cc88683d7098e23fa0cec1d500d200dc4838343033e04642f282db014a0cec1b18771219a1efc019819d221e0f5c3c980090c02293c0ef82670fd2196451341df9f4a0fec739419d83660d8c0ce866711a6210429788e90c0228f43068a3883ab046408980a514f1073651f8a3d293a290a0cec50924220852080d5230cf5029687c803706760d8c1a08343100201a44698101115206740e689070e72200487c937705ba199c1d986970d220b1c0528500839b0d0c02689250bf5067619d8343068200dc87c8801020222a403488d306c6199c0e6819d0e7a167c1b7419d8bca0d0419d880121f20d0c16e822b058e0de40ce809f091a0f7c22441cd868243e41a1890721c208ac715816d8b3e14ea080c037020207340b68341067643e41a1880126ee0fe416e85010d2e0b1c92989de839b040487c833b068200dc400806911a60d8c02f833b21f217943338341100201a41a18119120e1dc404c90ab033b167c4b98a3913f60e6425a4047808e05868dc88b72199040687c816102da0d0c19d83630682200403488d302020b740558a2e82db0d0419d880100d243e41a1804d02261dbc0ef8a51006a1d2c1d287fb13bd058602f90f905b6044c08c877103be214401c87970a5d04ce0cd85b2807304644554037806e04cc01c83430da6149432b4133806e199a069c46b07b10146069819d144500de02884250072014401b81ad068621cc027c925118d00de0288425006e00e4028928306760d041a180f1009e1cf49c2914702da0732069d0391d660fb481f404f809e00e4028834301e205a43df40378072014494181ad009e0cec1b1834106860b4c09982dd00be1a5c15b86910d2a0b1441e86cf142e142405b952503360b0c0b0873d219a3c1401b81d50b46151c49a892f03fa034c7d241fd873607f457f8af10ade2bba0eac83d06c602dc0cd8f050b5e15940ea8a1f01a624bc0fec39b03f9034e7a68f8701a640920fecaf715fe1cec10041d5965e2c9c57d9365160d05862bb8220826700e40289283009e0cec1b18341068603c441e813302c24e140e6d147008a16bc08e90cd01fa562ca4c4161a70a4a442e541338266192c85581b704ee0882099c363250620f4201846902661a4c34686cf0b46048c2a38a008267192409990ab093203b411041338c9242ac0b040f18a4a4a3a028c04f00720cec1b1834102660d2c03480f111a6120402881cb85ba1a542ef413f87620752028c48104263f9c1a0834306760b4c0fa804d027e014439e817f270a1134a59417fa28e013462d83810b6616bc1da84150af614b2028c4810ba2084c760803b03fa414c1c582f121763ccc827845d07da25d483085a30b5241947d6817f0b42014437e82610e6e090c0e581cd0462405a1c5c3e906fe0f544f283b483fb4a4462d83e8827f013416d8113099613241e4874d027e418434c8ec107fe1a6c52081fd14850d2e92a834b009e0d0419d83b307e20b7420e88c68697013c01c83f105ba04641e487710f7e42743124133809e0cec1b1834302660d2c034821311a6411424085e30d2a170416e838b209e354429d438b87c60f74760938520b50d2e099804f06820d0c19d920700060fc416e838b06950fc61a0833b0d2a0b1450b95250aee088a1a5c363107a172c9c286008267013c19d83630682017c08c8113026601a407888d309021d342f1413380be044c08c8a79009f43e4027866681e301a448b404f807243e419d80f100d2234c1b1834326ee0d2c027813308460ecc1a1833b118e0d6427d41338702231c1dc82dd0036011c34b8691014b316c05290d90a5a0a5451940a5878a04cc052404fa1f20d2c19d80f100d20d0c02783f108470b7434b82c724a613ea1f8d0f906960cec078806911a60d8c87c834106760d0c0b482450fd9013e0278343068200e487c80f106961cf41f882dd0846039c23486910d2a433400f842d085243642fe442985864032211c06908a214ea1f8c3410686013c39e834b007203c48a3938502db11442d78925288d013e043803921f20d2c19d80f100d2234c1b1834302da0b7416383df0886013c3a2836f083613ea1efc9dd21ce0f1486c416d869600e487c833b01e201a4469836306820d0c0b683de86df01a429d416d88d211d49bb806911a62494216836f02da40321efc9dd286e08ac715845086974ddc078803921f20d0c19d83df07e20d2a1e4c4cb228e108a1a5c33b00d20d0c1a582dd0d2e0b1c92994cf10be02aa1a5c33b00d2234c1a08343069604643fd84cb13be) (ReplayFast.packedGroup 6 0x86c40543f1809a011419881e1044d0fb627a8446871b03f441840b183c649bc1a180f9008207dc118850901620e34a2642318d8e1f142878e23087615cc30c94df0caa08c20fbc0410a12078c363834306fa07dc26a80ca86fb1af499991af0a150d6e1808107a1960882020c1e30582010408382558d82079409785c504ad041e19d810683d71a3418082ff03c20d92083c1e300820d0c1be80f9058249bc12a810703d649bc089811906861dc40ee81e121560cc426583a50e96239c42c80348663141c190432d87261812161c0210b9e00d434c84c9211d07ae36380f9014207ac36193270aea235c3e18865051a276c3d1851f23123c442e79179150d07ae36382970d96205446b87c310ca1f7437b828d2142276c33880a708f615e2083c25503c60104937811906fa0d0c16092f5020e0d641f241078ff6101c07c85630fde1a6c36186cb101e205440687e50fba1bdc85281eb020e292c40c833128aa39020f5c6c30d36115427e41078ac600cc12287fb070250dc050832d086e07ac4768771007e041c161432d8ac600cc12287fb070250dc050840707da07ac3b8832d0a7a1c4a196d4632142001c383832d06b50fb6a47879f0b0909560f1804124de044c08c837d068603e416087ff264e04941f6825524de046406683e484ab0a5c36588d70f8621944ca822d04a90fb60f1804124de044c08c87ff024a0d0c50c83e484ab205437b880f0eae518c14690a104aa10fc4fe865513e90df619d81e30d7a0b041be8575008249bc1f6802b005a020405980bb0b9e0ac434c84c71e2220b21f6c37d03c60b04020834324de044c1e6830b07d349bc08c86bd06860b0401083e58f5e0f8e0ee877080430e943f78020879b1af41e387df0ff608240ee943e86fb078c02082c124de046408987c106df1af41aac1790d32095c0ee8724856f4bd415b404186860102198d4df0caa518c5e4407f9bb2154403f40eba5c6204a020c1e3058203ac02086c103ca04bc17e85c50676497c32440b1883e191c349868d24da48c4058952680830cec50080eb00821a7c34e89bc8083078c07580f90d96203485283df00820ba6361857b201a48c498f404181d6078c07c86cb101e1f941748041137a0cac1dd855f15810cae317880d214a205437b836f0abe0fb41f2404185d2078c07c80eb0d96281440a86f7101e1f943e682df03ea0b4c3028393008224441dd855f158a071c56140418d96281440787cd0c0a0e4c020862f101a429440a86f7038e0dbc53d855f29be0f9218dc5b50c8d0ba607581e301f20b7c0fa82d324de080c020c041109503ae0f182c10d7a03ac142c1e528d204bc2e2860709ee0e82075c33b140246bc07586a10d3e2c142af8dd081d7078c07c86cb102a1bdc07586ff0312219ca26863515c20e4c50381c7850a1972075c2c10dfe513410182dc80830a5c365880d214a205437b8041079a03ac2af81c728c62fe2075cb2b07da2aaa020c2970d96203485288150dee1f7440787cd06aa157c2b0832b06620f8c18d8a751a3e1db41be85b70caa18143c68041271203ac17443e3a9be4da41b781fd10150cc63e689bd10722454600860506de42841c9847521dd0cae198832b19d60f8c6734355852e1b2c40690a5102a1bdc3ee880f07ca0fa41f6831b14ea2b0470c876b06fa16dc32a835522624ecc2f943ed8a7e537c9b4880b03fa2cb21f4c7e50f9a26f441c891514e2181485080ff072611d48778b3687cb0cc41958ab1155a0f8e32a946287bf281c4338aa5081e537c41b843483bf171492441d983b2157c0ef43cd957e157c68e43bb8e9e34821b7c8fd28c60dbc5e3432b865633321b7cbfb29be3002198ca5f0abe2f1a193c8850abe1544588430f8662157c2aa8bf48163553c05841e386760d0c01b8069064e078c3cc82f10aaa271c18789a085e30bc41b741e3864e078c01b806905e2279a1dbc335021e4ccc16e868f244e1c5a193c343064d0ed68559568864f0ed446541a7864e069c84f43b586862b3c034833b25ea0ed420f8117015702ac16e41178952045cac543b5868621121c5c4a9028a4bd401b86b90b8a1f7c16287af00a90de633d86792a4600cc081436f8afe12a42a381230ff90d2e35d91af02b10cc6533855114d10bc62bf85ad0e3619b4a3c42eb8aae33c216dccd10aae3332163c3b3270a23fa161c9711456001a0d3c22d0276069a15bc1790fbd02fe73a8faf07ea02fa133c82925a109866fd855f166108c624f946283fb159432d41df8aa22c520eac4cb009d067675f904307ea41620c7c0c303e5058646284ce82bb26d41cb906e81e30cc41e640a59266395a051d55d0cf101460788600806f00dc0518051014a011c16e82c50f7d01462f280a3084a0142078c0f11d660fbc81c40f187f60f8475a405181e2028c052803706760d8c1a083430cce0584004815d00a21234ab2929107c90146333800902c20d8c028873d031e2924175418f8e7a0d8c82f90431ea23cc45048f0d097e022c4f540518cce00241b18051252211ac1ea88a300d229920aec33b06860d0401b80a5014603c40b0866702ba12340afc4510e7a27e20aec66700120d8c0ae873d031e067486a815e833b0e5c311861708b1063e0048363031e410a0aec66700120d8c0ae848d2aca4a444ee415d8cce00241b1818f1e9a)) (q (ReplayFast.packedGroup 6 0xa1401582b8850b0d0c36182c124de04640898297270a0a14154c7a900690a5e9378113023206041a186c30582086c142c0330311086e36182c1006a077426d82fc83030d0c36182c1117a0c741e3880725f203143b08489089a112439e808f074a060401a41378072010404e806f00fe0a141a182c1026e49bc0ea892502d2086c45a4285868601fc037809d0082265c09bc2c124de24940b4804f04360e3483e8049023900b636182c1117a0c748d792f9026e122400c802c84ab1224224407f807201bc1a1807f0a124f140f1d26903c6066a03fc06f00fe511401c40a78ec24a1203fc03900de0104053809d05be1b1c0fa852f00fe095404180190052020405992f5219a04d4118425586860b0493781190226056c0de81dd2a261a34112c52113d906f608c870d0f5d01fe1a182c10d7a01fc0ee926f0313046408982c2814f00e4037809d00821b1c05385090a1612340c481bc814f00e403786c70a5a029c24681e3068604ca0c4c3430dfe0372053c343008203e404e80a7052e1b2c40787cd0d8e14b403781890c6a1c2c990926f0726141c4b540a78082027416083430eca01fc0e780f9014e20543ee880f0f9a062431a886726460d3439d83c10ab6373a0f1c2a90b31037e04c80df0b31029e36593290d42383c2ab8dd080df0274020806f014e129c3618343058249bc089814d0d32135c18540a7814e01040378509068649bc11284e2814f010404e806f04aa0a5c0f180f90d9620543ee834324de0a142038117014e13f2142c2970d96203c3f287cd13e613f42dc86430c7a0a14a2a89e329aa336c1198bea850b2394a6a8cdf04662fc20f1c29701f21b2c40787cd06861b1ca4794a10b0a4c841c9826503c619644434255813a0104160806f24de0d0c08983cd06150766992943f245106f636385091c4610ec30c850f1ace1f143d685ab069e19641198565224101fe35e820921ea0b3a037c1bd008249bc1608343013a03e4363806f0d8607ac0ee81e101c624942e7902d00fe142428c844706ca13d493a407f954e13940ec834f03b223c49fa807e81c74c94a1f80e280df00e41d9809d037a0104937834301f21b1ca268285124a0a5429683d70a9a0954203958b0d1e14140f58019008a0784037849310f90a161428d5f0a9a146c2aa85ea850b0a5c47880a728e61b2a12ac8f11176202ca4a8914837b0d0c0de91af140106f602082c124de0d0c04e86bd02d2075c492801b0b9e1a6425c93332899033609280cc8373179c1c8409d813a00e402082c124de0d0c0de81b90d8608ec08c811300421f04274423b8d860d0c19d926f02d207ac08381e10c9619e424887528463163c42e41fb8d1a19220dec04124de0b041a1803905a606e40de811902264c9c0bc80b3033621b20dec04103721b0c1608343067649bc04e803902d2249408381eb037a192c081867883d70d0c11841bd83c20d9493a9231201a51320dcc041067649bc0de8119022607ac0dc9385044d06e68558994828b49bc089811902f20b041a1833b095205143d781dd037208ec0fd41eb808249bc0de811907c607aa0fdc365060507ae020926f037a044c08c809d024a05e401c943b067608fc4ca41e3852e1b1c365880d214a33bc61487c3069e15a20dec04106860cec937809d02d2041c0f1801b008a089c0f0864906ca06f20f1c04124de0b041a1811d01ee0cec0b48107013a07ac324402d805a0ee484740cd82f2033401a4107a15643cca91810705f5027601c8f4900820cec160926f0686027408c811306dd027635e86e11e9222f43638169047e192c23880c50ec2166433f8519132e122404e8f1112ca15744b14041807200dc034833b0dda0b741a180410232044c4ca90ab0ee1041633f9385044101060348041245a0d2c08283610a42013c2834041924a05a403486c701620104296804f0f4a032a020c04102b219fc34695230c9102c64928f490e1e1bac38a852b0b12482c3b0867f058e199a020c159020607ea01cc1e3058202c412a81e301620104284828500710ae601685cf264d0a1625384cf022604641609327099a1ffc1c283e30b9d04960548125037b04d4a9340398082078c058926f02320f8c42181e300821424058834324de0cec08c8113050a06f401c93c50ee20f240f0822b05625264223428589524a4c92983e30e9506f605881e305820a1425391810686010428480f924de0cec08c8113235e13341c9950d07d20dbc15c87cb0fc233bc44381bd11ae03fc4324285850a01040f180b106860b0435e850901f249bc19d811902260f34a8981dd05860c3c05980bd107603d4370858d026611d442d83270fee1f9497e886510d621d443792f3117d0c9e8508673112e193c44a430f8226046401a918900710a1602081e301620b0493781190226210c1b740b183c60b0405886c1050908c616082fd24de0cec8bc835a81630cec1a180b084370d642e793248163078c07c8041043608c436180b10a120b049378169124a173c34c93250196111c27a911308be21da118c33b0461086e0f186bd0162010416086c70436007400d801f0686173c34c837d09724604065421b8686078c35e80b10582075c16e41f78d7a0d7c8b640b18676078c07c804103ee08c4284926f0686249405880cb071a0474223856507e21394187832703b2) (q (ReplayFast.packedGroup 6 0xdc016805f00e2177c060868d03d6078408e809981ee0d94a93407f8a5a013c3d2405f80aa009402f802d00fe04640898071006e1b0c3b1834105820624010802b043501fe0168119022601c402f8025006e1b0c02a82c1000a0d540a292f71206153c482405f80be009401b834100aa01c416082df24de04640ae868d00fe02643b882f9019a0d6497a87ae819b07d40a98679091a004c10a852f046102660ee822480ff04640ad83c90a0d017e0128037068201c4016811302320f8c0664055805a017c012803700fe1b0c02a8071124a02640eb817f020f01343794099804a01fc016803700be1b0c0f581e1000a0b0403884fb25ce0d9493a80f70e6501fe012805f005a001402a834100fe084c0b482950a5a09145078fef2042233404c80491e7e093c4b94099823a1414ab3958b0aca101c130855f29262cd203fc07f00bf01c40168119004a00dc02f835925ea0f9202fc02d02a6009401b80710ec60464089800500aa084c160834100061dc47c781dd03c242ac161833120460bd426584811d4206f202ac025006e0d040388055058e1b0c02f82a903c20b0404c804d008a0c8204cc6c3023a03dc1b282fe80bf0b04993811302321ffa02ac071004a00140168125040613ea016c2c7004b0d04038805500be0b040fb810701320c740558181004a00b20c0c071058207dc18e80ab0d7a4c9c08c80210ec6173c015818081573d24404402580aa017c35e807101560b042ba80710bca1b24012415d858201c408995130ec607740c440ab858207dc055414da6920c02083d26f00bd02ae7a484890cf1017e00280992302008c04c86bb094e017a04cc0050896015403880990a5a078a04cc05500e202ac08c81e30996167c7158599013102ae97b80aa80ab0d0402a407f800a13ea02ac055000a01fc27d86ff004501fe002805500e2076c1f4405580aa00148c083c71c39017e02f81190ee244340cd405f80be041c16e4055800a05340118005029a0734520807f00aa057408b8ee1033e1d9429782150372087c840415d829a001470e414d800a0534296815d09f50536002814d03b74bd4977414d829a1d9408c877100e20b4c26594cb079206f411587eb03b61ca422342d38a0e0cc40ed87be839b01c40028763039a00ec01141cd80e21d8c0e680050045073603887630a5a00141db84fa837314bc10a8fc082bb15fc2234071868601c2058c3b30eca125428c853102b901c619d80b1006e4a64038417f858205a40714071800a14ec0bf80b1006e0b0400282d3022606e40a2810f0d3607340e787fb080e01c20e6c7fb080e0c0c1a481cc80e301c4171830b1662183456b407185e201c4185c56113f501c6598807116690bc66e5856116750b8e6e085611651051697a8145006d06e608c811302fe49542b183a903710b4e05882c7a4de00da154c1eb006d086e01b821b270a0aa20bfc0b1006e4a640bf42c58c1a4fe2092c119006e044c0928179006e0d043b881fb83ba078450b40b183f651340fd80b1000a28520fdd181016106e61f585e301061d32097c1b90069043e2b187ef0ff502c69af800529520b140fd80b1025e043c296857f02464e7a162d35f000a52a40fd833505b90ae635e85d2852f244c43c88cf113623d4440890283f707ec9af80052951015616e869700a907ee9af80051b5e1dfc0bfc005299d053616e805f0d22041e1628106816302c41a086ec820f066c3b740b1a6be0a5c0fd82b905ba05fc0a6852b0a163d240b483410142001438a80b10b12041c3b08f1117de15745ff417f800a05fa15cd20729660b7214bc1fb000a495416e811302320adc35882f12951087e50e89d3078211820fdc21f000a07ea10fc2dd000a044c08c821f06de0a5c86485250eb10a5e43c856111e9087e54282dc83f74d7c6d741d3868205620e4c4b305c505fe296817e8337074c371417f80061d941d98295072e41ca0a6c70f025e14b4087412f8afe1e142a487190a8a23ec0a6408d890605641bc81fa80ff28e4023c6091479010688e86e2807748242c091b6807308fc87980c30b2a1ba2002c3410072001492a812e800b00e42f28039007601fc937804d03361d8c1a1833b023a03dc00285df008e549c4268364800b00e403f926f00761d8c0268343023a03dc0cd833b000a549ca80921f26010016363819b007201fc937803b0ec601341608343023a03f419d804102d209141d3842f01f217440fa82d30d3240b434d93ad0a5a0a54365880d214a2804ac583df18b611140bf85b323fa3c4444689f111ba029404687090009066e01c819b0bc906a683e80490026026422480b92825066e03f804100720cec16086bd0aea00ec07c86c7004b0e9c937804d0d7a1d8c1a188df023a1dc40cd8763085e17440fa852d052a3fb480f81a9004a087c8b4903503923cf2012cfed0ba207d4169822b1dba47f40128fc0807700e401d85e4850b2b7c3e4403b80fe49bc1a194b3007201fc937804d00820cec1a182d30752044c2b185df0b861d34139803a83371a4c418813fa30214c209bd189009a0b4c08984c90ac61a6426f85c30e9a00ee86d80b310d243340cd861510da1262012c5a10076009204ec13f279901fe0348041a4aa00e601c8041025e47d414d803700df1b040f283c280830cec04e8041058200e4037807f026e) (ReplayFast.packedGroup 6 0x1bec14d40218026008c45e81cb0d7a0b0400281130232013c1a0802104120ae4855833901ba043c99580bf03a9043e1a0801305821af445e8005025212a40ea86e081bb0d0400982c10d7a008400292f7006a079c0d9910d03b61f7c32480dc809f072c08c81130026008c45e86bd05820014027810f03724cac177817103ce4f5c3d790db010202cc2c68341055603d414b867f1086168c788831903a106e60e580130d7a22f4002817103da00cc88684c7037905c600982c10d7a072c0899512809f046408982b703a5008e1a08171000a013c011863303530c64207404f80261bfc0e58013043e0b0435e81710372080c118892521a61a6402781a8840724942e2820327f907de00981f70395087e1a0821f2156072c0508171000a0ab429d8611000e24ec18c895e846316f4112c8df0bc5087e00981b903960b0410dd34928d107de35e82c1029907ae2df88df240d06e600981cb02e205a435e82c1000a06e4a8781e3a6920bfa0dcc1cb000a004c35e82c1037203f407b81288373004c35e82c12a2505c61a0817082fb1af41608005036a4b84a8b86e922fe0c120b8c0130d7a0b040e5817d05de05c40dc80bf043607ac0f181f709921a4c125908f0f5d086e00981cb03c605c40be81b903ee1a4c32490ab05821af416741f780260b042668ce3136d06e600982c1039605f40b881e30d7a06e434984c914d6079c16741eb848644744848778837305f40b880130396046408982c10eb21e420bec17d02e2067c0f18005055a072c5cb81eb099a4d1c10a81b9206a3b7447b88a083d7001425581bd899245940de417d8396004c16081e309de05f495a84c926e505f60e581190226004c35e82c102fa0adc087417d8396004c16086bd02fa1a641c185e282fb004c0f581ca82e3078c0028013055a072c08c81130d7a0b0437f84470b0645940fb821b044a05c40be86210eca1e2c47f80410706087c39842258436004c16081cb03ee0bbc00281e30dfe0ab435e80a1044a1a4c33e804104961ebc00a821e844b04649e5421f800e20b210dc1cb00260b040fb86ff256a0e0c9b941f7800a072c0f191650026044c09a86ff03ee0e0c25581bc83ef004c35e82c1000a04a20f7c0071d2655020f5c0051165078e00982c10d7a072c2638699000a0ab408c811303c6171467192b5079601043108081000e550444883191135078e0e580050226004c09a84c70d7a0b0409441db8d7a13148478765081627e40ebc5a30e860d7c37241d585a2163415580bd0ea107465228555167d01fe0cf807f114218447e041cdaa1e1b8a0e5d26f002506f63b288ff24260fdc3b2419b94ae2de40458b4680270cec009413d855a3a4a092d4f3020753bca8e403b8bda353c2f6803a80270d0c0094037806e0c64a454037800a2352009c013000a040c9834013800a004c01b410386c209fcab4803681631ab40e8860f16124ef204ec1b5048d00ee1458bd88027027401d8013016206bc70e40b1813a00eca54409d80260f1c01d8ace811b16fc8ef809d240d00ee01d80138682001400994f280ff0ab45a38ba316ae295c2d38b8d046604f47c14013802601a201fca450ab62d02009c07f002500e6464882a80270d0405886ed002500961c08124802700940098023004a004c465402585ba004c012800529e6001408b8069083e53bca5240258026001456794f28027004c38780b08027066c16e800500262494027826f22ca0092009c08d288a0014156803705ba001408c808d22ca066c333841d07ae00e40b8801303aa00fa01cc2dd023200148b2819b04de044c01c81bd01a24a24324408d800a040c046803682070b7405081190226066c00282ad172e00dc01c8037055a199c8b281cd1dc21854081803303de072a01cc0050d261a342e6803902f2550c0038ff710f50736156864d2512072e7fb81bd8526250a0cdd2550161060e1298aae830321242aa855f16f505fe5c0855d16f1057618c8a8282b715646e44145a3f219e2092cfcb084d041e5c0855f14ad038e31694e2819b107c93340b1800a00de03494f2804b14b414a891f0ccd001619d802521f20d0c01b80e3019a001442f802505821afc0f2946902624ddc1a08005020e07ac35f81e506b607dc18e829b018a013c86180ed0eaa53a4058410782321e5a071d26f006f00dc06691af006e0334002918102b5033601290f9004a041c09280cd006e07941609469026a445425b89fe819b0334160802503ca51a40028125020e4d241a18251004503361a18005028a0d0c1a08125020e094409284a9004a1ae40ae879b25ea033408381130232045c071874506b2060a0aec125020e0e2c012415b868638720a2c107004504961a180051c3a041e08380250582079415e9468820f0d0c01280370d724ccc002848481c700943ad86b90796255c34c40cda6ee009205fc4a904a24bd467187ae80ff0ed4191407180fe0dc405f402580e24a64012407f9d56284c4704071806e4d7c012c33b0049017e59c855b1c6d0156537855b180d00961a18024805b0d3c3d04025804a015402f802d00fe033401b86c3058201c493781eb03ba038c0eb8925020d033601b80710bbe0304a2281cb0b8204744cb838c80ff009401b802d00be01541a0823b00e100b6016805f00aa00140668023068201fc03840cd804a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5a09bd381013a140c2db81eb0d8e0a6418b80f90b36502440788150f9a1f7437b81e10c4e13e41c9813708724f4c0ae8743283d07ae3638317068a07aa101c557113907feabe93f10a2644620ebc6bd03ad07860f0829c83fb0b0401480a90ba507de690831916fd07be2af889c83d7001436393430ab655f20efd4d31885076e541831514f901ee1b2807a83ab103c18a841282e700bc16581dd2a25021e0b9844d010e10643734149829210720e9cd190a9e346a0e8c4a924ba49b40a381cd82f24daa0e5d487186a30da0e4c0f10e8d06f625485891ae106e6110873922d2113a0d4c1fd1039064682685ef1ffd0626246841f089a097433f40538952014c8774181883e06441c9831b0ba9012e20f804a82fb107c2804171aa52180a0b3c2c1264a171419d82e882cb270418c894682c70274a10415d8d7a1b8499f85830fa5054e42789208033001400c414f9a02305c10c881e827f1af40f281de827b1af47a488bd053e1b8209bcc1d07ba4e22099c555129904a62db889e821f1eac2a0892681fb42946ff40b18b6e02c207ac51f02c903ce018862a809f172402740f1895603ca038c5bf04b500de254803701e201c206ec655260503664c68315139d033ea018c388197157421c40c987520ec497a873f056a1d343ef40bf8afa108432040ad8ac210e204ec5150e020c544c1408f85e65292046c3c11e69020e350869f100a205a03fc69302ce134203ec4a7075220c4039c3b10752211a038c03724f9013e165824a807f4bec17b84a70a3e01f4418811a807750544c3403780fa158a012c7f10191008667d83150f8d00561a08343006e005401086c1046249ba010c33b0bca008401b9255007200fc00a86c7004a0e9c1d78071023a03f441894450a61009600290eb004a0a142579252804300dc92a8039007e1b1c01080150a5a013c002803b035101c69378036807f00fc010403b891a49a4099814f21ee1662010c33b002a00140108a0b1289008630880150d8e00140109207007601c40398633030212342cf80df0036023c1e2852d026501ce00287028043005401b8021009e0014a228632809f52cc93740218676005400292550e060e9c1d78015009e001436385df0d2600dc156861100e2142414a883100421cca038c0050d8e004c98d818106561872027c6c7002600145c18b4916b22db45d28ba10ae22ea201dc6c7002600145c1855f14b1005601d9373002900fe18c89cf139a03644e84015802a00ec9c681190226481c3b185e30e9a0cec97a831901e9005601d86c7006e00e49c681190226481c3b18013000a01cc2f185c10b861d34139801521b602cc19d80a925ea03d4434887f0f46125c1a789dc807700ec01b86c10b7a1d8c160826924dd00ee01b83b10d8e004c002926f022600ec2ef801585820014346874d002a02a4997403b87620ea44239529004100e63638013000a256c4ea402b92a20c644e540238076169a010c085016602ec05e932d0055004e1a1801280331c0c18c8910802b06cc3a680bb03d9004e19d80190026001405f4013868200848d78013019646040104013800a004c15680232156072c00c81e700420b040b191810f5e067c0418081002a001caa0889110c6226414885e880470d0400c8005009e072c01c80210026006416094690262047402490cb02d20014011803f048a0ab43108892807f1714a6d40398682004c010801905824c9c2e484a71422058c35e80050f36072c08c87af016654a4015c06d002a02040f740238042004c16080190d4616f435e822503950066009802300321af400281cb02d20732011c0050032008400986bd05824c9c0d981cc8033072c015807f00260084011831d117a1af41608039235e4be416083010262047400c804d04a900e601581cb289a0084091900d140100ae1a0807100261af403f80230042129c04e83c7063a0b049939413230222f40e5800500560aac8be8e112952057401c402b802622f435e82c1007e0624015881a807f008400280a12302459413780d1000e00fa038c013004246040cf807f078e072c08c811305824c9c18e86bd000a1d8c3a680b32a5203d48b2827310d2125c09b807080ff004c0108023063a22f47a480c50cf603b433c402386820234010918107b6032c00281cb00260234011802123020f6c05686bd094e027403f82ad1fee27dc3b2407f972e054c15681ff00fd02b601181cb015a00840469181000a054c0b48245055a459428c8e9300fd02b6011808d0026072c01086bd0582001499383c7094e460408981190ec6170c2e080ad013a00d4050885f01660054036950d10d253d423c408d8026072c01086bd0582008c04680cf124a05a42e784e70601033e011802100260b0404681c9000a2e5c15681cb05be129c8c0817d033e459409e88a11cfa3e647cb8fa11f2a033c135920e811b008c0e58021027e008400982c1000a4c9c1e39181022604643b1874d04e64594434890d0c29008e002801303960084160871f0046023406e91af019503760b48b97055a48242c0831d024643cc8b283d5201a04f49fb811d0092001c0e8408d85821c7c00293272302044c08c85cd02f2436c31d91650eca0f54059849b0c29008e01080130d7a02340f540218676004c01188bd03960014010816903ee07b405fc341009f) (ReplayFast.packedGroup 6 0x15642ad8439268649743b841878ab6060619f934282c300640028a411322187c00c8a311376274c22585590a9e27ec512834512e605240e1828d04a628fa0a9c1530032058a0a9c52f0d121b040b981e502c2054c26680392a2600d41bf84d882cb312c2ab8c3a82c728c42ab8a0c80730b3407b803882a7006c23786972a25053e36e87d882573094629812b18a1052e3e687b50bb60b5c261404b891a012a09bc34f0caa04ce97f9462825704a43ee87db104a1fe40854117822e12ea085c6550215045ea2b8376821720449f240e18702191a042cda507823712040d21724dd006609b801901c220b4040808501f254a400340e180321b1c002829880730794a3440219e322e5200cc1170042001408581530256006448592fb0226053c2314019826e00140a980390d3a1b1c09980191c460382099c9c5000a0b040998515137d04ce4af89430d3a03e498d9453101e273c2aa87cd138e052c25486c10bad045e01080050216054c0958319022e267400292fb0226053c0994117800a0c640a9899d063200144a581170a2a251208bc137000a0c640a9803901f24c6c40785610aaa1f343f28165129a001449d833b24de25040c0811712aa101c3c7414b92be250c9de89cc82570084002810b02a6161c18c855b129d042e1a1802080d71af41ae871c8077124ca7040218076008403580d58d8e4d0c18b85610abe10e444e851f05ee4bec01f80f102361cfc813406b80d61b1c0109343007604dc07c855f0aaa22744e386ff02c60864254895f0d96203c06a897a80d70c543638021268600ec2aa89850dfe058c18a89830d4203e436588150fba1b1c01093430abe22742aa89850ac210e401d83170ba24f4c0c389790592042c06c806b27024fe428186c103ca51a407b951282170b24254841701f206a4932926d066e014c1b6836b02960c0c2d1865f04190086085889d0256008401d86c70aba154421c89c724fe03648c093d30d8e1a746979420821704ac010803b0d8e147c17b92fb0f46042c0888393029e271c0ca85530871065609b895f01e213a406c833f12f626c415d8768829f4bec17b851f01ea48a416c84e88257008401d8195113a15444e386ff113a15444e386c70aba10e4711813712be03e49e9821903be203c0d5833f0fca1b1c711813712be03e4608814f01b208842dc82330726190c09584072aca166a0a7c7b50f9a1b1c711813701f2107c91d814e8357130410441958d8e058c010897b026e257c07c8195138a203c9df41958f9a1b1c18b80f90386035494e868f0d2e12b428181e52a2503563e681ab29564d9a010c03b026e03e418a895d01aa227401083150d8e15742a88439130a49fc651922901b211cc2038233077a5082010c89d062a1b1c010855d0aa210e44c28231062a03e41128187869e06a411380d881ab04dc18a895d007603e436380d525f646043d1811127a60e4c0c380d901ea4c844c287cb067e42943b9847324f614dc9b4418785ee147c274803301e2065444140d58d8e058c18a89830d4204dc4ae882f106600ec07c86c705be1b2c407880d0f9a1dd43f290a50f6e03540e68985094a08d49e9833f08e608ec06c82210b7242a41199381073a0e5437881bb0c860afc29a85390dde138419490dd030e049a11dc33f026e03e436f815d0a06123c196910a846b0c544c289830f6208920e6c0f90d8e0734118c6ff27a5073636381cd01b20cfc23982278a7e07fea22859a839b1b1c3c181a9069e11ca06ac6c70872508418a89830d4203e4365880f0f9a04dc4ae86c7062e13e41cc931d0a0608842da86c103ca0e84a358800807755f401d86c714ed00eeabe820301aa129c01d957d0d8e0c5c2ac854f0872271c92e81cd07c603aa0e6c1370d8e55f42ac84390a9e271c0a480d927021474253925d062e03e49e9931b101e20343f290a500d6230408882270a050526253925d24da05240a384e883931f340d5936702160e4c73b9270807755f418a84532afa080c06a957d0d8e00ec0d7c559087100ee2578137062a257407c86c724ba00ec0e4833f246606bc0758473080e036413885b90466140c9ee864283930c544ae86c727a60cfc98d8473101e0d3c3ba881d0352159406c939f027649ea06ad57d0d8e29dcabe82032afa072406a854f138d0726abe831508a60356363957d01aa156421c83170d7a05cc254925d0a5e072206ad57d040655f436393d301f207fc0ef880f101a429406a957d0d8e15642a78439138e55f409b80f90d8e12a4128925d021604440e681ab12bd073636393d3062e306c1b48227039a3082113c6c103ca119a06ac31513060354112c33f12f1074e7c481d283ef31342ab8c3c81c3001430e80f90d96203c3e6813709ca03842af8a6128664c12070c0f90d96203c3e68005026e2f44a29930503ee0e4c98c90ef01c20cbc93742098d96203c3e687b50411053e0a78225044e307a112c2250736082610485da809705240254227846a3062112c0cf295a2f42110c6cb101e1f3457093671319087e69085571a75086634e944084131754343831503860b5c2618bd0826f0d0409b40258422009209bc275026d07ae22d8364826f1b1c18b80f9026e07949c0809d03d62274296839b0ede41ca0f5c6c7062e04dc0f2868903c31dbc11387d50ee104de09b86c7054a)) (q (ReplayFast.packedGroup 6 0x4fc1a0801900064a640b78159027e004c19d813702c205e407a868d10ae01b402280d080db0064001929912e606fc09f8013010203dc17d95012a4201b404841798032000c94c813f002605640b7833b026e05848b28113023205e442b80d082c3295c2aa8160826f25cc2e88a4100460ab40a781bf16c62eac5cf8129026e2d5a0b7d26f027d05865c6856102fa2de20adc5d104dd056609f8343253200642254153842640da0a7cb971fb5053615680230c423f6a0a5c555171905265c98557170104fe001813da5320c5a096c9810626270a095c12b16fa15445c4412b8a9e155c5bd40fd81fa246a094c6a50d4e2e1208dcd1f0aae34e207ac2c1068603d416e410986760efa082c94f13920c4c4c340fd92420c4c48e40f381e6044c0e2910d2a2503d60b480f383c6543c0a640f19fb2085c74640bf9cde085c7c940a79fa6085c74440979f2208147374091920219947404003800a000c043d299053101be2af88fc80d71c8403540539c6a15646e3404b8172106424384fe808f14948814037859607740da8464804f38c42ac8dc48023056c71b4003a532000c0139181004e00640028011141a000c9e98047147e00dc51e865908ae48a420394210c1a0e6c98940378032011c0018011141a009c01b81e5063e042422b9229014e109a023c0190022283422b8019000600445068027008e00de00293d30032290401b8a3f0ca200640028a3f1482115c2dc9229080e18f43f387cf27b6508201bc019000a115c93f80ca804f00640088a0d000600e400c8005006e28f450e8011141a4f4c0138a3f28421aac306932325364fe2013c0190022283422b8019000600445068027008f1744002855d0abe10e49a18189009500de00c802700222834001845700de079436094450bfe542c88a84d6804f00640088a0d0006009c01b80398dfe115a01bc019000a290402393d3147a283450e84a328420a541cd81290256052c3ec40278032290400880030d8207940138a3f003200145068a1d28424f6c3e58551214a289437f93d30d4e4a541a48152804f00640028011141a15742a8843909e62892008c003000a00642e8801125f6009c51f80f5144a00dc01c8053016a29cc19f819680a700148c093d3003228f432c87a30726508401f860d0d5e236498984390466101c246809712e500e625381e503c100de00c80050022000c01380f5144a28fc8c093d30f460e4c17b92fb0a3e290401b8a3d008e189c98a87cb0a6a03f201bc019000a290432885b9094e00e4a10811b086610e413880f0804f000c00882f725f6147c03780f309d20b644514011806e00441ae933e802300dc00c800500064f4c043801100a6001451f8a3d143a009c51285550301009e32c86a7000a009c2b286d910461f6c162942080a700142e8833f268615542b08a25087212340294011806e021c00c8a1d020a006452080111479021e16486c103ca095c34981e08077194436d861f025900de00c8005143a000c01b86bd02e6021c51e8091015622f446180c50dfe28942aa8553268610e401d921c815728fc51e80b514821bfc512855526860d14a10872312e5024635586bd0032057405b80b90122290409e80bf01560562048c15d017202dc00280190dfe28942aa8553094a4d0c21c80f10e861424885875f28420e4c2b286270f724412043c019027e1bfc0c6877d018a001451285550aa64d0c21c874301224cc201bc019000a287400193d302c228f40438a3f0cb2041401b8a250ade154ca46843910421234a10860d0db900de0028a3f0cb216dc35380b50ba212a40a48973068a508401b860d27f212340a74149846618fc3f187e7069e309415d85d8820b00640028a3f147a4f4c50e8a41030e00640028047148228f432c8a1d000612a40828439082e50841ec8240820b19642db8148810f16dc00293d30d4e006405a8011148202fc512856f0aaa154c25293430872123404394210b660f0428483750d161eec15d88270b16309205fc005095202fc082848d083e06240b78346820b12a42db800508721d84a10860d07820e6427c87cb09da1f5c28485f5099e073c0824011800a4f4c00c8011030f28942b7820107825082008c00527a619542db8187002210e20c3c4a927a64994a108565078208020b0c1e50d820dcc0a9d4e728390526002801188665082001c01902c6000c00c8005030d000e001801902a6004451e40b588e6336202cc17500b1004600c8a310a9e289405a91af000a00645188559087202d4a10860d0ab64d0c2a78a25095249749e986a5029228fc32c8161184a06543ec8821041e1b6ca4681cf06921594008854508361d220cac1c9068a2f620b0c6590d4a11cc1a792d10fc6208411980670eea0d141c38bb4829309d40a440b580320014518854f144a12a42ad93430ab210e4128811102c21af445e81bd02e612240ba80c502de02d42284161800a4f4c00c8a310a9e2894254855b2686156421c94210a5e502c30680f1072605cc302868d0f964dac85287e1118228fa001c019000a061c001800502c250820c3c1871461011e0238a40800700640028a4102a628c42e89421042a000c297847d212212540ca86bd02e629dc078c0f10e8e0eb408a84d2832b4f4ca959095184e12a4932823c82a700640b18153003228c40f284a7000a) (q (ReplayFast.packedGroup 6 0x14e5208a3d27a619543528973006e28342af93430aa22894651927f201a12bc05a879b147e04ec2dd82331c764ba461282d51f9d00de28f8064801b004401b800d0d7a230c45e860a801b025c01b800d00224a6400b8001a88a000201bc09726ee00da020d2a31dc20f5c1c48544807345bc6ff403780224a640068039006d000621c89732686047c0868000807300e45064037a53200349e98a1d1482283451e8655284214b414a83c10196420c770955d00a5003604b8011008e00349bb876700da2874a108a3d08720f0401b8017111100de4b98a810d7a230c04188bd00d6010451f88d1016a08cc80d400f8d7a05cc02c800e801b025c63b800d0d7a00440238097143a05cc03b833f00b202ac01b94ce80ef004402394212686003c056405989de0eac0eb8451188a0162007c4ef0756075c0af400d8022011c50e942127a629044b98a3d275e1954309800d28c604cc3fc87f506920d3c3ed90a5016a01dc6ff81cf0aca222c0078333273d00360088047147a025ca108a410c264f4c32a8a1d275e01e41318d130aa611ec06e8a25009e09643fc856506921f6ca6c8077026a003203cca3d1482184c9d793d3268615542b08a25087203346a593f900be1f642b287e529361902031c52d021a0a5408f80628003022c000873d013e08aa031c2131ead009e107940f004e1d0471240358d96205437b81c6804f03fca07822f06ad0046008929928410046013957d0021009e94c831700c64a6401388bd006a0c743b080c50d0212440d7403580f2018c0088a8101061af494c85570a9e227401a807e80c704f40408079004e4a6400b8011011e177c2e080c10e6604c422d806303b502060138011253201e400b81d52532009c03c8011002e0214047407980060dec0084027804e166c0084053a9961122008c01100a5017e353948d054e4fe2008c13d00224a64053808102c500460019299004e02642ab855b00224a640018a39002e4d0a008ce4300be00447028861075602143ca927d0e92106c03c816b230902662fc8e15002e36f201aca812a5e2c3c042803481071af4371951906ba43ca040d1af0d7a4a6404b952f010a00dc5878a81006b026c1328035019218e201bc4a90d7a16fc01b87df266e2764166873f01c204ba031c2891011015628c8531141a067c9a1811f1ada274a013c055004e55f202ac02700a74a645184027a5320c5c23e92990a9e156c2ab8559004e147402a805300c6227494c843924f20eac9a181151bda03ac03fc9c7062a2612031c063248e510c63b80ce80c710e41d5934300fe177202ac559253210e402a80272532021463b81d50a3a03e42ab847d0cd2020c06786cb101e20543f286f70cee018c040833f019a2ff494683ba80ab009c029c00306f5009e94c80030ab6009c51c85590872029c0b192792686044408a817500f2211a013c09718ee155c2ac9299012e015406d8085004e014c04c8da481b737547008dfb0133184c08b40858a5e13ba02ac5572532025c02a8613240e009c1d58dfa80ab156494c809713b211f43348055092a021483d40558a9e156c2ac80990b7e155c23e805521421fe43ce920724d60e4c2858dd5080a37ea053c54f1449015602a8bb103a22ffa04ccac71a4a34d40e88d12812f4a640018a3881233f5410881f91d523fd402192e11e3e093c805408183a60a3413e406d81b6532c2ee404f8caa1c42026c12d129100c600d8031026207ac21e40498ab603f2022c00314b500b604b81f9042239c200cc0f10422082c75740038032000c94c813f005a0cec46780131232236c0548341069e05c444d402d827e0d0c09f834100324a6409f82c102b200b40228081256e49bc036804f00920134048833b02464032027c02d027e0b040ac8045010249bc0b484b1023a013c098950a80db1744001813f02b200b4022808124de05a400c9299058225cc95b833b0d82004c2e288ef264a40b425e88df00920ff406f81bf141a49d4036952113f60e7c053408185821032022c13f068604fc1a0802d02b201140404091941a41f42ae89fa8103006494c8003027e17440838973037e0b04937821b009e0124026853b00db167c0a6404f83d204fc937833b25321b040098081013203ea022c045005a1b0409f82c1067615d4160926f009e0bbc3d74045827e0b0401686c10b8a0b3c0f481e706820cec11f9568805b04fc1a1813f02b200b403680910682011206fc6930582139c1f640458ba200640019299027e004c06f82c1100e0cec361926f010224940b4804d0092076483e804502fd037e5cb8136812304fc1a0801900064a6409f8159005a147c97d86c30582004c19d9165264e0c3c0d982fd2a423a4c4ac406d827e0b040ac802d0d86044c1a080f70676037c022c01900064a644b981bf027e0b04009926f02d2215403682fd008a54840484113a5f6044c25382f708fd03de00c80032532174406f897300460ab40df814e81bf000c94c801914ae04fc0ac802d02ce052a016c13f0686056494c80030ba205bc07b826f027e0d0400c8003253204fc009813712e60cec01680df02d22154036804d009205b206fc01312e60cec0168a3f037e04dc08c916501be51147478f1313f6085c0458182805b2d8c5d58b9f02522e8c5ab8659005904de01182ad02a503de94c800302b6) (ReplayFast.packedGroup 6 0xb6c186807a8017014c00080830002019c2e3807100a6020402a8a8d067e01e415d8315004e002c23b935f019a01944b6834f00f9002e0008071062a009c02a81c3001643e4043400b80aa01c400080670b8e0a340298081151a0cfc03c93cf0c1216dc00587cd015e25b43fb8089083e38e433b406780ce000404080550492014c546833f0dd601a49af802680cf01c40008067010e022c035800500fe0c5487c802681170004029808b00e1019e000805300e2019c035808b8626020e1a1807e80e3000403840678002001403f8a8d00ca0204029805504920cfc03c806712da0c54013803d01064daa043c0011922155c65640859c66155c6fe40838b9a040201ec03d0d261e1c932408180a602041a189b881031ecc000830712a501f6119807c80ff303c2ab8c0c80fb194419280e90ef61a0c414929480f72d4c2ab8b5080f331542ab8c5880ef0bac672406785760d3c35286590b764b4407488210eea200c1c384a100cd01ce0a384b724d901c6631855718d101ae5a68557169d019664c85571969018e1a9835105b501660e9805900020c1c5464059839600140958001061a2a3202ac053068a015400087d080ab014c1a28bd500a60d141a183070d51014e2078001106a014c183841280a7000441a8005061a18ca026c6b30d7e14b2015c005005501264c7830713a1011e30f860d189d0116330856c806f00dc01fc9bf00021e0201bc001000a00dc0c28b4a806f001401b830d128900de0008005030a2d6a01ac977034a24f2018c00126d900b60048f5d0ca6049a015c001024900a600088ae804f325c2ab8cb2804b53cc00288ae803300644af8291050e25c200cc28b050e274200bc19d14aa3ae41f98eb2802b10041f38eb4802325a44b1840912dd003e47588a501ae0e3c1e0839b0c1a41b2001c3d907ae02e46d34001801e0d0c00080b30006003c1a080052a52005400b801301520b0436081fd0d4616f495a833b0022139c41f80df0346146466e4017a82200561608005000202f405d80b300524cb418180a92532004a007c0870001000e000800310a5000600793770002000c0028019002d003e000800f002a49bc19d801900261b0c2f280310e6601cc1764019801e1b0c3664015801e1b0c00080050006009c00b86cf22ca006400786c300020b041808003000a005c94183430c36067c084802d00290066000800f0d86000c0028027002e443c16081410d9e000c000800513c24594007801725060b041a189250c36067c0b4802503da543c061827924ea0f5427581090a9623e400a80bf0032082c10886d71d49005652985551715003e00082c1001e009c10d801503ce16f436092b514c617941a188de804710447de8fc30cde3e8200ac0030002001400b9411001f00041a180270002003c0119299002a14ec1a080a1002a0cec009800513de25cc2f184cb299600ac4fd89d3050e27a45218a1d147a24dc4dd83c1069e022c04895211e5100ae5b58b9f170e066c3de808c8047000400792990ec600541a080050a5a008c0b1945b028a49a2011c295055a008c520903501c6041a013d26f0001003e00080050006003c00bc02b1471003e16080050d6e03d4079926e8003003c18b8001068a005c023800f007e03f200bc001068a005a012d50f21f5005e00780490209003e0008275001d0046136807a801f003c1528000801f00041a2801100020d140078017253200042ce942126ee4d0c3b382950a5a047c01386bd067a4ccc370817302a2034c2c182a3004a091c12f8093117a0312012c42f04920574038848f10e2469c05288dd13e2009476b866f1dbd009e9a19377004e07bc03140278b7e4dac93984fa802f00041a28003001e0e8c0238a04801f00041a2800f00234a64447400f808a003c297821509de0044101957c8023047c0cf8a31021a01547a587351849003e35b85e50da20eac29440018022005c8c080110002005c363800f0872154c37f807e801f000436394210022000c1bd8017062e31dc007889d0dfe01e200bc0010d8e000c1bd8035002e00042cd80010d8e000c1bd806526ee140c013843927a6195434e8011284219ac28d80591139009e00086c727a603e4029931b101a429440a86f70fba203c3f2801100060dec0328037113a013418b81f505be042c37c8dff0316009c06c927f00f1019601a80010d8e000c1bd801700021b1c035843927a603e4032931b102a1bdc2cd938100060dec363831701f2037463b850280d700d4000800306f61b1c00b80010d8e000c1bd8065062e01ac44e852d18ee01dc03cc55100fd01de000804d0b36000c1bd86c727a603e498d880d214a205437b87dd101e1f940088035062e07d416f85030caa042c37c8dff183a19d42b2818b08ea0a0c19f94d9004e02542d8874d01b2066420f81fb037101ae000800306f6098c01ac0010d8e4d0c01a80ac80cb02749c04035800200440ff80530002000c1bd80110d8e4d0c9e9869d062e03e406a85550abe01fc44e83ab047212a4903841701b20f4c9f38035069208dc28140538002000c1bd86c70a1213bc44e851b284101364af831512b90006000813c807f157c026400d8a7a2582000c09726ee00340089181012e014c00680112532005c01f800080a7004404b9299001a1b0c029843914ba016628f807d0f45)))) (q (q (ReplayFast.packedGroup 6 0x4d7c0094025860e003a010c00d000a008400ec343136600744ac891b0ab621cc4a74021800253aa00fc0011fc5007600081028037000401240158da6008a006c015001a4d7c4c840158042005487c898a802b008400a910f13261a944be801b131e00744c3847d269e013a00ec02112fa005400d898f1326149400e8989003e262c013868f0d6a13344c183930051009e01093c10029007e35993c0803b0054010852512fa006c4c78993003e13bc23d897e802b260402b80211326009c4c189810036263c4be801513120e6c30f8551093a261419f8979068a00744ae40298c3e016a00ac027130225f42868983094643e44c580151306006c4c78993130a53e401c8d74802b25f44c180cd1316264c00d898f0d4e263400a83770b761f64401800105c225da013c0211302127400585510a4643944c24021801a264200dc03d0042006c4bf4021807a25fc2ac8987001a21cc4c8401f8a4a4a0c00f90c51315007e4c186a712fa007cabf84a929f2013a00fc9830d4e25f4334804f0aca53e410e84a90de90076353897b069e04cc01d8655131a55ac9b5401b8aba260200bc6cd004500569f282a706ed003e011800f0002000c4d1935f221e26bc4cf856b133200544d28017135611f487690f9134d005e0008017135200544d2800f13324d7c4d780031346443c4cf856b0f0e1b3435989a70146068200bc001002a2694007899926be26bc887899f0006268c2b586cd0d66269c306805e802b000400780151336483493540158002000c2ac89a2801f002c001c0010006003400789ad10e6243a007c003001e003449b86cd0d6624c400a892f0b6e248c306928312520f0434d8873124e000450088b9027201041728f76802b0054001800f001a24dc49186cd0d6624c4941892907824d7c49c806d288a24d432a861321110056001800f001a24dc439810e801f000c0118873021e008c36686b310e64d7c0018001001e0d0419e81ad0022047c1b18009002a0c1c0d889bf139618347a8401590e6000c24e400f8046003c0018873093a0c1c485400f80461b34359887325064d7c0008005001e511401b833b06c6002400d840b002e005200dd4272aba00560378a4e801f0014366868d0d664a0c9af80030002012c19d840b07b20d8c004803726d6191c02890af002900363638022800f0004013400380020d0c01380230d9a0d0c9418001001e04e400186b307b21a34369800d0b464d7c00d82230456427414091692372097c19f85e10cf600dc00e800711c63dd4826906309ba259a00dc0230d9a0d0c9418001001e04e400186b307b21a34369800d0b464d7c13d8277054209e401b876f0c92178419f801d008a006c02987f30a2e1b5c0c8401d8002011c032401b80464d7c000800920cd003e01186cd0d1a1a3c3698003001a168c2d486b310e64a0c9af8001006a0d0c1a2833f003603b415582b1288a007c2a3801d0f7e45a409c800e803b0074017812100b9007e0118003001a1b343598343003603b43184011800201a2007c01b01da0f64011935f000243348dc935d0bca007400f803f047e1924215800f004200a425a8011207500a600083cf07c2198c4d240219fca3cc482190510c6e2fb480a401b800200b407390cd00ea00740f982228007006c001848b018602e401186cd0d66008415983430059008600180230d9a1acc000801b091602e4061937d0451006e001846d08d202e48b490cd21c246e400d80230da6008436681770d1e0cfc2a2815480070cfc0014017a996005a001c02900461b34359928326be02e40618343006e00b40018739005500b600081f104523ac2015c00100c500a605c80c30cf24df2011c02b005100369af8001006a0cfc00686cd0da621cc026928307b200049af8009002a06144a289bf000a1e0200aca4d002a411c1f78eb8801b1b343698873009a4a0c0ab859726be000409c800d228e43848b285af016e031c0729499000a1a041b38533067e41d401780ef028e07cc0bd80010092008c0c9872f0e5a44fc393814300590036941800122d21b343698873009a0f649af833f06c6019c8678343068a16bc39c8177016e0394a4c86810a86113401b81b700920024006824d0c2601a64c589a7060e2732033d28300021b343698873009a0f649af8343007e018e1b180090b95012602489aa808f1834023861f00c60c1c6a34065946e184c51a40638c1a187c660403da88a00a400089770d9a1ac44c986b5130625ec4c38d290ab6208448e8775067e0d144bc895d213e4e2c116898d007a114a02cc6851d25015e2ae897e80ab0d041564053998e330c3278cc4806b0cfc1b14027a6da00d2010c5a9132e1b3434784d08017014c1a1805300aa008419f800b05be01a401382db043e34949af86cd127e1acc031805702361dec32c8266804f014c02a8021067e002c1868307004e17c44c6938b0ef620a49af86cd03ee1acca0b8659148d009e00582df004201a40b28005029100860298081004201541248059067e1baa010c053067e0204005802100b2107c013806524ce0a3a013c0590382014c040807300421ccc03b402180b2002c0408055083e48ec0138065127e02140d387770f9e0c1c9de81f7000a0082032c41f06a6196c3258565045a44048ba956c804f002c16d8027000a0c1c2f840278016) (ReplayFast.packedGroup 3 0x84478e80431d49001e0fa80068027006c0078013040e07e41738029005d00c600d802903ea0ab2017c1f51fee03447f2827b055d00a601483410019004e00980611161004e0148013001900b653f8592802700b474d81f500024c44009802d001e00041e88044805b006c007830d005200b400d81f500aa3fda016cc230c5a305a00dc00f0622006c015802d001e0c3487c89cb006e4d8c4e693df01620d044af402d8006003c188830d03ea000400d8309139243e4366935f0d0a0d0434686b513aa17744e293470ad60164a8f81392986164c456402b801a00a60fa8030800f004c003402787ae0f64019818e8027)) (q (ReplayFast.packedGroup 2 0x1c4d7402b803a2752011c5230045004e00080128053002c012d10f004500861e08036800f0c1c003401da6be008a00dd0f90045006630680368027269418389ca801300940064007800e0082002c005003a001e015834103ea000400992890056001c1e8833b0062006c007830d0012257c00c8fd12012) (q (ReplayFast.packedGroup 1 0xe001800b000a003401280070daa006c001801f00260044004800f003227142b58021003a009c1ec8a7f008900768428f77005a17da003c01d0056) (ReplayFast.packedGroup 0 0x80150006008c01440038272000c2ef868d002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31759 : (runProg 6 (evenMask 217) (s31759,get4 s31759 0) p31759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h94 h96 h100 h116 h119
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s31759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7612,(R u1 Z4 1)⟩,⟨Z976,(R (R Z4860 u12 12) u76 76),Z976,Z976⟩,⟨Z1837,Z5276,Z1837,Z1837⟩,⟨(R (R Z2662 u116 116) u119 119),Z5784,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4140 u96 96),(R Z7828 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z4946,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z5457,Z2052,Z2052⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6793 u82 82),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4640,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z5021,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2238,(R (R Z5593 u96 96) u100 100),Z2238,Z2238⟩,⟨Z3355,(R Z6900 u119 119),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4789 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5155,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,(R Z5700 u100 100),Z2433,Z2433⟩,⟨Z3610,Z7323,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7684 u119 119),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z4876 u12 12) u76 76),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1911,(R Z5348 u96 96),Z1911,Z1911⟩,⟨Z2679,Z5827,Z2679,Z2679⟩⟩,⟨⟨Z298,(R Z4268 u100 100),Z298,Z298⟩,⟨Z1215,Z4965,Z1215,Z1215⟩,⟨Z2083,Z5478,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1458,Z5041,Z1458,Z1458⟩,⟨Z2271,(R Z5613 u96 96),Z2271,Z2271⟩,⟨Z3427,Z6988,Z3427,Z3427⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4805 u12 12) u76 76),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1734,Z5186,Z1734,Z1734⟩,⟨Z2472,Z5716,Z2472,Z2472⟩,⟨Z3661,(R Z7442 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7773,(R u1 Z45 1)⟩,⟨Z1072,(R (R Z4901 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1951,Z5385,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z5857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R Z4986 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2154 46),Z5500,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3059 121),(R Z6855 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,(R (R Z4754 u12 12) u76 76),Z620,Z620⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5066,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2334,(R Z5639 u96 96),Z2334,Z2334⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩,⟨⟨Z879,(R (R (R Z4827 u12 12) u76 76) u96 96),Z879,Z879⟩,⟨Z1773,Z5215,Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z5741,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3753,(R Z7484 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4046 u12 12) u76 76),(R Z7793 u119 119),Z141⟩,⟨Z1129,(R Z4924 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5432 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6756,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),(R Z4490 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1342 28),Z5005,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2212,Z5543,Z2212,Z2212⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z6883 u116 116) u119 119),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5122 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5665 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3550,(R Z7206 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z948,(R (R (R Z4843 u12 12) u76 76) u100 100),Z948,Z948⟩,⟨Z1821,(R Z5249 u100 100),Z1821,Z1821⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z5767,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3800,(R Z7532 u82 82),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,Z7634,(R u1 Z12 1)⟩,⟨Z980,(R (R Z4864 u12 12) u76 76),Z980,Z980⟩,⟨Z1879,Z5305,Z1879,Z1879⟩,⟨Z2667,Z5788,Z2667,Z2667⟩⟩,⟨⟨Z247,Z4179,(R (R Z7832 u116 116) u119 119),Z247⟩,⟨Z1194,Z4952,Z1194,Z1194⟩,⟨Z2059,Z5464,Z2059,Z2059⟩,⟨(R u57 Z2946 57),(R Z6798 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R u28 Z1396 28),Z5029,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2242,(R Z5600 u96 96),Z2242,Z2242⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5165,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,(R Z5704 u100 100),Z2441,Z2441⟩,⟨Z3617,Z7366,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7703 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z4883 u12 12) u76 76),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1921,(R Z5356 u100 100),Z1921,Z1921⟩,⟨Z2683,Z5839,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z310 7),Z4288,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1227,Z4972,Z1227,Z1227⟩,⟨(R u121 Z2115 121),Z5482,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6832,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4742 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5045,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5618 u96 96),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4809 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5191,Z1746,Z1746⟩,⟨Z2498,Z5727,Z2498,Z2498⟩,⟨Z3670,Z7457,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4020 u12 12) u76 76),Z7778,(R u65 Z66 65)⟩,⟨Z1076,(R Z4908 u96 96),Z1076,Z1076⟩,⟨(R (R Z1971 u110 110) u118 118),Z5399,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z5868,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4404,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z4990 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z5508,Z2171,Z2171⟩,⟨(R u28 Z3091 28),(R Z6861 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z635,(R (R Z4758 u12 12) u76 76),Z635,Z635⟩,⟨Z1553,Z5072,Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5646 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3517,Z7073,Z3517,Z3517⟩⟩,⟨⟨Z887,(R (R (R Z4831 u12 12) u76 76) u96 96),Z887,Z887⟩,⟨Z1790,Z5229,Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z5750,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7503 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4076 u100 100),Z7798,(R Z165 u12 12)⟩,⟨(R u7 Z1139 7),Z4929,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5436 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z6765 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R Z4504 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1347 28),Z5009,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2220,Z5549,Z2220,Z2220⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6887 u82 82),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4776 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1605 u79 79),(R Z5135 u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2404,(R Z5673 u100 100),Z2404,Z2404⟩,⟨Z3568,(R Z7225 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z961,(R (R (R Z4847 u12 12) u76 76) u100 100),Z961,Z961⟩,⟨Z1825,Z5260,Z1825,Z1825⟩,⟨Z2619,Z5771,Z2619,Z2619⟩,⟨Z3806,(R Z7548 u82 82),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R Z7642 u119 119),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),(R (R Z4868 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1895,(R Z5327 u96 96),Z1895,Z1895⟩,⟨Z2671,Z5800,Z2671,Z2671⟩⟩,⟨⟨Z288,(R Z4204 u96 96),(R Z7844 u116 116),Z288⟩,⟨Z1200,Z4956,Z1200,Z1200⟩,⟨Z2072,Z5468,Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z6806,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4712,Z473,Z473⟩,⟨(R u28 Z1403 28),Z5033,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2247,(R Z5604 u96 96),Z2247,Z2247⟩,⟨Z3386,(R Z6955 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4797 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5175,Z1706,Z1706⟩,⟨(R Z2451 u79 79),Z5708,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3642,(R Z7398 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u12 12) u76 76),Z7714,(R u65 Z32 65)⟩,⟨Z1030,(R (R Z4887 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1925,Z5365,Z1925,Z1925⟩,⟨Z2688,Z5845,Z2688,Z2688⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u96 96),Z4978,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),Z5491,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3045 121),(R Z6837 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z535,(R (R Z4746 u12 12) u76 76),Z535,Z535⟩,⟨(R u94 Z1479 94),Z5049,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5626 u96 96),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3472,(R Z7007 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5200,Z1758,Z1758⟩,⟨(R Z2505 u128 128),Z5731,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3694,Z7463,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4024 u12 12) u76 76),(R Z7785 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4914,Z1088,Z1088⟩,⟨(R (R Z1976 u110 110) u118 118),Z5410,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2827,Z6713,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),(R Z4428 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z4994 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5514 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z6867 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4762 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1560,Z5105,Z1560,Z1560⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5652 u96 96),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3524,(R Z7143 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z926,(R (R (R Z4835 u12 12) u76 76) u96 96),Z926,Z926⟩,⟨Z1808,(R Z5237 u96 96),Z1808,Z1808⟩,⟨Z2560,Z5756,Z2560,Z2560⟩,⟨Z3780,(R Z7513 u82 82),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4096,(R Z7810 u116 116),(R Z190 u100 100)⟩,⟨(R u7 Z1146 7),Z4936,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5441 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6780,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5013,Z1381,Z1381⟩,⟨Z2225,Z5566,Z2225,Z2225⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4781 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 Z1623 28),Z5141,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2418,(R Z5689 u100 100),Z2418,Z2418⟩,⟨Z3585,Z7261,Z3585,Z3585⟩⟩,⟨⟨Z968,(R (R Z4852 u12 12) u76 76),Z968,Z968⟩,⟨Z1829,Z5267,Z1829,Z1829⟩,⟨Z2634,Z5776,Z2634,Z2634⟩,⟨Z3824,Z7569,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7667,(R u65 Z20 65)⟩,⟨(R u28 Z988 28),(R (R Z4872 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1900,(R Z5342 u96 96),Z1900,Z1900⟩,⟨Z2675,Z5819,Z2675,Z2675⟩⟩,⟨⟨Z294,Z4244,(R (R Z7852 u116 116) u119 119),Z294⟩,⟨Z1205,Z4960,Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z5472,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6812,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z486,Z4732,Z486,Z486⟩,⟨(R u28 Z1412 28),Z5037,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2254,(R Z5609 u96 96),Z2254,Z2254⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨Z799,(R (R (R Z4801 u12 12) u76 76) u100 100),Z799,Z799⟩,⟨Z1724,Z5180,Z1724,Z1724⟩,⟨(R u46 Z2455 46),Z5712,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3649,(R Z7432 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3992 u12 12) u76 76),Z7769,(R u1 Z36 1)⟩,⟨Z1049,(R (R Z4892 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1931,Z5377,Z1931,Z1931⟩,⟨Z2719,Z5851,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4334,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z4982 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z5495,Z2131,Z2131⟩,⟨(R u121 Z3055 121),Z6851,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4750 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1499 u125 125),Z5054,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2304 46),(R Z5633 u96 96),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3491,(R Z7029 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4819 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1762 u100 100),(R Z5209 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2512 57),Z5735,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R Z7473 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4036 u12 12) u76 76),(R Z7789 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4920,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5424,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z6731,Z2836,Z2836⟩⟩,⟨⟨Z360,(R Z4462 u96 96),Z360,Z360⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5001 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,(R Z5519 u96 96),Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6876 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4766 u12 12) u76 76),Z653,Z653⟩,⟨Z1578,Z5114,Z1578,Z1578⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5658 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3534,(R (R Z7172 u116 116) u119 119),Z3534,Z3534⟩⟩,⟨⟨Z943,(R (R (R Z4839 u12 12) u76 76) u100 100),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z5245 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5763,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R Z7519 u82 82),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,Z7823,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z4941,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5449 u100 100),Z2041,Z2041⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z6788,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,Z5017,Z1387,Z1387⟩,⟨Z2232,(R (R Z5587 u96 96) u100 100),Z2232,Z2232⟩,⟨Z3341,Z6896,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4785 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5146,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,(R Z5695 u100 100),Z2427,Z2427⟩,⟨Z3594,Z7287,Z3594,Z3594⟩⟩,⟨⟨(R u28 Z972 28),(R (R Z4856 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1833,Z5271,Z1833,Z1833⟩,⟨Z2655,Z5780,Z2655,Z2655⟩,⟨Z3828,Z7598,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7622 u119 119),(R u1 Z5 1)⟩,⟨Z977,(R (R Z4861 u12 12) u76 76),Z977,Z977⟩,⟨Z1838,Z5285,Z1838,Z1838⟩,⟨(R Z2663 u116 116),Z5785,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4156,(R Z7829 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z4947,Z1182,Z1182⟩,⟨Z2053,Z5458,Z2053,Z2053⟩,⟨(R u57 Z2939 57),(R Z6794 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),Z5023,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2239,(R (R Z5595 u96 96) u100 100),Z2239,Z2239⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4790 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5156,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,(R Z5701 u100 100),Z2435,Z2435⟩,⟨Z3611,Z7332,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R (R Z7687 u116 116) u119 119),(R u65 Z25 65)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R Z4878 u12 12) u76 76),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z1914,(R Z5349 u96 96),Z1914,Z1914⟩,⟨Z2680,Z5830,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),Z4272,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1220,(R Z4966 u96 96),Z1220,Z1220⟩,⟨(R u57 Z2086 57),Z5479,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1461,Z5042,Z1461,Z1461⟩,⟨Z2274,(R Z5614 u96 96),Z2274,Z2274⟩,⟨Z3428,(R Z6990 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4806 u12 12) u76 76),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1735,Z5188,Z1735,Z1735⟩,⟨Z2485,Z5717,Z2485,Z2485⟩,⟨Z3663,(R Z7443 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7774 u116 116),(R u65 Z62 65)⟩,⟨Z1073,(R (R Z4903 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1954,Z5389,Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),Z5860,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),(R Z4987 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2160 u58 58),Z5502,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),Z6856,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z621,(R (R (R Z4755 u12 12) u76 76) u96 96),Z621,Z621⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5067,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2336,(R Z5642 u96 96),Z2336,Z2336⟩,⟨Z3503,Z7059,Z3503,Z3503⟩⟩,⟨⟨Z882,(R (R (R Z4828 u12 12) u76 76) u96 96),Z882,Z882⟩,⟨Z1787,Z5221,Z1787,Z1787⟩,⟨(R u121 Z2542 121),Z5742,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,(R (R Z7488 u116 116) u119 119),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,(R Z7794 u116 116),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R Z4925 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5433 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6758,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z365 71),(R Z4492 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1343 28),Z5006,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2214,Z5544,Z2214,Z2214⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6884,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4773 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5125 u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u46 Z2370 46),(R Z5668 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3551,Z7220,Z3551,Z3551⟩⟩,⟨⟨Z950,(R (R (R Z4844 u12 12) u76 76) u100 100),Z950,Z950⟩,⟨Z1822,(R Z5253 u100 100),Z1822,Z1822⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z5768,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3801,(R Z7536 u82 82),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,Z7636,(R u1 Z13 1)⟩,⟨(R u28 Z981 28),(R (R Z4865 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,Z5310,Z1885,Z1885⟩,⟨Z2668,Z5794,Z2668,Z2668⟩⟩,⟨⟨Z267,Z4184,(R Z7835 u116 116),Z267⟩,⟨Z1195,(R Z4953 u96 96),Z1195,Z1195⟩,⟨Z2064,Z5465,Z2064,Z2064⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6802 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4696,Z440,Z440⟩,⟨(R u28 Z1398 28),Z5030,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,(R Z5601 u96 96),Z2243,Z2243⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4794 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5166,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2444,(R Z5705 u100 100),Z2444,Z2444⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3976 u12 12) u76 76),Z7705,(R u65 Z29 65)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R Z4884 u12 12) u76 76),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z1922,(R Z5358 u100 100),Z1922,Z1922⟩,⟨Z2684,Z5841,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z314 7),Z4296,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u96 96),Z4973,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2117 121),Z5488,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6834,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4743 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5046,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2291 u76 76),(R Z5620 u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3469,Z7004,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4810 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5192,Z1755,Z1755⟩,⟨(R (R Z2501 u110 110) u128 128),Z5728,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3689,Z7458,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4021 u12 12) u76 76),Z7779,(R u65 Z68 65)⟩,⟨Z1077,Z4910,Z1077,Z1077⟩,⟨(R Z1973 u118 118),Z5401,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z5869,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z4991 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z5510 u96 96),Z2177,Z2177⟩,⟨(R (R Z3092 u58 58) u64 64),Z6863,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4759 u12 12) u76 76),Z644,Z644⟩,⟨Z1554,(R Z5090 u100 100),Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5648 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩,⟨⟨Z888,(R (R (R Z4832 u12 12) u76 76) u96 96),Z888,Z888⟩,⟨Z1791,Z5234,Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z5752,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3775,(R Z7508 u82 82),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4080,Z7799,(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),Z4931,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z5437 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,Z6770,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z369 71),(R Z4508 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1349 28),Z5010,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z5550,Z2222,Z2222⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R Z4777 u12 12) u76 76),Z683,Z683⟩,⟨(R u28 Z1611 28),(R Z5136 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2407,(R Z5676 u100 100),Z2407,Z2407⟩,⟨Z3581,Z7229,Z3581,Z3581⟩⟩,⟨⟨Z964,(R (R Z4849 u12 12) u76 76),Z964,Z964⟩,⟨Z1826,Z5263,Z1826,Z1826⟩,⟨Z2620,Z5772,Z2620,Z2620⟩,⟨Z3818,(R Z7557 u82 82),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7652,(R u1 Z17 1)⟩,⟨(R u28 Z985 28),(R (R Z4869 u12 12) u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1897,Z5330,Z1897,Z1897⟩,⟨Z2672,Z5810,Z2672,Z2672⟩⟩,⟨⟨Z289,(R Z4208 u100 100),(R (R Z7848 u116 116) u119 119),Z289⟩,⟨Z1201,Z4957,Z1201,Z1201⟩,⟨Z2076,Z5469,Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4716,Z476,Z476⟩,⟨(R u28 Z1405 28),Z5034,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2248,(R Z5606 u96 96),Z2248,Z2248⟩,⟨Z3388,(R (R Z6957 u82 82) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4798 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z5176,Z1712,Z1712⟩,⟨(R Z2452 u79 79),Z5709,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3644,(R Z7400 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3987 u12 12) u76 76),Z7723,(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4888 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u46 Z1926 46),Z5366,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2689,Z5846,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z318 71),(R Z4318 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1233 u96 96),(R (R Z4979 u96 96) u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z5492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6848,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4747 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u94 Z1481 94),Z5050,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2295,(R Z5628 u96 96),Z2295,Z2295⟩,⟨Z3473,(R Z7008 u119 119),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4816 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1759 u100 100),Z5201,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5732,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3696,(R Z7467 u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4028 u12 12) u76 76),(R Z7786 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4915,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5417,Z1977,Z1977⟩,⟨Z2828,Z6714,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z342 7),(R Z4440 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z4995 u100 100),Z1288,Z1288⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5515 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z6868 u119 119),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z650,(R (R Z4763 u12 12) u76 76),Z650,Z650⟩,⟨Z1566,Z5108,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5653 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3525,Z7158,Z3525,Z3525⟩⟩,⟨⟨Z938,(R (R (R Z4836 u12 12) u76 76) u96 96),Z938,Z938⟩,⟨(R Z1813 u100 100),(R Z5239 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2576,Z5757,Z2576,Z2576⟩,⟨Z3782,(R Z7514 u82 82),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4104,(R Z7813 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1148 7),Z4937,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5442 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6784,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4541,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5014,Z1384,Z1384⟩,⟨Z2226,Z5576,Z2226,Z2226⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4782 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5142,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2423,(R Z5691 u100 100),Z2423,Z2423⟩,⟨Z3589,Z7262,Z3589,Z3589⟩⟩,⟨⟨Z969,(R (R Z4853 u12 12) u76 76),Z969,Z969⟩,⟨Z1830,Z5268,Z1830,Z1830⟩,⟨Z2635,Z5777,Z2635,Z2635⟩,⟨Z3825,Z7572,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7671 u116 116),(R u65 Z21 65)⟩,⟨Z989,(R (R Z4873 u12 12) u76 76),Z989,Z989⟩,⟨Z1902,(R Z5343 u96 96),Z1902,Z1902⟩,⟨Z2676,Z5821,Z2676,Z2676⟩⟩,⟨⟨Z295,Z4248,Z295,Z295⟩,⟨Z1207,Z4961,Z1207,Z1207⟩,⟨Z2080,Z5474,Z2080,Z2080⟩,⟨Z3018,(R Z6816 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4733 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5038,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2256,(R Z5610 u96 96),Z2256,Z2256⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4802 u12 12) u76 76),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1726,Z5181,Z1726,Z1726⟩,⟨Z2459,Z5713,Z2459,Z2459⟩,⟨Z3651,Z7435,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u12 12) u76 76),Z7770,(R u1 Z38 1)⟩,⟨Z1062,(R (R Z4895 u12 12) u76 76),Z1062,Z1062⟩,⟨(R u46 Z1933 46),Z5380,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2735,Z5852,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4346,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z4983 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5496,Z2136,Z2136⟩,⟨(R u121 Z3056 121),Z6852,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z599,(R (R Z4751 u12 12) u76 76),Z599,Z599⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5056,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2306,(R Z5634 u96 96),Z2306,Z2306⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩,⟨⟨Z871,(R (R Z4824 u12 12) u76 76),Z871,Z871⟩,⟨Z1763,(R Z5210 u100 100),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z5736,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,Z7479,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4040 u12 12) u76 76),(R Z7790 u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1110 94),Z4921,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1987 7),Z5425,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z6748,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),(R Z4464 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1320 94),Z5002,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2198,Z5537,Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),Z6878,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4767 u12 12) u76 76),Z654,Z654⟩,⟨Z1579,(R (R Z5115 u96 96) u100 100),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5660 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3545,Z7173,Z3545,Z3545⟩⟩,⟨⟨Z944,(R (R (R Z4840 u12 12) u76 76) u100 100),Z944,Z944⟩,⟨Z1817,(R Z5246 u96 96),Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z5764,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3787,(R (R Z7520 u82 82) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4124,(R Z7825 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z4942,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R Z5451 u100 100),Z2042,Z2042⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),Z6789,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4616,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z5018,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,(R (R Z5588 u96 96) u100 100),Z2233,Z2233⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5149,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,(R Z5696 u100 100),Z2428,Z2428⟩,⟨Z3596,Z7295,Z3596,Z3596⟩⟩,⟨⟨Z973,(R (R Z4857 u12 12) u76 76),Z973,Z973⟩,⟨Z1834,Z5272,Z1834,Z1834⟩,⟨Z2659,Z5781,Z2659,Z2659⟩,⟨Z3829,Z7601,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z7628 u116 116),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),(R (R Z4862 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1839,Z5290,Z1839,Z1839⟩,⟨(R (R Z2664 u116 116) u119 119),Z5786,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4160,(R Z7830 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1189,Z4948,Z1189,Z1189⟩,⟨Z2055,Z5460,Z2055,Z2055⟩,⟨(R u57 Z2941 57),(R Z6795 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4668,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5024,Z1393,Z1393⟩,⟨Z2240,(R Z5598 u96 96),Z2240,Z2240⟩,⟨Z3359,Z6923,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4791 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5160,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z5702 u100 100),Z2438,Z2438⟩,⟨Z3613,(R Z7351 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7697,(R u65 Z26 65)⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R Z4881 u12 12) u76 76),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨Z1919,(R Z5350 u96 96),Z1919,Z1919⟩,⟨Z2681,Z5831,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z305 7),Z4284,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1221,Z4969,Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z5480,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z6830,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,(R (R Z4740 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z5043,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2280,(R Z5615 u96 96),Z2280,Z2280⟩,⟨Z3430,(R Z6991 u119 119),Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4807 u12 12) u76 76),Z811,Z811⟩,⟨Z1743,Z5189,Z1743,Z1743⟩,⟨Z2487,Z5723,Z2487,Z2487⟩,⟨Z3665,Z7453,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4010 u12 12) u76 76),(R Z7775 u119 119),(R u65 Z63 65)⟩,⟨Z1074,Z4904,Z1074,Z1074⟩,⟨Z1957,Z5390,Z1957,Z1957⟩,⟨Z2764,Z5864,Z2764,Z2764⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4372 u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1270 121),(R Z4988 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z5505,Z2164,Z2164⟩,⟨Z3069,Z6858,Z3069,Z3069⟩⟩,⟨⟨Z625,(R (R (R Z4756 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5069,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5643 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩,⟨⟨Z885,(R (R (R Z4829 u12 12) u76 76) u96 96),Z885,Z885⟩,⟨Z1788,(R Z5222 u96 96),Z1788,Z1788⟩,⟨(R u121 Z2544 121),Z5745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,(R Z7490 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4058,(R Z7795 u119 119),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),Z4926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5434 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6760,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),(R Z4494 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1344 28),Z5007,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2217,Z5545,Z2217,Z2217⟩,⟨(R (R Z3260 u125 125) u128 128),Z6885,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4774 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5132 u100 100),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2401,(R Z5671 u100 100),Z2401,Z2401⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩,⟨⟨Z952,(R (R (R Z4845 u12 12) u76 76) u100 100),Z952,Z952⟩,⟨Z1823,(R Z5255 u100 100),Z1823,Z1823⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z5769,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3803,(R (R Z7537 u82 82) u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,Z7639,(R u1 Z14 1)⟩,⟨Z982,(R (R Z4866 u12 12) u76 76),Z982,Z982⟩,⟨Z1893,Z5317,Z1893,Z1893⟩,⟨Z2669,Z5795,Z2669,Z2669⟩⟩,⟨⟨Z270,Z4188,(R Z7838 u116 116),Z270⟩,⟨Z1197,(R Z4954 u100 100),Z1197,Z1197⟩,⟨Z2070,Z5466,Z2070,Z2070⟩,⟨(R u121 Z2955 121),(R Z6803 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u28 Z1399 28),Z5031,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2244,(R Z5602 u96 96),Z2244,Z2244⟩,⟨Z3384,Z6942,Z3384,Z3384⟩⟩,⟨⟨Z773,(R (R Z4795 u12 12) u76 76),Z773,Z773⟩,⟨(R u65 Z1703 65),Z5170,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u79 79),(R Z5706 u100 100),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3633,Z7392,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3984 u12 12) u76 76),Z7707,(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4885 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1923,(R Z5360 u100 100),Z1923,Z1923⟩,⟨Z2685,Z5842,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z315 7),Z4304,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1230 u96 96),Z4974,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2119 121),Z5489,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6835,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4744 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u94 Z1475 94),Z5047,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5624 u96 96),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3470,Z7005,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4811 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,(R Z5196 u100 100),Z1756,Z1756⟩,⟨(R (R Z2503 u110 110) u128 128),Z5729,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3690,(R Z7460 u119 119),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4022 u12 12) u76 76),(R Z7780 u116 116),(R u65 Z70 65)⟩,⟨Z1079,Z4911,Z1079,Z1079⟩,⟨(R (R Z1974 u110 110) u118 118),Z5402,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5871,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4412,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z4992 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5511 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6864,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4760 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1556,Z5092,Z1556,Z1556⟩,⟨(R Z2347 u125 125),(R Z5649 u96 96),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3521,Z7137,Z3521,Z3521⟩⟩,⟨⟨Z890,(R (R (R Z4833 u12 12) u76 76) u96 96),Z890,Z890⟩,⟨Z1803,(R (R Z5235 u96 96) u100 100),Z1803,Z1803⟩,⟨(R u121 Z2551 121),Z5753,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3776,(R (R Z7510 u82 82) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4084,(R Z7801 u116 116),(R Z188 u76 76)⟩,⟨(R u7 Z1143 7),Z4932,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z5438 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,Z6776,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z5011,Z1358,Z1358⟩,⟨Z2223,Z5558,Z2223,Z2223⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4779 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1612 28),(R Z5137 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2411,(R Z5678 u100 100),Z2411,Z2411⟩,⟨Z3582,Z7231,Z3582,Z3582⟩⟩,⟨⟨Z966,(R (R Z4850 u12 12) u76 76),Z966,Z966⟩,⟨Z1827,Z5264,Z1827,Z1827⟩,⟨Z2623,Z5773,Z2623,Z2623⟩,⟨Z3822,(R (R Z7562 u82 82) u116 116),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7658 u116 116),(R u1 Z18 1)⟩,⟨Z986,(R (R Z4870 u12 12) u76 76),Z986,Z986⟩,⟨Z1898,Z5333,Z1898,Z1898⟩,⟨Z2673,Z5817,Z2673,Z2673⟩⟩,⟨⟨Z291,Z4236,(R Z7849 u116 116),Z291⟩,⟨Z1203,Z4958,Z1203,Z1203⟩,⟨(R Z2077 u100 100),Z5470,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4720,Z484,Z484⟩,⟨(R u28 Z1407 28),Z5035,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2250,(R Z5607 u96 96),Z2250,Z2250⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4799 u12 12) u76 76),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1715,Z5177,Z1715,Z1715⟩,⟨(R Z2453 u79 79),Z5710,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3645,(R (R Z7409 u82 82) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u12 12) u76 76),(R Z7728 u116 116),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z4889 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1928,Z5374,Z1928,Z1928⟩,⟨Z2690,Z5848,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1234 u96 96),(R Z4980 u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),Z5493,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z6849,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4748 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1485,Z5052,Z1485,Z1485⟩,⟨(R u46 Z2297 46),(R Z5630 u96 96),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3475,Z7018,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4817 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),Z5206,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,Z5733,Z2507,Z2507⟩,⟨Z3708,Z7469,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4030 u12 12) u76 76),Z7787,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4917,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5421,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z6722,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R Z4456 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1290 28),(R Z4999 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,(R Z5516 u96 96),Z2189,Z2189⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4764 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1568,Z5111,Z1568,Z1568⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5655 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3527,Z7167,Z3527,Z3527⟩⟩,⟨⟨Z940,(R (R (R Z4837 u12 12) u76 76) u96 96),Z940,Z940⟩,⟨(R Z1814 u100 100),(R Z5240 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5759,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3783,(R Z7515 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4108,(R (R Z7817 u116 116) u119 119),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1149 7),(R Z4939 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5444 u100 100),Z2030,Z2030⟩,⟨(R (R Z2900 u54 54) u64 64),Z6785,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,Z5015,Z1385,Z1385⟩,⟨Z2228,Z5580,Z2228,Z2228⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4783 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨Z2425,(R Z5692 u100 100),Z2425,Z2425⟩,⟨Z3591,(R Z7263 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z970,(R (R Z4854 u12 12) u76 76),Z970,Z970⟩,⟨Z1831,Z5269,Z1831,Z1831⟩,⟨Z2637,Z5778,Z2637,Z2637⟩,⟨Z3826,Z7581,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7680 u116 116),(R u65 Z22 65)⟩,⟨(R u28 Z990 28),(R (R Z4874 u12 12) u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1903,(R Z5345 u96 96),Z1903,Z1903⟩,⟨Z2677,Z5822,Z2677,Z2677⟩⟩,⟨⟨Z296,Z4254,Z296,Z296⟩,⟨Z1209,Z4962,Z1209,Z1209⟩,⟨(R Z2081 u100 100),Z5475,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),(R Z6817 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4735 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5039,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2259,(R Z5611 u96 96),Z2259,Z2259⟩,⟨Z3424,Z6983,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4803 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1728,Z5184,Z1728,Z1728⟩,⟨Z2461,Z5714,Z2461,Z2461⟩,⟨Z3654,Z7439,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3998 u12 12) u76 76) u96 96),Z7771,(R u1 Z39 1)⟩,⟨Z1067,(R (R Z4896 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1937,Z5381,Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z5854,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z4984 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),Z5498,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3057 121),Z6853,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z609,(R (R Z4752 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5063,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2310,(R Z5636 u96 96),Z2310,Z2310⟩,⟨Z3498,(R Z7032 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z875,(R (R Z4825 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1764 u100 100),Z5212,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2535 121),Z5737,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3746,(R Z7481 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4042 u12 12) u76 76),Z7791,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1116 94),Z4922,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1990 7),Z5426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z6751,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),(R Z4472 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5003,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2207,Z5538,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6879 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4768 u12 12) u76 76),Z657,Z657⟩,⟨Z1592,(R Z5117 u96 96),Z1592,Z1592⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5662 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3546,Z7179,Z3546,Z3546⟩⟩,⟨⟨Z945,(R (R (R Z4841 u12 12) u76 76) u100 100),Z945,Z945⟩,⟨Z1819,(R Z5247 u100 100),Z1819,Z1819⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5765,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3789,(R (R Z7521 u82 82) u119 119),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4132,(R Z7826 u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z4944,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5454,Z2047,Z2047⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R Z6791 u116 116),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4619,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z5019,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,(R (R Z5591 u96 96) u100 100),Z2236,Z2236⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),Z5150,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2429,(R Z5698 u100 100),Z2429,Z2429⟩,⟨Z3606,Z7298,Z3606,Z3606⟩⟩,⟨⟨Z974,(R (R Z4858 u12 12) u76 76),Z974,Z974⟩,⟨Z1835,Z5273,Z1835,Z1835⟩,⟨(R (R Z2660 u116 116) u119 119),Z5782,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3830,Z7602,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R Z7630 u116 116),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),(R (R Z4863 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,Z5296,Z1871,Z1871⟩,⟨(R Z2665 u119 119),Z5787,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4177,(R Z7831 u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z4951,Z1193,Z1193⟩,⟨Z2058,Z5463,Z2058,Z2058⟩,⟨(R u57 Z2945 57),(R Z6797 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1395 28),Z5026,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2241,(R Z5599 u96 96),Z2241,Z2241⟩,⟨Z3375,Z6928,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4792 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5163,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z5703 u100 100),Z2439,Z2439⟩,⟨Z3614,Z7362,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7701,(R u65 Z27 65)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R Z4882 u12 12) u76 76),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z1920,(R Z5351 u96 96),Z1920,Z1920⟩,⟨Z2682,Z5835,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z306 7),Z4286,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,Z4971,Z1224,Z1224⟩,⟨(R u121 Z2112 121),Z5481,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),Z6831,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4741 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5044,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2289 u100 100),(R Z5616 u96 96),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3443,Z7001,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4808 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5190,Z1744,Z1744⟩,⟨Z2489,Z5726,Z2489,Z2489⟩,⟨Z3666,Z7456,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u12 12) u76 76),Z7777,(R u65 Z65 65)⟩,⟨Z1075,Z4905,Z1075,Z1075⟩,⟨Z1963,Z5398,Z1963,Z1963⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z5866,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z334,(R Z4376 u100 100),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z4989 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z5507,Z2166,Z2166⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨Z632,(R (R Z4757 u12 12) u76 76),Z632,Z632⟩,⟨(R (R u94 Z1547 94) u96 96),Z5071,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5644 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3506,Z7070,Z3506,Z3506⟩⟩,⟨⟨Z886,(R (R (R Z4830 u12 12) u76 76) u96 96),Z886,Z886⟩,⟨Z1789,Z5225,Z1789,Z1789⟩,⟨(R u121 Z2547 121),Z5748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,(R (R Z7499 u82 82) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z164,(R Z4072 u96 96),(R (R Z7796 u116 116) u119 119),Z164⟩,⟨(R u7 Z1137 7),Z4927,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5435 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6761,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),(R Z4500 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1346 28),Z5008,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,Z5546,Z2219,Z2219⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z6886,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4775 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5133 u100 100),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2402,(R Z5672 u100 100),Z2402,Z2402⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩,⟨⟨Z958,(R (R (R Z4846 u12 12) u76 76) u100 100),Z958,Z958⟩,⟨Z1824,Z5258,Z1824,Z1824⟩,⟨Z2613,Z5770,Z2613,Z2613⟩,⟨Z3805,(R (R Z7538 u82 82) u119 119),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7641 u116 116),(R u1 Z15 1)⟩,⟨Z983,(R (R Z4867 u12 12) u76 76),Z983,Z983⟩,⟨Z1894,Z5320,Z1894,Z1894⟩,⟨Z2670,Z5797,Z2670,Z2670⟩⟩,⟨⟨Z286,(R Z4201 u96 96),Z7843,Z286⟩,⟨Z1198,Z4955,Z1198,Z1198⟩,⟨Z2071,Z5467,Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R (R Z6804 u82 82) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4708,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1401 28),Z5032,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2245,(R Z5603 u96 96),Z2245,Z2245⟩,⟨Z3385,(R Z6950 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z774,(R (R Z4796 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5173,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u79 79),(R Z5707 u100 100),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3635,(R (R Z7397 u116 116) u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3985 u12 12) u76 76),Z7713,(R u65 Z31 65)⟩,⟨Z1027,(R (R Z4886 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1924,Z5363,Z1924,Z1924⟩,⟨Z2686,Z5844,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1231,Z4977,Z1231,Z1231⟩,⟨(R u121 Z2121 121),Z5490,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),Z6836,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R (R Z4745 u12 12) u76 76),Z519,Z519⟩,⟨(R u94 Z1476 94),Z5048,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5625 u96 96),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3471,Z7006,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4812 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5198,Z1757,Z1757⟩,⟨(R (R Z2504 u110 110) u128 128),Z5730,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3691,Z7461,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4023 u12 12) u76 76),(R Z7781 u119 119),(R Z87 u82 82)⟩,⟨Z1082,Z4913,Z1082,Z1082⟩,⟨(R (R Z1975 u110 110) u118 118),Z5409,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2826,Z5872,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4416,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z4993 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5512 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6865,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4761 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1557,Z5095,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5650 u96 96),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3522,Z7140,Z3522,Z3522⟩⟩,⟨⟨Z917,(R (R (R Z4834 u12 12) u76 76) u96 96),Z917,Z917⟩,⟨Z1805,(R Z5236 u96 96),Z1805,Z1805⟩,⟨Z2556,Z5754,Z2556,Z2556⟩,⟨Z3778,(R (R Z7511 u82 82) u119 119),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4092,Z7808,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1145 7),Z4935,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5439 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z6779 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨Z1378,Z5012,Z1378,Z1378⟩,⟨Z2224,Z5559,Z2224,Z2224⟩,⟨Z3323,Z6890,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4780 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1614,Z5138,Z1614,Z1614⟩,⟨Z2413,(R Z5686 u100 100),Z2413,Z2413⟩,⟨Z3583,Z7258,Z3583,Z3583⟩⟩,⟨⟨Z967,(R (R Z4851 u12 12) u76 76),Z967,Z967⟩,⟨Z1828,Z5266,Z1828,Z1828⟩,⟨Z2632,Z5774,Z2632,Z2632⟩,⟨Z3823,(R (R Z7563 u82 82) u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7659 u119 119),(R u65 Z19 65)⟩,⟨(R u28 Z987 28),(R (R Z4871 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1899,(R (R Z5340 u96 96) u100 100),Z1899,Z1899⟩,⟨Z2674,Z5818,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4240,(R (R Z7851 u116 116) u119 119),Z293⟩,⟨Z1204,Z4959,Z1204,Z1204⟩,⟨(R Z2078 u100 100),Z5471,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,Z4724,Z485,Z485⟩,⟨(R u28 Z1409 28),Z5036,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2253,(R Z5608 u96 96),Z2253,Z2253⟩,⟨Z3399,Z6976,Z3399,Z3399⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4800 u12 12) u76 76) u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1723,Z5178,Z1723,Z1723⟩,⟨Z2454,Z5711,Z2454,Z2454⟩,⟨Z3647,(R Z7421 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3990 u12 12) u76 76),(R (R Z7732 u116 116) u119 119),Z35⟩,⟨Z1046,(R (R Z4891 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u46 Z1929 46),Z5375,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2691,Z5850,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z321 71),Z4330,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z4981 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6850,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4749 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1487,Z5053,Z1487,Z1487⟩,⟨(R u46 Z2299 46),(R Z5632 u96 96),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3489,Z7027,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4818 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u100 100),Z5208,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2509 57),Z5734,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7470,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4031 u12 12) u76 76),Z7788,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4919,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z6727,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R Z4457 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1302 28),(R Z5000 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2190,(R Z5517 u96 96),Z2190,Z2190⟩,⟨Z3231,Z6874,Z3231,Z3231⟩⟩,⟨⟨Z652,(R (R Z4765 u12 12) u76 76),Z652,Z652⟩,⟨Z1574,Z5113,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5657 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3528,(R Z7169 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z942,(R (R (R Z4838 u12 12) u76 76) u100 100),Z942,Z942⟩,⟨(R Z1815 u100 100),(R Z5242 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5761,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3784,(R Z7518 u82 82),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z194,Z4112,(R Z7822 u119 119),Z194⟩,⟨(R u71 Z1158 71),(R Z4940 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z5447 u100 100),Z2036,Z2036⟩,⟨(R (R Z2904 u54 54) u64 64),Z6786,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,Z5016,Z1386,Z1386⟩,⟨Z2230,Z5586,Z2230,Z2230⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4784 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z5145,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,(R Z5693 u100 100),Z2426,Z2426⟩,⟨Z3593,(R Z7276 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z971,(R (R Z4855 u12 12) u76 76),Z971,Z971⟩,⟨Z1832,Z5270,Z1832,Z1832⟩,⟨Z2638,Z5779,Z2638,Z2638⟩,⟨Z3827,(R Z7586 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7683 u116 116),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4875 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1905,(R Z5347 u96 96),Z1905,Z1905⟩,⟨Z2678,Z5826,Z2678,Z2678⟩⟩,⟨⟨Z297,(R Z4262 u96 96),Z297,Z297⟩,⟨Z1212,Z4963,Z1212,Z1212⟩,⟨(R Z2082 u100 100),Z5476,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3020 57),Z6820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4736 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,Z5040,Z1447,Z1447⟩,⟨Z2269,(R Z5612 u96 96),Z2269,Z2269⟩,⟨Z3425,Z6985,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z4804 u12 12) u76 76),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1729,Z5185,Z1729,Z1729⟩,⟨Z2463,Z5715,Z2463,Z2463⟩,⟨Z3658,Z7440,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4000 u12 12) u76 76) u96 96),Z7772,(R u1 Z41 1)⟩,⟨Z1070,(R (R Z4899 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u46 Z1939 46),Z5383,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4356,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),(R Z4985 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z5499,Z2151,Z2151⟩,⟨(R u121 Z3058 121),(R Z6854 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z615,(R (R Z4753 u12 12) u76 76),Z615,Z615⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5065,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2332,(R Z5637 u96 96),Z2332,Z2332⟩,⟨Z3500,(R Z7033 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z877,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z877,Z877⟩,⟨Z1765,Z5213,Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z5738,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3752,(R Z7482 u119 119),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4044 u12 12) u76 76),(R Z7792 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1125 u82 82) u118 118),Z4923,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u7 Z1992 7),Z5429,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2847,Z6755,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z363 71),(R Z4484 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5004,Z1341,Z1341⟩,⟨Z2210,Z5541,Z2210,Z2210⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6880 u119 119),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R (R Z4771 u12 12) u76 76) u96 96),Z663,Z663⟩,⟨Z1597,(R Z5121 u96 96),Z1597,Z1597⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5664 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3547,Z7193,Z3547,Z3547⟩⟩,⟨⟨Z947,(R (R (R Z4842 u12 12) u76 76) u100 100),Z947,Z947⟩,⟨Z1820,(R Z5248 u100 100),Z1820,Z1820⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z5766,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3799,(R Z7531 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4136,Z7827,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z4945,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2049,Z5456,Z2049,Z2049⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z6792 u119 119),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z5020,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,(R (R Z5592 u96 96) u100 100),Z2237,Z2237⟩,⟨Z3353,(R Z6899 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4788 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5153,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,(R Z5699 u100 100),Z2430,Z2430⟩,⟨Z3609,Z7303,Z3609,Z3609⟩⟩,⟨⟨(R u28 Z975 28),(R (R Z4859 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,Z5275,Z1836,Z1836⟩,⟨(R (R Z2661 u116 116) u119 119),Z5783,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3832,(R Z7603 u116 116),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31759 ok31759)
