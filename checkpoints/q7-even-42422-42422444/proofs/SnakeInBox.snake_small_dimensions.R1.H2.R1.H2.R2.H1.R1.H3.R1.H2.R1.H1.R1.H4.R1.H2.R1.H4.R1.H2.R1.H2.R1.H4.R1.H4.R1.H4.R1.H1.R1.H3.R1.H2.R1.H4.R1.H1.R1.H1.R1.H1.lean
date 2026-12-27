import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27163 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128657088397396) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 9150639028225121796196) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 891803991053746214) (lf 1679437) (lf 1679437)) (lf 8121147447)) (node (node (lf 385055) (lf 98967589650476) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 7305793433487435923464) (lf 12282388627) (lf 12282388627)) (lf 118761551593620) (lf 3211543)) (node (node (lf 117659959222418) (lf 126456051843126) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819325083) (lf 7010456383720266088468) (lf 12819325083) (lf 12819325083)) (lf 69825364451415) (lf 3260753)) (node (node (lf 123156108132508) (lf 123159932829786) (lf 123156108132508) (lf 123156108132508)) (node (lf 125908377247941) (lf 6789149504627947126816) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694) (lf 1277980))) (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510409228) (lf 6789077433839769534472) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 7969885249331675054128) (lf 6376005711) (lf 6376005711)) (lf 9372063017957162926262)) (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (node (lf 12148056213) (lf 6272559594774731063308) (lf 12148056213) (lf 12148056213)) (lf 9076770979996205891734) (lf 3277089)) (node (node (lf 981886983952629915) (lf 9150593966940080570422) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 738671708118220820) (lf 1564735) (lf 1564735)) (lf 15101264032) (lf 3342681)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 7969759141945038684196) (lf 127008023060679) (lf 127008023060679)) (lf 131407411765419) (lf 128654404042796))) (node (node (node (lf 13221798021) (lf 8412526031313100505116) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 7969732104954111623176) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 7969885253729721565240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140204243271870)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 7305604284502109274124) (lf 105015642841239) (lf 105015642841239)) (lf 12691900407449987481672) (lf 3408183)) (node (node (lf 10537361549) (lf 9371972912422530613306) (lf 10537361549) (lf 10537361549)) (node (lf 9371806279240076607646) (lf 882786897133862932) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8634112179769926238370) (lf 3539301)) (node (node (lf 1026919682161262724) (lf 9371972920119112007752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 882795692287361060) (lf 48933166948361) (lf 48933166948361)) (lf 16040943823) (lf 139650191573046))) (node (node (node (lf 9887797121270329483268) (lf 9150485866255372320796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583343) (lf 792708306576998408) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 891820483728162884) (lf 14698569875) (lf 14698569875)) (lf 3326217)) (node (node (lf 117110136348821) (lf 8412670159695316156468) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 738667311011233804) (lf 8120639541) (lf 8120639541)) (lf 1117015867454554312) (lf 3211591)) (node (node (lf 6375858207) (lf 139651667968076) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 7010483408616565243930) (lf 1613893) (lf 1613893)) (lf 16040911075) (lf 3359091)) (node (node (lf 2617548809) (lf 9371999948313946046548) (lf 2617548809) (lf 2617548809)) (node (lf 58829979623499) (lf 8781442903887011250214) (lf 58829979623499) (lf 58829979623499)) (lf 974899) (lf 2080894)))) (node (node (node (node (lf 548899) (lf 123159664394326) (lf 548899) (lf 548899)) (node (lf 837765199746654370) (lf 5682227753418909384712) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388872717) (lf 7010555475006696325162) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 1433745) (lf 9371756731943835041836) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 891787498379329544) (lf 1482805) (lf 1482805)) (lf 48934106488855) (lf 3162395)) (node (node (lf 50031738724379) (lf 7822320307239519846454) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 7969687075554907602964) (lf 105015911276715) (lf 105015911276715)) (lf 105785658228184424395685918) (lf 3391829)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 7969885240535582031904) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892553) (lf 123155772080156))) (node (node (node (lf 4630618117) (lf 136354877866086) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 5903651732698609958920) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 7231979461982978293816) (lf 7449731147) (lf 7449731147)) (lf 16712130745)) (node (node (lf 5436219409) (lf 9150539918246993887276) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 7231790286609372577804) (lf 31339772698647) (lf 31339772698647)) (lf 53332287348821) (lf 3408169)) (node (node (lf 18143888236565) (lf 112162668904506) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 747678907372978196) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 7181475939) (lf 3473755)) (node (node (lf 6778363941) (lf 139654620758136) (lf 6778363941) (lf 6778363941)) (node (lf 1035945575462789314) (lf 792723699739787300) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 130857655943338) (lf 109963242962996))) (node (node (node (lf 1188989885118226436) (lf 102265050841116) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4228243495) (lf 7231871349203642138632) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8781560007372927746104) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 6125039685380314759180) (lf 135802505322647) (lf 135802505322647)) (lf 123709622509769) (lf 3391803)) (node (node (lf 10537312397) (lf 125357748158536) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 6789140491931134230550) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 3457383)) (node (node (lf 3691372583) (lf 8043744298613848326220) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 7969885242734605287460) (lf 119310502125765) (lf 119310502125765)) (lf 17114718415) (lf 123157785346106))) (node (node (node (lf 112710479126669) (lf 8265096193911231774748) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 7231952413996934955016) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 108857960038470) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260685)) (node (node (lf 954862087519248530) (lf 9150548929844295155764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136351858475188) (lf 7010555458514021908492) (lf 136351858475188) (lf 136351858475188)) (lf 1558297154224275482) (lf 3342663)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 7969714100451206758426) (lf 55531042086981) (lf 55531042086981)) (lf 16040911047) (lf 3375481)) (node (node (lf 3825606693) (lf 9150593984532266614870) (lf 3825606693) (lf 3825606693)) (node (lf 12175328519692063694914) (lf 7453313359374526644262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1666396739890462770) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 7453115184498247565320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758972100) (lf 7305739412282139934768) (lf 13758972100) (lf 13758972100)) (lf 16712130775)) (node (node (lf 1695919) (lf 112161729380396) (lf 1695919) (lf 1695919)) (node (lf 1387139475112755220) (lf 972852292208951304) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311441748119) (lf 3326235)) (node (node (lf 120407194837147) (lf 7896161326730020814902) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 7010483405318030360596) (lf 855786745484361882) (lf 855786745484361882)) (lf 6510338129) (lf 3539285)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 7305658340891777351716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136354878750920) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 720650712538939400) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7305793459875714990136) (lf 13893198023) (lf 13893198023)) (lf 8523735135)) (node (node (lf 10805715081) (lf 9371954890327439704108) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855654) (lf 7969660049559096819724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66526963769431) (lf 3457325)) (node (node (lf 1279039888305635348) (lf 125356808634426) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866527) (lf 7010591491709087449108) (lf 140200551866527) (lf 140200551866527)) (lf 15772459235) (lf 3318163)) (node (node (lf 125905692565667) (lf 9150539933640156676168) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 7305739405685070168100) (lf 44535120453701) (lf 44535120453701)) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 13422895236) (lf 117658213859356) (lf 13422895236) (lf 13422895236)) (node (lf 11879702695) (lf 7969741112153366380552) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 7305793463174249873470) (lf 14430150867) (lf 14430150867)) (lf 3260675)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 7305631306099873546252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136904298930389) (lf 3309887)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7231952421693516349462) (lf 13624713411) (lf 13624713411)) (lf 15369789605) (lf 3441003)) (node (node (lf 127005875298467) (lf 9150621000632472748108) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 972867685774458916) (lf 119310502125705) (lf 119310502125705)) (lf 140203773485231) (lf 1736788))) (node (node (node (lf 774704907479523460) (lf 9371927859933582409756) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959857203) (lf 7969822176946659196936) (lf 3959857203) (lf 3959857203)) (lf 119311307530437) (lf 3244303)) (node (node (lf 1237015) (lf 8634112153373526245428) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7305739392490930634764) (lf 1531963) (lf 1531963)) (lf 14698496154) (lf 3195211)) (node (node (lf 1297054836638056464) (lf 139652204838996) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111478853827) (lf 7305739400187512029210) (lf 117111478853827) (lf 117111478853827)) (lf 15503777959) (lf 3539321)) (node (node (lf 1333096279248781348) (lf 9150593986731289870426) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 129206375243971) (lf 8781478932684030279718) (lf 129206375243971) (lf 129206375243971)) (lf 1859795) (lf 117661435084876)))) (node (node (node (node (lf 106663500726404) (lf 139652607492186) (lf 106663500726404) (lf 106663500726404)) (node (lf 24741897609229) (lf 6051198663690790535176) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758922892) (lf 7305793455477668479024) (lf 13758922892) (lf 13758922892)) (lf 17114783927)) (node (node (lf 2214731789) (lf 125355869110316) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 5682263784414951669772) (lf 99517816152213) (lf 99517816152213)) (lf 135804116066455) (lf 3522845)) (node (node (lf 120409073901723) (lf 9371909859828724056118) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482925) (lf 7969714097152671875092) (lf 1482925) (lf 1482925)) (lf 6510223393) (lf 3178841)) (node (node (lf 12013854883) (lf 128658162139236) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347394) (lf 7010528450110397169700) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1630363545429098538) (lf 116559775957036))) (node (node (node (lf 11074117765) (lf 8412490002516081475612) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 6789140484234552836104) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 882806688343162936) (lf 53331750363153) (lf 53331750363153)) (lf 17114775790)) (node (node (lf 1204243) (lf 7896026217641687826484) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 6125012663782550487052) (lf 105015777091735) (lf 105015777091735)) (lf 66526426865737) (lf 3424565)) (node (node (lf 88521223397525) (lf 139650460008506) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196298414) (lf 7969822183543728963604) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15504007363) (lf 3391845)) (node (node (lf 125906229436549) (lf 8634058121173113978952) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 828752497698340900) (lf 44535120453641) (lf 44535120453641)) (lf 13503584176538181550126) (lf 116560447045686))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226795) (lf 6789194527430081380360) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 7969885257028256448574) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 10182981046450943836164) (lf 9150485879449511854132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 7010501415318493364236) (lf 1515577) (lf 1515577)) (lf 1008925627905638600) (lf 3195205)) (node (node (lf 4228112411) (lf 125358016593996) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 891795194960723990) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3244399)) (node (node (lf 126456052433063) (lf 8412724220483030745172) (lf 126456052433063) (lf 126456052433063)) (node (lf 13490495625) (lf 6789194543922755797030) (lf 13490495625) (lf 13490495625)) (lf 1958065) (lf 1867876))) (node (node (node (lf 918828892453707908) (lf 9150593952646429409308) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170915) (lf 7305766411889671651336) (lf 12148170915) (lf 12148170915)) (lf 118761551708356) (lf 3195157)) (node (node (lf 10256777044239291965458) (lf 116560447045686) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1414164371814629402) (lf 7969885229540465754124) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 69825498701911) (lf 3539277)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747322053) (lf 6789140497428692369440) (lf 117111747322053) (lf 117111747322053)) (lf 135805726941383) (lf 3383707)) (node (node (lf 58827831877675) (lf 9150621011627589025888) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228418) (lf 7969849215037097885734) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2023543) (lf 117661971955796))))) (node (node (node (node (node (lf 548869) (lf 136353669906516) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 9372063007504822370404) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7969885243834116915238) (lf 44535388921925) (lf 44535388921925)) (lf 8523800679)) (node (node (lf 647215) (lf 7822230229749414133804) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 7453367386077380771848) (lf 12550824099) (lf 12550824099)) (lf 1761367) (lf 3227927)) (node (node (lf 117659959279767) (lf 128655075131446) (lf 117659959279767) (lf 117659959279767)) (node (lf 12550824107) (lf 7231817312605183361044) (lf 12550824107) (lf 12550824107)) (lf 69825364451359) (lf 3293521)) (node (node (lf 123156108132496) (lf 125358956118106) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289221) (lf 747685504442744864) (lf 117111747289221) (lf 117111747289221)) (lf 1892581) (lf 109961632350236))) (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 7231799291609604079624) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7969903263730184568880) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 5435957257) (lf 9150485875051465343020) (lf 5435957257) (lf 5435957257)) (node (lf 828761849185206420) (lf 6493920523659648335884) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108004270018969750) (lf 3326241)) (node (node (lf 981886983818403986) (lf 9150611981338590085174) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576148527) (lf 7969732111551181389844) (lf 34638576148527) (lf 34638576148527)) (lf 15101264032) (lf 3359067)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 6789194542823244169252) (lf 127008023044291) (lf 127008023044291)) (lf 129207851638955) (lf 136350985551916))) (node (node (node (lf 1122313) (lf 8486313007608072929308) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 6272640657369000624136) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 891813887597920312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040505)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 693631313797922828) (lf 100617327796375) (lf 100617327796375)) (lf 123709622509781) (lf 3473719)) (node (node (lf 88521223348365) (lf 116561655005256) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 891794095449096212) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 9150639012831959007304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 7969876235535350530084) (lf 48933703852041) (lf 48933703852041)) (lf 16040943791) (lf 1523770))) (node (node (node (lf 9887797121271134814221) (lf 9371846795140289593372) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1450033) (lf 7969786148149640167432) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 7969885260326791331908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178765)) (node (node (lf 117110136283269) (lf 8486457135990288580660) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 6789149493632830849036) (lf 136901614297269) (lf 136901614297269)) (lf 1794139) (lf 3227975)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 7231844337501482516506) (lf 46734412161093) (lf 46734412161093)) (lf 15504007367) (lf 3424627)) (node (node (lf 3825606695) (lf 9372062998708729348180) (lf 3825606695) (lf 3825606695)) (node (lf 12175256455500821782594) (lf 7010591501604692099110) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 811091) (lf 112163608428616)))) (node (node (node (node (lf 1161964990027153412) (lf 125358687682646) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1053937981860438178) (lf 5903588682303826657288) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1495237412451287052) (lf 7969786166841337839658) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986667575)) (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 7969885227341442498568) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 52232641372183) (lf 3195163)) (node (node (lf 10404224882845128286226) (lf 8265042165009354391606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015911276699) (lf 6051252713483388846100) (lf 105015911276699) (lf 105015911276699)) (lf 1843297) (lf 3424597)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 6272640672762163413028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040037) (lf 125354795368476))) (node (node (node (lf 4630683653) (lf 136355146301546) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 6789095448238279049224) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7305766438277950718008) (lf 6375989319) (lf 6375989319)) (lf 16711884985)) (node (node (lf 9731940489) (lf 9371900847131911159852) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 7305577262904345001996) (lf 34638307680295) (lf 34638307680295)) (lf 48934106603593) (lf 3195179)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 7453250299084138692628) (lf 105015911309487) (lf 105015911309487)) (lf 6778806339) (lf 3490139)) (node (node (lf 6778429477) (lf 7822338331533634011208) (lf 6778429477) (lf 6778429477)) (node (lf 1035945575865450695) (lf 7969786163542802956324) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 129207784521898) (lf 117659824472116))) (node (node (node (lf 9664798852) (lf 109961632350236) (lf 9664798852) (lf 9664798852)) (node (lf 7449468967) (lf 7305658325498614562824) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 972878680488017976) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 6789122472035066576908) (lf 135801968320663) (lf 135801968320663)) (lf 136904298930391) (lf 3162431)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 7969732112650693017622) (lf 5570617411) (lf 5570617411)) (lf 1603336999258325028) (lf 3539303)) (node (node (lf 6912598055) (lf 9150548943038434689100) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 891802892481642532) (lf 13490512069) (lf 13490512069)) (lf 17114718383) (lf 136351925076026))) (node (node (node (lf 112711552868493) (lf 8043744272225569259548) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 7305739390291907379208) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522515988) (lf 972886377472131142) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326221)) (node (node (lf 954862087049461892) (lf 8412724202890844700724) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 7969786150348663422988) (lf 136351858475188) (lf 136351858475188)) (lf 1558295504352788506) (lf 3457353)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 6789140494130157486106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911015) (lf 3408249)) (node (node (lf 3288637449) (lf 9371954913417183887446) (lf 3288637449) (lf 3288637449)) (node (lf 120410416455883) (lf 828753596270444582) (lf 120410416455883) (lf 120410416455883)) (lf 2023651) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 630578719991365640) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 7453313364872084783152) (lf 112713499443340) (lf 112713499443340)) (lf 16712130743)) (node (node (lf 113261375897744) (lf 116559775957036) (lf 113261375897744) (lf 113261375897744)) (node (lf 12416622771) (lf 74773099577352) (lf 12416622771) (lf 12416622771)) (lf 135804250415303) (lf 3375389)) (node (node (lf 120407060603027) (lf 8486457137089800208438) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532085) (lf 7231844334202947633172) (lf 1532085) (lf 1532085)) (lf 53332689952801) (lf 3359063)) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 747687703466000420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227) (lf 98967589650476))) (node (node (node (lf 11074084997) (lf 7379472334386467536924) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 7969714090555602108424) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 7453367412465659838520) (lf 16040714443) (lf 16040714443)) (lf 8523604031)) (node (node (lf 11879456905) (lf 9371972904725949218860) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 666609716973174796) (lf 105015777091763) (lf 105015777091763)) (lf 66526426882121) (lf 3522861)) (node (node (lf 1279039888305635340) (lf 126456320278586) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833775) (lf 7231952420594004721684) (lf 140200551833775) (lf 140200551833775)) (lf 15369789635) (lf 3342687)) (node (node (lf 125906229436579) (lf 9371900862525073948744) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 7453313358275015016484) (lf 48933166964805) (lf 48933166964805)) (lf 61030076833871) (lf 128654940913716))) (node (node (node (lf 13422952585) (lf 119857237147676) (lf 13422952585) (lf 13422952585)) (node (lf 12819243183) (lf 8781397851398063046664) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 882809985938522174) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 720652911562194956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136903762026697) (lf 3350935)) (node (node (lf 4228128799) (lf 116561923440716) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 828744800177422358) (lf 14161584323) (lf 14161584323)) (lf 15369543845) (lf 3457387)) (node (node (lf 100067236438178) (lf 9150639015030982262860) (lf 100067236438178) (lf 100067236438178)) (node (lf 13490512009) (lf 6494019617145101828134) (lf 13490512009) (lf 13490512009)) (lf 140203773452495) (lf 1753174))) (node (node (node (lf 918820095555379332) (lf 8412724189696705167388) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959873587) (lf 828737104535552008) (lf 3959873587) (lf 3959873587)) (lf 119311307530389) (lf 3260687)) (node (node (lf 1252030385236402194) (lf 8264979114614571089974) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638576050203) (lf 7453313345080875483148) (lf 34638576050203) (lf 34638576050203)) (lf 120410617757850) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 119861129461846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289283) (lf 7453313352777456877594) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599) (lf 3187075)) (node (node (lf 1333096278577676296) (lf 9150621008329054142554) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 129207314784459) (lf 7231979452087373643814) (lf 129207314784459) (lf 129207314784459)) (lf 1859763) (lf 123158993305676)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 6493920521460625080328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 882802289357127728) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 12416622757) (lf 5903624713299868942348) (lf 12416622757) (lf 12416622757)) (lf 1108004270019068102) (lf 3178785)) (node (node (lf 120409073868947) (lf 9150566945342316298294) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482909) (lf 6493992585651732906004) (lf 1482909) (lf 1482909)) (lf 1843416) (lf 3211609)) (node (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854519879) (lf 7305676355290286866468) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1630361895557480490) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 8486276978811053899804) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 7231862342004387381256) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 8781532985775163473976) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271870)) (node (node (lf 1543675923) (lf 9150404814656219037748) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 6789095450437302304780) (lf 101717107859607) (lf 101717107859607)) (lf 66526963769417) (lf 3473717)) (node (node (lf 88521223397517) (lf 7527172404258653405242) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298398) (lf 8781478922788425629716) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15504007331) (lf 3424613)) (node (node (lf 810742502000967812) (lf 9150566955237920948296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 8781478931584518651940) (lf 48933166964745) (lf 48933166964745)) (lf 110621361574202983892762670) (lf 123157516910646))) (node (node (node (lf 42334217805837) (lf 128653330300956) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 7231916385199915925512) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 891817186132803646) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 117108525670547) (lf 8633995059783214399540) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 7305649320498383061004) (lf 3825655861) (lf 3825655861)) (lf 1117015867454570708) (lf 3227973)) (node (node (lf 6375596059) (lf 126457528238156) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 6051252716781923729434) (lf 15235342531) (lf 15235342531)) (lf 13208400242012121219142) (lf 3285391)) (node (node (lf 1035927981531652258) (lf 9150593983432754987092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270217) (lf 7305703377987562766374) (lf 14564270217) (lf 14564270217)) (lf 1949872) (lf 1884262))) (node (node (node (lf 253969) (lf 9371954881531346681884) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 855758701360300040) (lf 12148170899) (lf 12148170899)) (lf 118761551708308) (lf 3227925)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 6051225691885624573972) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 53332690001951) (lf 3178833)) (node (node (lf 123705863938193) (lf 128657222615126) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 7453223284083444187168) (lf 125907840344261) (lf 125907840344261)) (lf 135805726941351) (lf 94568469331996)) (node (node (lf 10994520702001000833058) (lf 9371981940512506298464) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1053962173398221003) (lf 7305793449980110340134) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8523817079) (lf 123159530176596))))) (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 9150639029324633423974) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 972868784883367974) (lf 44535388921869) (lf 44535388921869)) (lf 8523800663)) (node (node (lf 1216014783430770704) (lf 8264952087519248678956) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12550824083) (lf 882780299124572168) (lf 12550824083) (lf 12550824083)) (lf 52232775721031) (lf 3277079)) (node (node (lf 963870386419851410) (lf 136351656640566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12550824091) (lf 7305604288900155785236) (lf 12550824091) (lf 12550824091)) (lf 105784551419033653416149022) (lf 3342673)) (node (node (lf 123156108116112) (lf 126458467762266) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907840311429) (lf 7305739403486046912544) (lf 125907840311429) (lf 125907840311429)) (lf 16711999717) (lf 116558702215196))) (node (node (node (lf 1409392645) (lf 128658162139236) (lf 1409392645) (lf 1409392645)) (node (lf 11879686315) (lf 7305586267904576503816) (lf 11879686315) (lf 11879686315)) (node (lf 5302214727) (lf 972874282441506864) (lf 5302214727) (lf 5302214727)) (lf 1693419988264353848)) (node (node (lf 3288604689) (lf 9150503889449974857772) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 6789068428839538032652) (lf 1499191) (lf 1499191)) (lf 1108003719927611542) (lf 3227943)) (node (node (lf 981886983952621714) (lf 9150639002936354357302) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216705591) (lf 738671709057744916) (lf 69823216705591) (lf 69823216705591)) (lf 1859683) (lf 3391835)) (node (node (lf 3557072931) (lf 136355146301546) (lf 3557072931) (lf 3557072931)) (node (lf 963883583378350274) (lf 7010555471708161441828) (lf 963883583378350274) (lf 963883583378350274)) (lf 130857656139978) (lf 100067638165556))) (node (node (node (lf 4899020805) (lf 100066027552796) (lf 4899020805) (lf 4899020805)) (node (lf 4228243499) (lf 6494001586253917896712) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 909828285167910968) (lf 1728595) (lf 1728595)) (lf 1040481)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 7969687071156861091852) (lf 105015642742935) (lf 105015642742935)) (lf 119311441764553) (lf 3522871)) (node (node (lf 10805813397) (lf 117661166649416) (lf 10805813397) (lf 10805813397)) (node (lf 4765294659) (lf 909808493958610964) (lf 4765294659) (lf 4765294659)) (lf 195719848542276) (lf 3408231)) (node (node (lf 1026919682631049348) (lf 9371999941716876279880) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039095364) (lf 882795693226885156) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 17114718439) (lf 116560715481146))) (node (node (node (lf 9887797121271134789636) (lf 7896161312436369653788) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719405) (lf 8781442887394336833544) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 972885277557784644) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 810733704834072708) (lf 8634031088580233429044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 7010528436916257636364) (lf 12416630964) (lf 12416630964)) (lf 52232909840411) (lf 3260743)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 7305631313796454940698) (lf 55530505183301) (lf 55530505183301)) (lf 15504007335) (lf 3506547)) (node (node (lf 3288653833) (lf 9150566962934502342742) (lf 3288653833) (lf 3288653833)) (node (lf 12175328513094859710530) (lf 7231952430489609371686) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 811059) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 6789032397843495747592) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1495239061920055308) (lf 7969822195638356869162) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17114800375)) (node (node (lf 1433759) (lf 7896026213243641315372) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869908) (lf 891787499318853640) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 103367511432038939215151174) (lf 3244315)) (node (node (lf 10404368998033204142098) (lf 7822338321638029361206) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015911211163) (lf 6125039689778361270292) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018385) (lf 3473749)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 6494001601647080685604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876169) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 6641602571436743295004) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 6789122469836043321352) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 855785089639366712) (lf 7449731143) (lf 7449731143)) (lf 136905708208312)) (node (node (lf 10805715085) (lf 8412724198492798189612) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 7453151215494289850380) (lf 34638307581975) (lf 34638307581975)) (lf 66526426882133) (lf 3260715)) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 6789194534027151147028) (lf 140200551866551) (lf 140200551866551)) (lf 7181492323) (lf 3162463)) (node (node (lf 55528894341157) (lf 9150503904843137646664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442498) (lf 7010591500505180471332) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1071985919098699946) (lf 123157382692916))) (node (node (node (lf 109960827576452) (lf 112160655638556) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 7453232278088559411208) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 101161378644024) (lf 6107586627) (lf 6107586627)) (lf 3195139)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7010483400919983849484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136903762043081) (lf 3211583)) (node (node (lf 1302559) (lf 128656283091016) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 6789149499130388987926) (lf 6644359235) (lf 6644359235)) (lf 195719848296484) (lf 3359083)) (node (node (lf 6912663591) (lf 9150593979034708475980) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 972867685371740196) (lf 110514274869385) (lf 110514274869385)) (lf 140203773485287) (lf 1638472))) (node (node (node (lf 112710479093893) (lf 9150548916650155622428) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 7453313342881852227592) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 118753564754000) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 8634103146174271488052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16644513974) (lf 7010591487311040937996) (lf 16644513974) (lf 16644513974)) (lf 14698561738) (lf 3490121)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 6789149501329412243482) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959) (lf 3449251)) (node (node (lf 3825508361) (lf 9150639020528540401750) (lf 3825508361) (lf 3825508361)) (node (lf 129206509478091) (lf 7969822193439333613606) (lf 129206509478091) (lf 129206509478091)) (lf 2023635) (lf 136352864600136)))) (node (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 5682263782215928414216) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758972044) (lf 7969822198936891752496) (lf 13758972044) (lf 13758972044)) (lf 17114783975)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 972852292611670024) (lf 101716973740181) (lf 101716973740181)) (lf 119311441649815) (lf 3440925)) (node (node (lf 120409073885339) (lf 8486466144289054965814) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532077) (lf 7305631310497920057364) (lf 1532077) (lf 1532077)) (lf 6510338081) (lf 3424599)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 7969741127546529169444) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 100067101294636))) (node (node (node (lf 13221568645) (lf 7527046286976412385308) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 6125057697579801018376) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 882806687403638840) (lf 16040714439) (lf 16040714439)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 100067638165556) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 8781316788803793485836) (lf 101717107957927) (lf 101717107957927)) (lf 53332287332425) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 128655343566906) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 7305739396888977145876) (lf 140200551833759) (lf 140200551833759)) (lf 15369789603) (lf 3514795)) (node (node (lf 125906229502117) (lf 8265105225299742343240) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 828752496758816804) (lf 40136939708425) (lf 40136939708425)) (lf 13503516619794991923246) (lf 136351522422836))) (node (node (node (lf 109960827576452) (lf 123155772080156) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 6494019600652427411464) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7969876249829001691198) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 1220629) (lf 7527172400960118521908) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7969714092754625363980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136904298930377) (lf 3547567)) (node (node (lf 6375612447) (lf 119860458373196) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 7305793441184017317910) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 3506539)) (node (node (lf 126455515504802) (lf 9371999943915899535436) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270277) (lf 6789167522324991524902) (lf 14564270277) (lf 14564270277)) (lf 140203773452463) (lf 1785946))) (node (node (node (lf 918828891648401540) (lf 8486511165991677591580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282405043) (lf 8781478916191355863048) (lf 12282405043) (lf 12282405043)) (lf 117112149942421) (lf 3293455)) (node (node (lf 1252047977422446610) (lf 109963377180726) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 32439015923739) (lf 828739302619283468) (lf 32439015923739) (lf 32439015923739)) (lf 53332690034775) (lf 3440973)) (node (node (lf 10625756950164884652048) (lf 123159664394326) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 828746999200677914) (lf 125907840311491) (lf 125907840311491)) (lf 131407143526567) (lf 3219847)) (node (node (lf 1400875) (lf 8486529217773582450784) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 7305766428382346068006) (lf 129207314768067) (lf 129207314768067)) (lf 1728691) (lf 125358016593996)))) (node (node (node (node (lf 872488965) (lf 126458870415456) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 6789068426640514777096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7969876242132420296752) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 5435957261) (lf 128654404042796) (lf 5435957261) (lf 5435957261)) (node (lf 12416622741) (lf 6051198665889813790732) (lf 12416622741) (lf 12416622741)) (lf 972895731106496662) (lf 3211553)) (node (node (lf 837756402579759250) (lf 8412724203990356328502) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1417373) (lf 6789140490831622602772) (lf 1417373) (lf 1417373)) (lf 15101264032) (lf 3227993)) (node (node (lf 12013887651) (lf 139653278580836) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511682) (lf 7453250307880231714852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 131407411962059) (lf 123156845821996))) (node (node (node (lf 11074183301) (lf 8633850931400998748188) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 7305649318299359805448) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 7453376419664914595896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114775742)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 7010456379322219577356) (lf 135802102669479) (lf 135802102669479)) (lf 12691792317210438565960) (lf 3506485)) (node (node (lf 10805813403) (lf 9150485882748046737466) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196232862) (lf 7231979442191768993812) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15772442819) (lf 3457381)) (node (node (lf 1026919682631049378) (lf 9150593976835685220424) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852101) (lf 7305766427282834440228) (lf 48933703852101) (lf 48933703852101)) (lf 16040943847) (lf 125356540198966))) (node (node (node (lf 9887652997286160605188) (lf 136349911810076) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12819226791) (lf 7305703361494888349704) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 972881979022901310) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 117110136283283) (lf 9150503893848021368884) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 738667310071709708) (lf 66524279136309) (lf 66524279136309)) (lf 1117012018962530504) (lf 3342661)) (node (node (lf 4228112407) (lf 128656551526476) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 6125039693076896153626) (lf 14161633475) (lf 14161633475)) (lf 13208400242012121219110) (lf 3309935)) (node (node (lf 3288653861) (lf 9371972926716181774420) (lf 3288653861) (lf 3288653861)) (node (lf 972888033719779464) (lf 7453277330577507614758) (lf 972888033719779464) (lf 972888033719779464)) (lf 974947) (lf 1917034))) (node (node (node (lf 385041) (lf 9371972895929856196636) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 7969849198544423469064) (lf 12550856883) (lf 12550856883)) (lf 972894631594852500) (lf 3277077)) (node (node (lf 100066162565266) (lf 123157516910646) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819325107) (lf 6125012668180596998164) (lf 12819325107) (lf 12819325107)) (lf 69825498701855) (lf 3211601)) (node (node (lf 88521290514576) (lf 136353804124246) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377215173) (lf 7969732118148251156512) (lf 125908377215173) (lf 125908377215173)) (lf 131407143297191) (lf 100066027552796)) (node (node (lf 10994736874783114616866) (lf 9150639026026098540640) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053962173263995074) (lf 882796791798988838) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8121147495) (lf 125358553464916))))) (node (node (node (node (node (lf 548883) (lf 119861129461846) (lf 548883) (lf 548883)) (node (lf 129205167022243) (lf 5460866824533992112136) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 6789194546121779052586) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679)) (node (node (lf 1302673) (lf 8633886968994110799916) (lf 1302673) (lf 1302673)) (node (lf 6863008549520194945170) (lf 7969876220142187741192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 52232775720983) (lf 3326231)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 693635711844433940) (lf 12550758555) (lf 12550758555)) (lf 105785658228184424664121374) (lf 3375445)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 828750297735561248) (lf 125908377182341) (lf 125908377182341)) (lf 2040039) (lf 117658213859356))) (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 675614716265152520) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 972874282844225584) (lf 6375989323) (lf 6375989323)) (lf 16712130777)) (node (node (lf 5436088337) (lf 8265096202707324796972) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 7010429357724455305228) (lf 34638441930791) (lf 34638441930791)) (lf 1777753) (lf 3309863)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 6789149498030877360148) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6913040483) (lf 3440987)) (node (node (lf 3557138469) (lf 139653681234026) (lf 3557138469) (lf 3557138469)) (node (lf 1035941177416278210) (lf 7305703376888051138596) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 130857656139946) (lf 1474612))) (node (node (node (lf 4899086345) (lf 8264961085922410414108) (lf 4899086345) (lf 4899086345)) (node (lf 7449468971) (lf 6789149491433807593480) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 7969903268128231079992) (lf 5839167571) (lf 5839167571)) (lf 991329)) (node (node (lf 14161191059) (lf 119858847760436) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 6051252709085342334988) (lf 135802505322663) (lf 135802505322663)) (lf 136903762043093) (lf 3359035)) (node (node (lf 10805813389) (lf 123158724870216) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 972858889278717972) (lf 5033730115) (lf 5033730115)) (lf 195719848542244) (lf 3424615)) (node (node (lf 1368103) (lf 9371900864724097204300) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 891802891542118436) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040911055) (lf 117660227125306))) (node (node (node (lf 112709673787525) (lf 8043735265026314502172) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 7010591485112017682440) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 972886377069412422) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 954848892909928580) (lf 8486466143189543338036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475188) (lf 7969759128750899150860) (lf 136351858475188) (lf 136351858475188)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 720660608143589402) (lf 55531042054213) (lf 55531042054213)) (lf 16577847527) (lf 3252619)) (node (node (lf 3825524745) (lf 8412724221582542372950) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519692063703115) (lf 7305739406784581795878) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 679987) (lf 117661166649416)))) (node (node (node (node (lf 1335429) (lf 128657222615126) (lf 1335429) (lf 1335429)) (node (lf 1053944578930204834) (lf 7231754255613330292744) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 7010591507102250238000) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791)) (node (node (lf 1695903) (lf 109962706092076) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 909801896888844296) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 119311441748167) (lf 3277083)) (node (node (lf 10404369013426501148690) (lf 8412634131997808754742) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 102816351084699) (lf 6789122476433113088020) (lf 102816351084699) (lf 102816351084699)) (lf 53332690018337) (lf 3490133)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 6789149506826970382372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2040009) (lf 128653330300956))) (node (node (node (lf 9463472261) (lf 6715389547731715719196) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 7305631303900850290696) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 7969849224932702535736) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 11879456909) (lf 9150593961442522431532) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 666609716033650700) (lf 65425170161703) (lf 65425170161703)) (lf 53332287348809) (lf 3309867)) (node (node (lf 18143888187405) (lf 123157785346106) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 792714903646765076) (lf 140200551866543) (lf 140200551866543)) (lf 15504023779) (lf 3277151)) (node (node (lf 99517413499043) (lf 8265096218100487585864) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 7231952429390097743908) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 125356405981236))) (node (node (node (lf 109960827576452) (lf 116558702215196) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 747672310303211528) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 8781623057767711047736) (lf 6107586579) (lf 6107586579)) (lf 3227907)) (node (node (lf 12013756563) (lf 128654940913716) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 7231844329804901122060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622493385) (lf 3277119)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7969786155846221561878) (lf 13356277955) (lf 13356277955)) (lf 15369789637) (lf 3391851)) (node (node (lf 10847144912193109418018) (lf 8634103159368411021388) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564270279) (lf 90166262366244) (lf 14564270279) (lf 14564270279)) (lf 140203773485263) (lf 1671244))) (node (node (node (lf 112711552835717) (lf 9150566931048665137180) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 828737103596027912) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1071975465952673872) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211535)) (node (node (lf 954862087519248516) (lf 9371972909123995729972) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16644513972) (lf 7231952416195958210572) (lf 16644513972) (lf 16644513972)) (lf 14698561690) (lf 3162443)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 7969786158045244817434) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16577781927) (lf 3473785)) (node (node (lf 3825606665) (lf 8412724223781565628506) (lf 3825606665) (lf 3825606665)) (node (lf 120410282221763) (lf 828753597209968678) (lf 120410282221763) (lf 120410282221763)) (lf 2023603) (lf 116561923440716)))) (node (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 5903624711100845686792) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 8781478938181588418608) (lf 112713499443340) (lf 112713499443340)) (lf 17114783959)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 12148170917) (lf 5534689831825006821388) (lf 12148170917) (lf 12148170917)) (lf 118211661586583) (lf 3490077)) (node (node (lf 120407194820755) (lf 9150548930943806783542) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532061) (lf 720657309608706068) (lf 1532061) (lf 1532061)) (lf 53332287299617) (lf 3490135)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512367419458) (lf 6789167521225479897124) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1630363545429098570) (lf 1409068))) (node (node (node (lf 10000375941) (lf 7822194192156302082076) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 6493992579054663139336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 7969876246530466807864) (lf 53331750395977) (lf 53331750395977)) (lf 140204310388927)) (node (node (lf 792721505079361672) (lf 7822239241346715402292) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091751) (lf 6051225687487578062860) (lf 105015777091751) (lf 105015777091751)) (lf 66526963769429) (lf 3391797)) (node (node (lf 1279039888305586188) (lf 136351925076026) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 860289795624386718) (lf 828743700665794580) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772475619) (lf 3375461)) (node (node (lf 125905692565637) (lf 9150548940839411433544) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 7969822192339821985828) (lf 48933703852103) (lf 48933703852103)) (lf 13503584176538449985582) (lf 1490998))) (node (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 6789167505832317108232) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 891817185193279550) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 46732801187861) (lf 7822320306140008218676) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 6789140486433576091660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9150593986187843240136) (lf 3178821)) (node (node (lf 2080595991) (lf 123158993305676) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 882787995705966614) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3162479)) (node (node (lf 126456052375714) (lf 8265105231896812109908) (lf 126456052375714) (lf 126456052375714)) (node (lf 119310502109321) (lf 7453250308979743342630) (lf 119310502109321) (lf 119310502109321)) (lf 9372022478413690945710) (lf 1835104))) (node (node (node (lf 918828892453732493) (lf 8634085118581622439964) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550840499) (lf 7231979435594699227144) (lf 12550840499) (lf 12550840499)) (lf 119311307415701) (lf 3326223)) (node (node (lf 1252047979033116695) (lf 112162400469046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1414164371814629418) (lf 891789697402585100) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69825498701915) (lf 3490125)) (node (node (lf 1297089471455674384) (lf 125358687682646) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377182403) (lf 7969822186842263846938) (lf 125908377182403) (lf 125908377182403)) (lf 127008828350631) (lf 3416479)) (node (node (lf 58826892337187) (lf 8634112177562782056544) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982156300482) (lf 855775194034716710) (lf 981897982156300482) (lf 981897982156300482)) (lf 135255098540210) (lf 136353133035596)))) (node (node (node (node (lf 1409359877) (lf 128657893703776) (lf 1409359877) (lf 1409359877)) (node (lf 1351104630041640972) (lf 666607517010395144) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 891809488611885104) (lf 5436465223) (lf 5436465223)) (lf 16577650871)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 6124985642184786214924) (lf 101716973625493) (lf 101716973625493)) (lf 1108004270019068054) (lf 3244321)) (node (node (lf 981871590655615122) (lf 8486511180285328752694) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102266662387868) (lf 7010501419716539875348) (lf 102266662387868) (lf 102266662387868)) (lf 1843360) (lf 3277145)) (node (node (lf 15235113123) (lf 128658296356966) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 765702101975515172) (lf 118211393167559) (lf 118211393167559)) (lf 131407411962027) (lf 126455380754476))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 738665111048454152) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 891813886658396216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114710206)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 7231817308207136849932) (lf 105015642841255) (lf 105015642841255)) (lf 12691900407449987498056) (lf 3522869)) (node (node (lf 10537361557) (lf 9150593969139103825978) (lf 10537361557) (lf 10537361557)) (node (lf 1144019320927797406) (lf 882786896194338836) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772442787) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 9371954905720602493000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 7305793448880598712356) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443) (lf 126456051843126))) (node (node (node (lf 9887797112474236461060) (lf 139648446742556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040452263) (lf 7453277314084833198088) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 104459913527358) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 117108525670533) (lf 7896161325630509187124) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 7969732107153134878732) (lf 8120639543) (lf 8120639543)) (lf 1117015867454570696) (lf 3162439)) (node (node (lf 6375596055) (lf 136353133035596) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 6789122479731647971354) (lf 15235375299) (lf 15235375299)) (lf 13208400238163494748198) (lf 3482023)) (node (node (lf 3825524773) (lf 9150621005030519259220) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 7969786164642314584102) (lf 1663051) (lf 1663051)) (lf 974931) (lf 2031736))) (node (node (node (lf 647185) (lf 9371999917527620468764) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 855758702299824136) (lf 12282388643) (lf 12282388643)) (lf 117112082825364) (lf 3162391)) (node (node (lf 117658348609682) (lf 125356540198966) (lf 117658348609682) (lf 117658348609682)) (node (lf 12819325099) (lf 6789095454835348815892) (lf 12819325099) (lf 12819325099)) (lf 52232909938767) (lf 3244369)) (node (node (lf 1008894837821505680) (lf 139652339056726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 738678306127511584) (lf 117111478853765) (lf 117111478853765)) (lf 135805189808295) (lf 102265050841116)) (node (node (lf 10994736881380318601250) (lf 9150621013826612281444) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1053962173398212802) (lf 7969876236634862157862) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121147479) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p27163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e30f82ce85ab051c03842cd859a17bc16a444f8d4e0e62226c44d089d1db60548d6e8ecf1094690449d893a127a3b2c0a31ac91d862108d508ebf09246b1475d98e631c23adc1511b0d1d5e0a880f48ea7107c6ad47238eda1c8a3a3c76d0e8d1c563b687148e771db439d464f8ece193a38ec7670e3919ee3b3867a8e6b1dcc6a946ef8ee61d5a36ac7730ddd1afe36a86be8d671b5435946998daa1a62395c7350e551c5e39a87168e1f1cd438746f78e6a1bda376c7350dd91a5e39a86968e9b1d7c3a947498ebe1d22375c75f0dd51cf63af873c8ca31de432847438ef21d32399c7790e851b4e36987328e431b4c39047058da61c1236ec6d30db91cc6398875c8e5f1d6c397471f8eb61c7a350c75b0d4119363ba864c8db31dd436c45e98eca17a2328c7610bd1002e328800a8c9f193c005464d8c9a002a6cbc2f302b209141934d0b817e342a670c61119c1327e1ab8c9e991700cc6454c93806a324a6cac16519f5364e29e80188d631d7c3584d91828e02b411a80709b1f059407e4d7182ca35c264ac02f1929363637d843e8d1f043c34781fe9b1711642794d438b7e18fa347cd430d1d1b4639886d094bf078c0f38a5e9b1317b431e46f38da61bca344c7730d11361e05d80f29b0b063c6c1c25f1ab936060b280928d571aac0ff4d7f84b6175a6bec033009d19ce322885e810b19cc0424cfd805e33f26bdc033192932ce0198cb29393122c4e44d79801e012a6bbcd2500c135d61e9804e9ae335c407e4d7381fe35c60068c9480ab00d402a467d8eb619f26b7c3b9087935762b581d48cdb1b7c32c464b810a192c3364d219a4235726b6c6fb0a221102378c7750de135ae12780929a2b09a404946e3810a345407a4671810a19b433887730ece19643718d698092000c1cb4d6784a2024a6b2c3bf0875358e0ac80bf055a34c26b0c01d00c119d604286750e621d742dc4d5f816a176a6aec41d0692356e1dc83988cef19dc0424d5988ee13826abc59507d1321e2898c869aab197437f4d538cda02126a8c51308811b3e3ad86ce9a03021468081768d5f1cc43574d4b8a26352a36dc7670db51ba636986e89a9f33646974d259a4a02126a6c191037519be33780849a971084643c0850882321c3364d49815e09aa687c18f1a1d351e04b805d0092351632e866683f70bcc0fd4777889613d427446c98eee1b226a1c75b0d5935060188c949a571c14369866a900302bc1188d2a8cab1954382478f8f66200406b878e9a7f09440e94d3d84a233aa392c7770e4934ee33a80848e131ddc3844d3984e20a3269bc27105f134be138828a9a2302b46884d238156348a683c1091a0d33de0b68cf69a0f09c469746ab810a341c3554cb1806632c269ac18d0ab2073a352c7670d4934ce34f865d8ece1972698c0851a2a03e2697c28b19aa0be2363c7790d8d34b64d28643134d19963ba866499f317a467c87369a5700e40384d298eea1aaa693c08500be349633687730cc5348e01780709a431ba432ac0850caa19da68fc671010934763b386e28d4f1a9c39886e69a3700c40254d198062013268bcd150109344e68980848d071d9c3414d158d061d9c3384d138ce61a140794d11828633ba33fc7730cfd33c60428cf10cb1343e12e82b703a534363ad868e9a17055c0794d0984ba0b4a345c7750d15192e32586fb08791b7e3b986de9a0f1dd43374d058d3605ca681c171010a3406678869a99ff021c1354cfd8156012a67dc0c101f91a7634e86798eea19e267cc7790ec1194e32986a68e9f1ddc3a74cf7857203f20e2c259041906f60de800f038933d61eb805099e703240924cf18ee619b2677c03700e133b612e8ceb831e074a674c25d19cf063c0ea433b8022005c0dd43398676023419c4ce5811e0cf2671c5c50c751b161bc84788caf195c3624cd599aa1b1a670c4c70c59337e0cc819b0bed3376034841899b704240984cd98ed61ade3bb86b6891b181c1ca848c99af328400c4cd58ef21ad2669c44908d51d8e13781cd05611c8e3b185e88e171db438546938e461de43494cd18c1a18ea667c707199b1de43914ccb816a09aa664c5e90e4e1db43b14713891a1c1c3bc8712998f330c2fb46958d2a1ae63b686b8998b112c2744cc3802600542a04cc184b2082265fc257041519261c08410889f1124227836b00161b5c3b98648997b0fcc2084cbb895632e62238468996f003400a838a996b06441148208996702cc0254cb187b60142642c357190932be218835707fd32b606080e48d971dcc3654cab874e186c1d2404d81620132654c0030002107c1db8489072e03d4653c6e50d0b1d6c3424ca5874e328e2b1856d0bed32860c981950bed127630d849d08620e9a64fc431074932760b2817c993717ac2f8849e9933107421f4c97816205940bf4c958162012a649c0b107ae0132396c7730e59061606080e68303061404381809923228418a8938991f227c18a8936991b18343164c8b8166013a644c3d9009d321e3b986fa990b10c41fb44a3894617b424e41b9837206cc00c4c8384b60832640c197041131fe3b587398eee1ce263ec3e109d531ee068811e98f3115422b801898ef065c12b81da98eb13d422584e6878b12bc21b83c498e731cc25884b3128d31ce4a284bb12e931c64be8993095e253a1e2c3950789) (q (ReplayFast.packedGroup 6 0x15327a3cf4314d53d162938544891b111c2464f4387720efc6184e058e0a10f25edc3451c092e465c881eb17b535966b2828a9e8306ac79e4f3f83ba07845314f3d9c86395a67cc26f0356149c72b860919f13cee36c836a9e730c6c0754f37844609aa79aceb51a713cce0f281e117451c5e303871709193cc61ed80529e5f012c00781d29ad3197c37283b91ad13cb62f885f503413cae108831504153ca61a283b3072d3c360178f0c99eb00d467a447d8022005c63c847c9e4f10d41d34f258ae2339a791c08f0116060a790c35107ed340e0a98d029e3f186431d4f1d818e114c0734f1b99be074a78cc4e5021d3c5e0af8d3a9e2b116c789c35f0bed3c4612181ce9e1f0fac6fb4f0d8156013a763cec70b693c2e219859d06be0fe2784c4c30a353c1e3a685968e531d343944f059c1210523d7c7430d691e2e07f82d68d271ebc3c580d70ff904ce34981329e071714780c6150c713bfe2288efd8c3e17da77dc03100a11b1626986c49df30d9c77bc5290a893bd62ef85e11d6d3bce22c84ed1c921292778c3650a893bbe1b38e3e882f0fcc20b46f78dee1cfa776c61f0935391e2948e470b2d3bae2948ee98e6e1d0c2cb4ee7807601e2772ca4717ca0ed45f34ee397aa2fa42ca8bf09dc314a476fc5471c87390c3a04be18b2a2f82671c61519c53b760d4854c9db7132c7584ed98c2e127a76bc3691dab17a4769c70f08d12c3e0e68b6c95ff2c3c57f812b15493ace75986bc9da3133c23c4ecf8a8e3b3639e86ba9d9709bc1464ec9898638d2763c7311a753b16585812b15393b0e0f081dd14a92ba610c821515d13b0635b8d2e974b2b6410b8ba49d7f06a45664ebd8a5207e42cc4ebb898e38d25cec3e117393ae629481f907c2166a75bc46b051a3ad635f87109d5f15842fb4b618e7a1512588c1a91cad2b362948546957b2af47578b11025a2b3255ecabd16c13ace387846a9d6318443164ac3825e04a45614b018b7e176a55ecb01025e2af2757c12902562a9a56ac12d15a93ab612b819703a93aae1288ce69d5300ec03a4ea78d8e0bda752c19d033e17da751c23b1a7537661a78dd89d4315641cd4e9f817e1b8a74ece4f07fd3a6e21387349d330b0407e4e978a1a142274ac0af044e01d2749c16b061a0472748c0b51d1f059c0494e8d886a0eaa745c24f04463a260c882089d0f059c7384e2b88b238aa742c5290a953a0e0208db29d0310142018aa89cff1c2c3a8466d8cda0e5a73ec4350c710d6e1ad86390ae60e9a73dc01d080a017a73cc3b9073539de27283e29ceb00f40754e738afa076a738c253066d39be051841d0dc536460158d909cdb09640494e6b8b4e32ba734c0bb017e2a62733c0410031399629c8e638c3a17da730c23b031608540fe4e5f8122022c0ea800f009d041624a816901920412724c4311c91345e0a88d1701ed39760b5830d04b20cda72dc61305c618b272cc0af00e9395e29385469cab111c254846a9ca71ccc39b4e518e72151a727c45909dd03be061811c81d303bc00680e89c9b0de42404e4b88a611e2724c357074d391e2a283938e761d421c4c38900220e4a722c03b081e0d441c54e438d7e0a2a720c45308f538fe38487390a8a178c2344e3d88a611fa71dc61f094938e630f82d09c6f114423e4e3588a211ea719c275054538c61c085549c5f14c42d24e2d87e613b2715c11509dd38a612c833c9c4f14d429980189c4b114c2764d1584ce3452711c5cb0b9205e428f417b8b96024a0bcc17b02f2024a710c0b502f9387e34b813581ae04d270ec2050b4d386e13882fa9c3306441054e178a52166a70ac44909d5384e05680929c2300340dd4e0f869e0f241d24e0d807601ca704c3fb07fe0d4420c475b804a0264704875b1c1719fc3314e09825e0172703c5370b49381601183b5073219b633680489c0700bc0394e0182d2032408e4dff819e09dc08e4dfd8166322601a8c889bf705a407e4df98aa60e341c883d508f537de22c84ec9beb030c0b18139023937ce18d81bc9be30274014840900c137be08e812101a213b26c9c53f1b2537b62ec8de88af3005406280c7075a15cc2bc85f69bd715042fb4dbd9b7a05f26f4c6190c71379e1ad83590bed1aae12282f30d55379622884789bc7172431c4de184a6332a6efc44909cd327605a8c9c9bbb0f440274ddb8846107c6248c3d0ad237661e583a69baf108439a4dd582da024a6e9c6170c79374600e83bf081201246a2cd4500bd373e1e180491b9b198438284409b97173c31c4dc9881210f267bccf71b8f00340254d058cfe34126e2c16d04a60ae419b4dc38b7e16a26e0c08d02f936fe1238d1e9b7b0c741354dbb898a11443624db98a2e10ea6dbc345072d36d62e080929b670d4c1c74db185920b042fb4daf8a6216aa6d6c27105ed36ae204805e9b53005c0e04da78a2e05ca6d2c3cb0749002e07a86850015368e2df85409b430d3c1c54d9f802e0e326cecca1037d366e24580f89b331cd46824d9188ce03622dbc7310b6d358e6b183368cfb036433e800a9b1b120c2ab83ac82170bc40854d87886a35be1a783a69acb194435a4d6384c218e26adc7351b19354e1a283989aa30d3c1e5838e9a431bec21d47178e2e17a2638c34f071d0d4e1aa83530bed1de60ad87348eeb185c31c46a78d4e03fa3b9c0391b21) (ReplayFast.packedGroup 6 0x18c42cb49cf835a09bc16e8e4315a9270613782dd05151be637c89c10b1634b24e0c3150df2233c06b812707be270444e805b13320da437a49c1862a22444e78a0313a925261ae8f128df30c54836831520ce270437c83df20e6035c0938b1f00b6414c37a83631ff6266c7f78948963f2564501c1ad208e0c5483183f9002e00441ae80ed038613bc59283010c662c7a4e0c6f907be0c54833907312c2016c82986f514060d8c4e08fef1ff51be618a90671122035c09386f911320da4823831520c60fe4008835d06a203b42778b41060218cc59e46f9862a228237ac0d708161bd437c870b0d3211b409ac135088a041c27750738c8641bc4b0805b133a414e0d6836920a5387e0838e1f0d7941c639e8546a0df190c4505067862a419c836cf6d20d7418c1fc4f6d802e00447b650638122022c83150698a5a16c42cb5067862a41261ef88cb0a5223041b4888100b621f620590490de921de322887690e721f43228872a0cb06b4137828ea0c709ac7ff4f6d86be0d447b650618aaa16341c5505f8c8e215282ec0d70c8e23f44c7826f0c023fa429686bb0d6a1d343288597088e16bc3ba8974a0b7400c42e50578e7e1d0435f870f20ae0a3a82cc5b11199415e2f3846ca0ab1c3c237505395aa414637b840aa09f0d7c2a0504d934a412e3238990a0931cec2a2504788c2046c27750458356395a821c32d2083186431e503f86d232e281ec35708620fe281dc58b204940e60be851e9b2b365425150378c2e17da81acc7908f211ec1a880db003140ce00c8fbb81ca3eea818c08f067d40be0088351205b11fc815c0c301c940a66fa851c9fb30de47ec80c308fd3f661bc80e508fd262e4c5864313113f5e7eb897092cf3f644b35025a04a409e3238643132940964d486451325408e2c58ffa999f035c667500d931226844c9897d120a112480650219f8a234280fc8d1203b191c464501b82d60cf280cc015002203aa80bc74d1c2d405600881c0a027184424d50118e1e1cfa807c1690192047a806cc7504de14b46644e558ed61adc384828d0bce11aa667cc75199e395273fce7f08d53c5678a83fe945b18ac516500b86ba005430884a51e2a09f407e500980320a14803c45d0bed40163068de29c2b112470a8ccf08d1400e321885ea003035c3c04ecb90ae260c47f897701ae0b6c765900118e9192e054864aa0031ae43934fff8866176a7fec08d03053fee4ce864513193fe649c8645125d335670d8cd51a5d3fde4b3864512e13fd611285da9fe70e542ad4ff192fe19144ba4fd39fa6232265dc3671975269e4d389909fdf135428d4fed89ba146a7f5c58b09b9269e32289a69fd30b747654fe7870a3f960db85549fc71c8c3a84fe182c6024a7efc7d3072a1f6a7eec3930a8d3f6e16e89029ea33d442374fd98c8e25ba7ebc64312dd3f56321899c9fa719144694fd1832e095c1084fcf8112021c108801302393f36306863c936f12d425b84a9136d3f2e25a84a90fcd3f262c185d69f8f12c43fc4fc58c86234a7e1c16302fd0d6e249835a9bf301046fc46ab82b21aaa7afc0a51ebd35a60518d68974b02c40294ae995d22e927e0c09f02e53a5e2108e968af310d42bc476d88461db23b3c0a30ecd3d5e0138f569e67079c7994f1982b63c62750c42d1d4136ae04e8daa9d23094c7484dd1813a37420fdc24503f51d8605387609aaf10a46ab4d35848e34d26a3c01d1a8d3e8e0cc8fa29f2b01047ca4f8b883a3e2a7bfc0af1efd3d6e0128f5a9f7f059407f4e7384be39ca6fdc0c91bf533de0598cf69f7b02cc6ba4d61812e35827c0c5651f0132d612c8cb49903095c6404fbb86a211fa7dcc0890116082c00b83f89f6f06b410f4fb5899e146a08ac1151f213ece13e82ce9f6313443164d959dda36527d7c4c508f13eb61908f1e9f5709440ec4fa9835207cc72b87390d513e9e009800d03813e96009831119be0c5c22c811e85ab02b416a4fa3856a075a7d0c18f03ad3e7e2fa82d29f3b19640244f11831a3c427cdc61708b2126a5b4c03d01d92b561b48e84958b2b1456a8b689f3302d429049df8c3e18741d449d193be0da44e84e038156380a7cbc031030920d641a883906d220da7cac2231f27154c0c881be9f23114c2774f8f8bee0d4c7c6c53b00313e2e1a3840307c53d762b48f26997f065c65f4b91972207947ae4f8981623cc27c3c33d1bd20cda7c2c53d07e216927c1cf83105a06ac41c4f83834e06a44204dbd816a36f27c0c5eb0be2337c12881d49eff089c7bec03b00e13dee0598f309ef3014c028808b00220e927afc12f1ebd3dde09d80729eeb160c1c74f73889211a27b8c31905dd32d617f8cb49edf054405286e29edb06ec2aa4f6b88c617da562c12f02522b127b4c31504d53d9e2f685f505ad3d960af8f63891603d27b0ce4107153d7e10d805c9ebb07845d34f5b825e026402f4f598be211fa513c3b1144d3d5e10d80609eab141436986869ea704f40be4f518e221afc1484f4f943a2cd41dc8b369e9b1a1c36985089e970ee46254e9f878630fa547cecd0a99284e547840714252d9635b829095a30ed461a4ac195822d940968ad0958304bc0948ac094530fcc2d24a1786920f8a50ac1571d3d282e18b81249413282450b8a0702562852504ca09141604b45144a09825e04a45044f49835a))) (q (q (ReplayFast.packedGroup 6 0x378c19883ff002a0d7445b4723a03e04d40e188ed062a410c78183df20c621dc2d7831710e614a42cb87550e5621ec391886d10f231d4437472381ae275439189a090f7417482f487390e221cc4ff8609124521de1ff83510c7e0cbc19880930bb602bc20c4873a01a21c6323898c8bcf0da470a41c3826a218c2f381c310e20c5c43b4871862e21fa2f3c1350bce218e18a88e28bcf252c0e1813507be0c5c18a858b10e614a42c78f830a8e1cfc38788630c8a179a431c87b10e2218c22484b506ce11a24a6c31511e1252e0e1831720b5244e1b48e3e910f221c386846883870c540e1813511c6269a0e1c315026a070c478cf6d20c60ffa0e1c31511e2035c09a81c30c8a238c7fd9025112e14a40d689b3051e273c137861311f9070e18a88f1026a049c83183ff002e005400881c301da238c06b8ffb114206b45928b210a222652488c08b012209aa16ac3ff05aa3822484c0ad00e123c609a83151fa6238e83188e291db04d41fd88e5862a418a471c3ff1c12147c16ac01105a92386449896912d623e446fc1ad04de0b7479e48d789162aca45bc0fd0949217682a873e8e170da477b454586d2151209ac135115616bc385885d0b1a210c4b690431e060f7c46b896b1286258c2968609116d235e1ef8913122224242968607116f0e542cb87510e8e156a42ec13510ba1c2c45585af062a0f7c4b4896d1126220e29481ad11e121763858135115616bc8218f03062a0f7c44188e511c622dc29686090b2e1d4439d874710ba23842c688d710863fcc46f485d9e062c44471470b826a0c5c385858d10ba233c42d88432086035c2c58903129a25ec4ee89a490bb210c45585af062e410c78183df10ba252c428885911da21124a5c843115616bc8218f0301ae162c4ea8723129625e44d089dd8956111c7598fe88e4709bc06b852d0c12165c3a886b90e463fa4223897c93ab241448088fb0a5a111c25689dc91db14b4304826f088e278242ec8430b163fb480f48438c2e2106727882d860218f2385c135062e0c54385885b115616bc18b83df105a210429485970ea21cec476883090830c5c42b482d9e060f7c420882d10ba210a385c13520863c0c18a83df0f4e035c3858999113a267c48181ad04de0a3c35d873d1cad1c2e06b88ab0b5e410c78189d50c1a3f3418084ef088a278c29485970ea21ae438589cf08da06b41b3858f111d278e4cb88ff0a5a182413789e19fc6165a4eece7f0b2d275606b8f0313aa14a42cb87510d721cec4ee889f20ca24124eec0d71fd223b444549d59336265c47f852d11b7236c7f448ed835a2b32455c63f0c7217b4455485d8a52165c3a8873b162104d609a89d5026a0c541ef8fd7118625c4449896912da06b456687370b0e1d0c834896a881709bc1454135881604d418b90030b16217209ac13508160fac093858d11da146c28f89dd1fd6393c08c817c93bb022405a8fc90bb5257630e82d291db40ec205c31508160c5c42b9003106223b441f46738ce62152476c1ad10b60f7c56687370e86217442f858720d22162318c0b51b8209aa2f3c5290b0e151c43a87370e8641a2205c7dd062a04d420580d711da1f644ae8797035a277428d851f094e05bc318846f08d60d8422285e7083213bc14780571c3d277606b89b3051e09bc483864511f9257629480d70f2e06b44ae86131d9e273e148828f05b2179c31684a708d640442a349b38a523b3a4aed0250a36147c253816f0c6211bc2358367088e253c264897c8c631c34388873d0d3218c4742413781ae0a447a886bd06c21a5c20c8057026d23b6321899d114206b447648f19fba165a476c52901ae3b3c17082908c6304dc1b080570831102e46783df11963f14205858711a1102e294840b0b2e1d4438588d11fa63fbc28d84cb117e32ec462440ba0b2234a17ec60d0c7104d618a863120da04d417e896d208625a444988f9035a09bc20586bb10fb0b6c145440b8a5241c217ec31520da230c09ac3150c620c5c09a82fd10b60c5c82183df0816215c42e8831109a14a430681ad0c722b542d78ee88817215c418884d139e211217ec317107d04d63188f03062a0f7c43e813512ba22744cc899f06d206b402d852708161bdc2a54135862a18c443e80d7208640f41ef813505fa23b41b488870d761c34237846d094e179c2238f9b051e06b444a48ed8a52257c47b88910c1a09bc0d68639051e16bc46dcf070d75221e39e8ef68deb1ae414742fd87be18c4821831510fa04d417e899a826b035c78181350a52221c1b486f500b6222c7f48ecd1ded221e47b88911fd206b4767413581ae23fc44c8959132e09bc3008fe900b614b435a86bd0ca21a5c09a487d9e060f7c82488db110e23b4478836900b6149c43e48ab860213ba17ed0630c1a3f341fc835d06be0bf42fb4631862e18c4427863113aa18c445589e113662392455c631115627562c58fd6915718c446189b31155271e01c807893670c5c18a889320c6254c4b483f900b606b400b801106ba01e40e184ef15c20c043198ad8915718c41ef831513aa230c4e389e31156277402d81ad0b1e26cc1b290511d0927563118fd68df306b413782dd1dbd18c618b86f910b60c548368315062e1be441f883107be213442f88570a5206b41b4906315aa0fe439b801700220d443a181c3178a) (ReplayFast.packedGroup 6 0x1aaa5abc43716ad27e60e689f8977b22d419288bc96af0d8c25a8c6496ab0b843d34b418fa212b43e94b3d88be0fe23f6c7ed1005250e4a184b312c51fb63f684ab10212c96547828a94472d5c51183b916a92c7e2948ef095c30224043833e95b30d3c1d44ad58a52165a4e5c3e11395280e3b5862494031124223897293f734ac21f49f587aa10424f7c3651db90cbe19785cb0c7527ae71186388e531ca463e49e78962202a4dbc9b70515045608a854693c7186c2fb85398a723e324f0c37308fd277600b81be93b7186c7c749d98e0a1a8a4ebc4c51c692756695843a93a7333446d49cf8daa198a4dfc4ad101126de7668e84936b021439785048ddb1bb439f48898356222227cc4f709f2201a4d9c5290b3126be0d68ee09343096c6684987839a15724bdc00f002603aa4a6c43312920ffa4a5c7290b2d249600b8462924706b4205491d9bce0eb2481d0110a9923c613784491d6d23b630684d90d89237e46f87e491c323843f4445b88b606e2472c5af06423342471c3df06c21042370c6790dc12386255880891bf12bc3fc487d84de069c43e48db889213a2467c44918f922e60078017071522de2978e62916312dc25c87e8915720843f684b51005209641287a68fcf22ac4db87e7100522ae45b88b1115522de4eb89db096626ba458c4ad097226d2412c2e1104922ae4de84ab13d1227621982fc912b18042ff88b89107137c23c487f8f5a12c43d547e7896212ec3f3487785060a1400c486385b61eda416c6010bfe23ea412c2db12091e8640783e10fe11bd6127820a8d8b0b9431646b9870217e61a883f8860b0a0c29a85f685ab069c145422188a2131c23c4135886a0e9208ac5e11c85016602c82210269016609a82d50b6604d416a831508a613bc08c9047022a016439d889d0a3e146c18284a702fa022405680b50832176c1b0838107061ae42eb9043105a17e446789a51fb618943b58739104a3d243d046b98ace3e3a16ac2d5026a114c277805906023f344d342d5a09a016609a82d500b216ce268851a80b304d402c8221862e239435c83fe80b30b5409a845309de0164306882c80b304d422984ef00b2045481788e507f101667e982d50b0e04d408a867305aa114c277858b060a0c0418a904700b217dc110838310c50886229862708f101663628e490dea3fec294840107be413c0ca800f205a0d8477b87370e821d0c3598e170b2e16bc12385db04c601643228ff112a206ac4d18395179614445e3405990ee27ac4df88b113f6236c1ca82210b662f2c5de8bc700b205846ad4877a0d2263a431c62701ca390237ac4c720250b5637a886305a91ae61ae8011002a3eea16ad01f0dea04d481282d50bda11546f183fe85ab1bd416a8135204a0c54478898907be410c4cd852905e2264c4828c8f04de06b444186b90b5e1c9c31c8c750c2e25f23a8c015002203923a3c61d0a7617da16ac2d50dea218c80f46f98be217b437c42d58dea218c16a831720bd1be60e8858085ab049c37a86f9062a0b5237cc7470a52409482183150c8e225c37c88fc8e8f1bd418a812705aa23c443842d58a3e0b5439dc08f10fd1ae635c873b051e21dc2a5472398fe189237ac7470e4622544688135112a1d1c18a83df0702114c23f88b701aa160c27789a10a5a4094455882d208616bc2f589050b2e38c4137875103461bd246dc1a7116122563a3813508a60f7c44a838108fe03542c188df062a22dc32390252086263c45588fd0a5a16bc46d48df8702114c23f8315203e22de28f88a79a22106244ac7230e8d223e4b0805b11411d1e3a387de9087186c2fb4747862a04d43d388b708a6045427788a702320f7c3ec86430602237c29483df1e0622ac421863d0b5e17e42cb87510e8e220c44d888f1fe6225246fd0251142147c441817d0b5e357a45bc13508a6045482384ef0232227418a87a710e240943238f032086225c4c788df11f9229e1bc8fd908fe00dc20c489d90fe0fe400b8011206521fe045903890ef0d8406a847e8eab3b3c14841c388a604de020803d08fd04d609b896d0386162c18a88ed038604dc09a88e30eaa3c0c7fb475591c6418c1ff8caf07be21dc2d78ff71f9a0cc4805896b0a5a165c3a887550e761cac43f896518ea258a43bc8e320c621dc7fb487f93b22c44453487384fa184c2fb41c3826e04d40e1887312de253409b90431e060c544704873826e3f5a305c2630bb5070e4618137826a253430581c3026a32bc1ef81371f9a4014439833107fe402c18b88cf1322261c4bd8ccf10b521ee39e8b10826f182c0e1904310fe0c5443d851f0a3605bc2538317119e269444e899910b63f6c0d6813690ff182c0e190431e0604d41fd8de30bf2185c18a887b0a36129c467887f1fb622744cc899f130e240c0d68527089209bc6b2487f93da28144928a0113a6111c293826f1dad21ee305904c90e704d4431460b826a218c305486d86ce21b477c486f88920d9c436ced30e7d182e09a894d0c151c8e18a906c8c17070c8218f03026a32bc1ef87230c1a3f3480283170c720cc41ff85af06ba0d7c2fb826d201621b430585290b2e1d4439d81ab0a8d182e765891d13ea27bc4f3860b0a5a11244f0486d9e060f7c46288c91196233445a88c7088e31d4294860919911c8e09a81c3208632bc39186170c7a)) (q (ReplayFast.packedGroup 6 0x5c1d649d193a227fa87fc151091203da87ec41f0a2e0edc22050fb80220e9a87cc11d09dd3ffe1a38ffe81db00dc07650f7a1ea10f27ffc4031ffe165487ac6fd0de20f92879c2a51a6943c601f80ec9fff100c7ff4dcf8146373a877cd2b087943b600383969d8b033c08e4b0b92a219144a34b058166015257ec0b300a52bee0078017071d2b165628b0492970df46af44e787c2252c2734ac99d8a2bea563cac716b604b45854ac1825a2b22529cac115f9290e521859514a543ae0958172a1d311dc1c74b0d8dd22c32873c5bf1fea41f2872ce490829438e00b8015050d3d661c08f591c61438622f84ec9fcb0e1c7f250df8a6a06c471850dd9d5a3e042d350db816235f286cc4c90a351e963d287b901ae1df2475c0bb02be03d2442c8eb035222126d4c0411b520e3a456c1ab034e22b23a5c5e50515195e32b874a8daf1b7c36b508381461d5a40ec4b710391fe63d5878701ae1fe240cc02b210513e627c88191045435e30e82d6a1ab09c40fc82fa930f18244c350d38a6e17342d350d1866a03fa867c2cf05a605b47658eff01fd433651f83bb178d367e0078d9ea19700dc03c50c9816205fa863c38108f1431622c8f9a8563073413982b0a187226c4cf81f9126543061c884cf071905d62898174a17f028411d8084a05f00bc81750bd88a238d423c803f195942ee76484c316bf00fc23c47139972111c3894b19864a09cc17b4ae98a6e2ba255dcb19157604b45af4faf8186031c2774d5f88a23eba5b1c5bd1c0d2c660978aba957304bc0948ab8962b17b46af4b13934624cc1928900961b054c0538676959f096c1084abf957e04b40948ace957f2afc0978b6295fb2bf45554acb95962a7a584c011009d2c165588b0902562c62581cb0302562c4a57ecb1502562c12565cafd02562c3255dcacb02522aea85cc021009142de0ec81d5057a337a85ac0bf01e942ce66480e4a16302fc08650af9d4a082266cc16b061a37ba16ac4b30bfe0b843128cd905a942b60cb8d5ca1570d541c650a9847e34022b2c5650bed429e00e8048a14b00348524af7884610b457b50a5802a0e326d3c017002a0a1c1a946dd8dba19aa43ac0a71b4d211e42381cd10e9095e0cb825703a53f760648fdca14710c41ab83ac9b730edc6dc50a1885e16ea84fc3f309e5427612f81d8a13705b4081509991ee0b7446041158bba04527ffc41d087917067ff85c10b49425e22e84a0a12b01047ed509382c60472848c1631c25423e1898058a11b337c0eb508b8ae237627d1cfa3075a247400b82bd03ad42260af84871f95421e2158f28a10b10941a48396833f0834104819f0b493f0628781551f81366e0af8d9aa1070d141d9908188ce0daa83fc5310b4d41f62df85a6a0f714dc70e50798b420fe23bbc1090eed41de5f3907589162fba839c2710ca141c6523855914d5394e729855ea0d30f5423f5067891619b2832c5bf1c5d418e7ac8554a0bb15f47214f5f804a3d7a6b4c41f1ad13d5e04d8f569f4b03047df428385063e926edc41d1bb541660a88fca8eaf0efc01180488cdb35a41dc86850eae001c000866ca0ab00fc65b80e6a0a7183431c82611f994146018804ea09f1ce42a64b7d899e14722eac6150baa18ea5a5c39518812c8e06b8d3895bf00fc1c5417b8b9205ea1f5c3eb09d91d6e5be8b2315be1d6c5a55049807600fc0a550478b4e32042c0503d982a2edc0ee8beca07703ec24f503381f60b4a817c0ab00e940b62f985eb05a115ee2bd85f69ffb02247fe5013807e03aa808cbe303c2299a7ecc5351fb140365aa87dea00f0b7c3db4ed38b863fbc2ed421d83f208724a1c943095a12e44a24c3b8c861f824edc45113b5302e22984f3027e11fa604c1f91da61ebe3d7859897430fec4888f48973323041b188be95d70ddc22a847e95d316f42d34ae78c36401a572cc29187218d461d421995d23024572821b1731085610a8c0b15d608645d542159742085410d8ae697432b7c10b8ba0a017398c77ec4591df93fce7b683fe9fe33db41fc4eed89c23bb27f7c24f04aa169a7f5c24f04113fa601a80509fc70bb46174fdd82d203fa67fc08d19fd36ae0148daa9c2314c42ec85a693db05ac09249e5802638424e5c9e5139627b27edc35100310ff61fe853306a215527ecc00f002e41827e5c0bb01e93f260578e169f7716540fe4f9b86ba0fda7c7c2d3059e05b407f445b983e39fc22d4f8d94e230540f28bec9f0709740ea4f5184c2175a60fc2751df91a9e35382cc9837298460d83b5183d044e23084ef02260062088c11109dd3d267ff83fa9e671874789ce630bed3c1e00f80489dd31f8432187de9dbf0d3c13c4ed7841e09ec7174a5994b228e47998b8e9da7069c6974ecb85a63ade06685f69d670224043833c9cff187c803427b8b56170c104427984f209ec00c4e6384fe398a70bc5db0112022c2eb4a599c2e2962731c2810031390e12f81d49c7f1f9425b87e8920b24dc19289049c3f2fb45db81e114e12f160b6833c91932f144644e1783d607745234e1596821f7a6b2c61f08ba0a042fb4d5f8bea0b3a27cc4f9102a140440448df9f96237a40cc8191a2313d44094a5997b23ccc52c4ccf92560c9447c4c7f8c2631fa664c0c5018e17da63fc281059d31d60b3833c91e709c413788f2978b0b844c946ab831a) (ReplayFast.packedGroup 6 0x11c54f814d011e092c68f865d03c21d5c0248a9d1552006c000834f0796154c1d28d51090638d43719145892a2a5a3afcaaf0dde011c54f814d02ca058c0b3875f152d444655190ff8bb22ad2377c0a3014e1bba678c6e71535235e6788756814b2abc0238a9f029a029454b816d02ca2a9c5598a9b0492029c46b8a070772352a46bc8d71ec543f61d88db691af2abc0528a97029a011c54f81651536029c0b68aa704922acc1d78d4a814b235c052475f954e39a412482ad1a251b3e3af8a06814b2abc3678a9b083e029c3368a07014a2ac43afc0871e611b3e557841f008e2a7c373816302ce281c54c8ab3154e028c245875e814b2abc20f8047153e12240528a9b0dce058c0b38a0715322a9c051875e814b2abc05380a50d0e1c1487e40a5808e2a7c87f86cf01493cbe2158f2f15553d8e04380529e5f10bc2138ab5155a0d5c7ae4ceb9d4a0842052c2ad154d028605280a10ddf2a6c3738a068d9f05340b6816b152e39a47b18ab2873315c40ea4047810e02340238f2f008e0e6454b808705762a940258033153a07a43678aa287331bbc1cc80468ddf02340e9800f010e012c02343998dde155c2b58571156a2aac0438c8915520a943738a9b155e10b41a280a7076245141cc8aa70dca05ac3428e691b362aca377c087011a1bba023c14d011a281c0238ce71d5a076454e914715420a947bd81ed156a091c54b8aa5056e33ac5578a9b224e028c0b18e691a25011e503814d0aae15ac2b88ab5155610b40238a9702da05945538ab31536093431a809f0ce9011e2b58ab50ae22aac2168a072222011c5595111940e021c04681d3031e2a740f581ed15462a94135858706320b9a023caab09162ad42ab814d054a03dc34386e91a2e0e7402380071a2609041238aa322222a828a3ca9d03d644d27d1c35908fd345e245839a99d7281c04f8aa7029a023468b82a519d6095c0ec8a9d154215c42b58aab156a10b4889865d21720ee45574d17940e027c553808f228e2a740f581ed15462a942ec8ab5049a451455585711f46120c559842f1a2d451e503809f154e02347928ce7155615ac55a9145849a10b4559848b1a2d450e46b8a96a283012c503513f886a0eb289ec7050d0d1b3e5578dfd15521b9c54d82c5154e44ac152913d0ae21b3c1d88aaaa27b02cc12886ee8d9f155c2b8856b15562ad420f8345049a0e6437286cf22660ca289dc2511d56076489ccf7b15393ca605a8d809d5f10741a383e49af7107c37f8d1d1d5e3ca2659cdfd15520d141528d350dce2a6c0a883b107321b9434288d701ed1b9e89c8aab19662a7c3738d7b156944e61e98ba4a26f379c1d34d7b9af6077489ac5d9154535ee6bd8a9ca26718d4559513182ba0ab468f8d310d4a00140e7512f885e2aca896c04f140d44ae0a88153152e0b145534eb781963ada894caaf224f1084559512581fa2a5a891c25d0026033c89185f71cfe186c0ed5123802609742ba81d4a243164c108511f80662a740ee8afd154544761e98052a2370f4c2b88e5f074d44660598092a22f049c08e511582a609140428d030d9e049c6cb832715320bc408e5113848a347a7bdc1ed03c22a9415d8a9e9ccf0d4c7334c879af23dec6438aa29ef72acc6fe8e81014e1074289843b0dfe347484284851ef62ac2643c41d014e38fc5598155190d42b61ec8fe89c7f08e411d823d04822a8454f90ad156935e61d88aa9006a38fa6b9c0b103d6281a69ac42b156532ce3738ab50162097c2b586ef9af20752373c5af0dde2a5c3738d7315451b9e6fe8aa9085a34d47c48ab11e521b9c32980b11966014c0258a9d001e444c128858903a9444e54f824b0ab206240e782ad154e44261298ea382ce36f26b9c0b119122aa469a842d1f12014c55883af1e522abc68e80a90dfe11042868ab28ddf2abc55a80b102ca1bbc5518d73012236f26b9cd671ad62a7c2278aa08ddf2ad42168d350162322455483450dde0e5c68e86ff02ca02a4220850b030534d624188d7152e05946b94759801a0132377c3b9076e0ec45038ab119262aa227dd109153e063c05486ef0df61d6468e8731085a0ee422084fb0aae3ab46738aa104ba3a8c553815d152e07bc0eb82bb154913ee1dc842d073634d427d8ab2a223089467f510f86920d1c5558aa9221b0f3402a510b83ba2a7455791098ab210b405481e5140e32c46bd8ab1153643f41db86ff1a3a0e6c757c485156538fe1d780509b1f0f340274d35848202a420f86770e0a34d42204d719d5a2a8269ac51115652bde57b8a9b1b1e33de0648a99161b056c5594af7829e37ec54c444f95fa0ebc6fe8aa907a62aac57b8559068a113c6fe8aa90166092c2ac8d35085a0d141528d71153638fc5528cf7154e014c1d78399161a2aba71fc2a51ae22a6c6fe8aa9068a077c54e8c8b075e2abc1cc80a71a3a347c632c15515652a462ac8345085a0e722b3c5671d5d2a1e1e58f5c9163378c04948ab91562a1c1dc8c6491570ec41da8a90897722ac71f88b109761fea883c5170a1a2dfa3c2c7850f1212dc3c851058c8e1f5a57fc87113352aee55d8afea20723fc1928930a203124c24785f6935324144d4505d8a4e157a71cc4990bed1e667318e388f271e643bd80d70f252d1682e8b45080e2aba82ec40908062ab26e4c41f1b9127fe21a905d0afa)))) (q (q (ReplayFast.packedGroup 6 0x2acc55684e51e320d242bd41fb81922a6403e80b9002605640fd85a305563434188841b086a10cc33b8aab15662ab437984e51e320d2417982a707d10c460fd80cd0196159c0fd85a301922a6403e815904462a7c00a80cb019a0abc33b86f30556343405c801315660c4455684e51e320bcc5508f2b0b3e164c2fb83e906922aac24c913e86232a64188834b89de0ffa188c5930b421aac55042af956610ac2138aab155a44fc50a8e388557168c0648a9902b201f4894808483f7168c0fd42a78b263cac55041fb956a032454c815904462a7c03e81fb225e34ec0428d1f0ca61cbc68e8311090615dc555855915223a841ce8aa9075e00241a6834b039e0a9c15782ab1fd22a943288a070ed20eec3128ab10c5620a22bbc48301922a640ac849515662ac431a8e97155d0c460648a9900fa05641118a9f225e19dc3798d3b0e62194c00a8ab30622156455590a307522ab41e58aaf09ca3e2c55443118c6a088c54f807d0026011c85085931e562a8478882a5020507ee02381fb0c36187408141fb956a032454c81590642088c54f80cd0196003400985f70a6e14bc7958aa106220634179857703f6084c0df8a9d03522acc3208635128115de03e80b90d5a34a4686866f021e10b421484e3155632bc556422381922a6406680cb00fa352c15282cb058a17dc55381590aee2aac11185750a6e2ad465f8fd1085a2a842d18d3b0da2365a2d1c6ef155d15de6a580cb019a0b2c2fb80130aee07522bfc5770afe17da2bdc3e905e2448203ec07d0af62ad2111c01303a901f611182390026074c1238aa104822a8c1268aa70b462aac1118083010201f411c80b900260a941628a9703aa155c3278a0719662aba327cbdb01e62aa43428f950cbe2abc54e83b92171168e32782231aba2ab46b88ab5049a168c5534d71802a004c739857d0b3a0a046b845a38472088c00981d3155e357455684310c9e091c55085a30446020c040807d017200541528281058a0b1c73f85f7152e0e9423080f3075e321434384011c09357632782230472004c1ef8d5d050235e455382c51c52381c0ea4e29802a15f489f845d2246034a6bcc2810c9e088c00a824d048a2ad4550857d0b3e35c673f913e9abb088c11c8d4b8026074a327c2230af62ad41238aa11fa209343274cf1877235e45034cbf8502032416286908af7088c11c80131ab915d62ba857a8d230c5465f8310844708e40098047153e08f41218aa31542088c3488d1504151a465598a9f04862a841258ab50b422ab42c98249154e33c41868a9905e208f455180470472088c88c8a071d222a6c5578083010202e400a851309ca3c6434686910cba1bcc36983e90a0a000c1a48483155604d41d786ce99e32a7c11e8aa3008e08e41119119140e09245538e9115362abc1218aa104962ad4041807d002a004c108859f066e38a41408e7f1a96173455980cd227e2a5c8338aaa84472a7c1248aa70472011c111833d04862a84124864f85fe2a9a111c24b156a10cc556843515560d245598aaf04862a8411e8aa304922a9c0418081047202e4009862f0b9e082c108822305e20c3454e8a990312139478c868d0d22193c36980210a0e281c2898cf09a9718dc2cf85f6968b18e42f585a4942b10cc2ce8e9c938b058457b82b9154d26e67248a0707962aa446bc0230e8f14342108dce8cab011c07f45ad88421bbc46b439f8e8e2acc0cc819b22022ac42868ab5032e2a8412384230dde005c007839f074e422c1d783d31552281c2d68e6b08b2337c24c8a9702be235a2d6c423155a2d1450a8595068e43d21cfcab51542091c377808b08620e7c55685ad0b2a44b4281c50d08460f0c3ba8df7138a26e422085030ca91d1e00b83ad214644fc1d4841b155a2ad45598747153e065c5508595079e0f4c1e58ab1140e2aa4740850d068e43d43b247479566106c3a349ff82aa352a3a3c3cf07a60f2c5588a0715523a0428683470eca1bf40f086f1153a0f940c8859515411be613f86f90e8d03de0ae86ef1e5e3d8c32c865d0dbe19fc07b80f30906001c7348ab513fe2aac20f87532226155c6b84f638dde1d5c554835300920ebc1dc83c315562ac47c0857122020ea2797c15d0dde000c000802101e62a7434386831d561ba42ab8753155615f455a8e698846093468f4d9b954e057454b81591532054c54d813d193935ee0f68a9c9a2f2aac1d783db156235ec3b04a158dde2ab45a2841d08751b3e04f804887370e6c0b08155154e2a6c12980471b790e6e1dc86ef085a091c04286770d0a1ba4367839b0ab22a7c7d582a522762a5c24590ed1b350e6e123842d0d9e1bbc69d86530cee1ba41dc80471a2e0e6c54b848322762a7c87981028d9f1bbc33b86e90772011c2ab8d1707362a5c24180ff0206004c0068281019a3dec45b8a9d045e06fa052c2471f75011e0238a070d9e0ebc7b140478d9e0ebc55786ef014a2aac0238a9f011e0f0c1df8ab11552376470785570ad2120c24a8ab3156a2a5c797824b22622854553816b15311b3e55791270d9d1d7e3ab8aa88d9f2abc0a6875f15364524553816d02d62a5c7348ab30d9e2ac424380f50d0e44d638287608d9f44d43675149955e1bbc3af8a9b008e2a7c0a682491a962aca8a3c705087544d68a38ab5008e2a7c0f29134a28f2abc37780a51556) (q (ReplayFast.packedGroup 6 0xbcc30d8659155e025403e83c3054e1d5c54e8aa91a7a063c1618e6684871c6437d8659014a093c05a8a9b155e141c2418095085a281c0f081e7153a2a941888ab10786145c3678757097a006c55484651f2a154c5508d5104862aac20f86710556366a188c0a5049e02d454d8aaf0a0e10b4503849515562acc1dc8760849f2a8c1278aa3085a281c03e804701fa0aec188439b869e0e920c6c5691d190296052818d049f2a7c21681e5140d0636052818d04be182a0c6caaf014a10b4503818d1556107c12785570ad62ad412081eb03de2a7455284fb1a1e16e48998aa6849f02942168a0719ce07ac54e418d8ae20e740238435012502962168a07154606340528a9f0ae20bca052caaf1546011c1cd80a508462ad412a8092814b2a8c052824f1542090c55786ef0a06347c3528f11054a0e6c03e80470126094c55382ad2249140e1cd8aa3008e366c12980928737093c5508243085a281c0f38aa5155e1bbc551818d014a106c218843515662ab455a839b138a057c54b439b8b2a3b1a127c42d140e078454e824f154506361cd80471ace2a7c555842d140e176455a8aaf03c22a740c6824f849e3cda1cdcaab122210b450385d9156a2abc112818d87362a82052caaf014a093c112826a814b1bbc2ec8ab50aca2a7c2ac8aab0aae15dc7248aad0852092c2168a07154206342ca857b15520d3c6ec83a912222acc10985a9014a140c3578ab11e2e45122bdc429077e3ffa2bbcaaf15660f2c55483cf156210b446b8a068acb155c2b2439b87362aca2b2c42d05e6281a288ccdf03a9113e0278e5f21f510b655786e715363194227842d1565113e3738a9b155a321c2278aaa885b10b4551851107a63ef41ab911b223e2a7a288c42d154637f455480b30dce2a6c68b80528a0f01f432a444f885a2a8c059911c885b10b471f86e715361bbc55984211a0110b63738a9b0a262aca1f4c03300a10e7e20f83b11aa50e761cf8398869b027c152807d008e44a488a433f83da2a742b58eaa862307bc55242f39f563aac54e8aaf055e07b455242af854a0aec15b82bd056a2a5c07b8aa6854f00843678a9b03d602d455142238a6215520ffc34f150d07ee12881fb155607542ab856b156a44bc2d18bda83f709441cc407f82aa3a6a03ec07f155634d403e8ab281e7142c21d407d8b4601f2066c5a1159d01f60668a9700fa057c03f8aab091603ca050c0cf01a215fa03fc0cd152e0a9c0668a9700fe07fc54f82ad154e07ec50391290142155c152807d008e088c557833f0dde18bc2b486751569088e12981e5154507fe2b880a083f70f4c006805081432abc55986ef019a2a5c0af8421002a02841d68483019a2a5c03e80f381721b8a050c0cd152e01f405c841b15662abc0af86ef0dc62abc37780cd152e106c559815f00fa1cd432c80150906121c1d48ab107920f445548757140d01fe03f8ab3019a2a5c20d815f155e1bbc05c807d1a2501fe5578ab30dde005403f83a50906033454b807d0172057c2108d3080ff03cc342865f0446281c03f8a9f03f62a8c55780a10eae422c55441fb802607ec12881fe80ff088c50380f30d0a197c0f282af154601fc0fd422381e61a1c38286e704462a6a157c3cb0ebe2aba079c0cd152e03cc153c15f156503ce0668a97017203ca0fdc0cd152e01f405c8015054e0944129824f153e2a9c550815d03f6168c68f42a7819a2a5c03e80b9008e024c04a80b51536054468941ffa25e2ad42be81d483f71a0c35280f91b1a3c42066c1fb019a2ad412a800d01122a8c12f8a9f03ca4502066ccf700fa033489785a30cdd03360648a9903f603345518253154e093c55082f304a22a7c0c68cf7012201f405c80151a521a2c0ff810f0b26165427183ff155903361538a9f055e281c00980cb019a07bc55282bb03ae15bc2b242af83f602246e342a783f6022400681e52216281c6ba8aaa84470ebc5598761155d07ee15381fb154e088c54f80c915320334065807d002a0abc5558ca507960f4c5548aaf140e07945518e911536053c2d68ab2855f011c1538093012a07ec5538223153e032454c807d017200541578ab50ab2442c2168aa322323a445038a9b155e079c0a78aa5010a34ec3b382b91b8a34343988aad05e22b84087862f09c616ec2c983fe855f005406480cb019a0a9c02380930ace0abc04a81fb154e2a6403e834d0bee2acc0ad80850cee1cbc3798311155a0d2e2ce834a869b18dc164833e8623056c1a484e507d2164c7a8862f0a0e144455742a783f62a9c1118a9f01922a6403e808b0836168c153831115560d3455a8433155e2acc556815b19e23a6c6b6434d9542442c551844f140e079c5528f691b890c461118a9f0b460a9c550818d0836022c0fd8aa701922a6403e80b9086210d45598aad156a056c27285950cee1a3c37982f11aae443c50381e703ca2a946e28aa2854f032454c8b0d054d0aae15c8af6854f106c0fd8aa704462a7c0648a9900fa021469d86771a1a1cc437982a7156a0aac2188aab0ab20c442c985b48623004c17f82108557032454c807d0836021468686770de60a9c05c8013155a0aac10882f11e322aca155caad083601f433b86f30b2638bc15584e515650aae20d8015001a0fa41f38349068e10045558aa907960e32153c41b0172004c21a84331556) (ReplayFast.packedGroup 6 0x44a50bc425142d2a762018eae8c83107c87e42c5858a190254dc097214d2a6624290868af7050c2bd457d827215f254bc6171bc52a4622890ba82d305a46794a8b85023b2a141c19705052a2620d8dda8227003408947ed92861fb2543c34f1f452a0e7aa8fca9503327c20a4a15815a3832503c0ad1eed276e01e8cd68133026487542cb82ae42d2080c015002e0b2c07e8101011a0e8c0ed42cb85860b2c6f349c9862e0c747f548ab80760d44207838c84b7096c2d08e188ceb17b47cf463582c218d433a42ad855a22ac1dd83b707662a12156c2ad13920f041de8a88939331841e18a80855b0ab463149c59e8e30fa48fc5eb0be615ba12ec25d03b11bb629384ad123d0f1637683c4937f131c37742b18c120ac24dcc3cf1eb9247e48f8cb892e7327c20849418a4e261a48fcb610e19156e293855a855b0ab4633490b88a6070c6ce48e181ae11ba098c0d70261237e1c4838f0076105246bc5471d9a0a3a421c619059e4344169482191be23843fd481d828a06023ffc4770d491d9e01f90e88ebf27945b447578a5e210a3aad0e31bcd0a3e138828e8ea70b44169825d0a211d2e12e81da8de717b4239829d0c59165e1f087290b2d1bbe2288e3508f200fc1c6834f0935116e13a845a887b107c21e402980520dac36e805e8dcf06b439c86b70e96151a368c1cf0be2427a367cd930b551b2e0a88172882f09c459241cb8a62073c1118417032200e411581ca8d5b15ac84e45d38c2a174c31c46ab950a101454146a5807e40641c7469d9bce0e92347c00f0026039a33dc0891b8119c601f8db28cdb0a7c73a46578436085c5c546558f1a1ffc06b87b080ef02b403b4653807636ca327cd630c7919060b6825d066d182e19289508b770f047e08d330d9d16e643a869d1b2116b62138e768b470ac432b89868aff030c08f457d8186058c08f457b815a15de01b80728adf379c1d445658b0e137a284c1ab0ea9141e00b8209041e096c7c2433f83560cfc148450387e6370a27dc5bf07e62d12254c53f039d10b6009800d037d0bce179862487db16fc31d439f8b7a41ea1cec5c31b690d3672886a886230e0c23f42f386220bcc2ff877512e50cfe766854885e70bcc188432783563b82188c62313150bce2e285fd13090b1e40e87fe857f058c86442bd857a208440184a910210af615e89bf0ff50af625b8fc6856b17b42fa82d0855f02340ea42ad91560efc54542ab9c5e42ac2d2424f84e206b486a81f91f6e04b4147424b81ae3cd423742438cf6036211ec1f9163107ee256903e83a708142d541cf87e616aa0e5c071011232f410541c98be617ac167415d8842058439a415384c23a3a052c7b70fc20c943e140838062377203ec4e51391011e0538dd6800b0fb470340018002001454f823d04964442002c001010610b45038005154e08fc1268aa3155e2ad40e582af067e2a92002c001010610b45038047056e00146bd8aa4800344a40004005814a02240c781d50c3a10b4503807d056e0afc5528e6703de2aa40fd8aa2800310b4503807d000a000454f8047056e0afc1638aa503de07b45518a9d031e03dc0fd8aa8808f054c54b80a5012a02242168a0703b233b454e81eb154602d42b88aaf15362aac8a1866c8003054c54b80a5012a022c2168a0703ca07840f38aa3153a2a9405a8aaf1536054439a8d1f0cb234743ab80471552000c0008d130dc60734241875315560d3c6d24047814a0254045842d140e01f43ab804915520f0c1dc855300822ac45558d510c563764707834f05da398c4ed400582a62a5c0528095011610b45038aa702ba2abc0238a9f055a0012023c1c91546011c55381cb885a281c69e8a9d004202941798153152e2abc0ae80951a7e095c0cc8aa10ade444c32e8f628393011c2168a0703d607940e48a9d031e2a7a0e4c0a5011210b450381e503a62a7a023caa703922a7c0a98a9702ba029404a8089085a281c68f8d1d155e011c0e58aa3155207ac54e8f2519ce2aac2ab839e839710b450380a500fa011c55180b703de2a9415a82bd01ee35cc54e40f7831e399a023c0a5012a10b45038153152e057468f8683054a01f402380b505e62a6c30e8d0b01ee2a6413e91171a0507261528153152e2a9c0ae80a5012a022c2168a07155e001639a8d1f1a2619643528001000a1d5c02481cf15520ee42ab8dd91555054e0e58a9f039244a412180a5049e02d454d8095085a281c0f38aa505722a9c0a982490e690a9e28985088397072415282430d96029412780b5153610b450382f3058a44ac55381cb05e20c9c126856b1569072e2168a07014a093c05a8a9b03920b14553834d15423a2c89c41c9849e141c2168a0703922a7c179861b054d0726052824f016a2a6c28382ab15562acc0aa8aaf084212545588517085a281c1e18f99048602540e58311074207244854311923e07260e487348397029412780b515362abc28382ab155612545588ab304860254216855713722ab40e5807e8557090c36f824f155e141c241842d140e0ee475090fe854f090c36f80a5049e2abc2838483011210b450382f30aae3c6c24b8aab225239e2121c24f0a0e10b45038243153e0bcc30d82a71562124466f8d3f014a093c55780b515362acc2898243153e1a6c04a912b02ed0a9e28380a5085a281c1278243153e))) (q (q (ReplayFast.packedGroup 6 0x1aae3558a13080610245084d1795ea31142038c3493db18f471289ec8f53438c34e45158be217d428a47838f521e0a689c5bf0c71343e1968dd28f53035c3d44d0986d21f8a59ecfdd05a1140e2778b3d09e109662df83f30a0628a40cf85eb04b20fb2681cc9f0b01340630b8aa299ef18644f54cf38b7e18e42ce8d430bda186483e8e5d09dd280e6f784f09227244c5014cf19c263c12676c5c50b212b3e1088acf04b218ea4a3c94f0c8e251a66dc537208d2d3e5668b4f0e81179e2df82fc85eb14a41f0844906d2179c81f8ed50e1a0bd480b4cd987c2391a492c0131249335e2f68dcb1f35072e66b85ed0395335e1f985310b560c1c84f454981ae1524000430380ce10520e5c3170a620c0c0e54cd387e6073c66c84f08607073c1c2820706062e2a2cec5f10bd613b42ce8638850b153c2fb4277850a09dc07245cd8b9a3c0265fc30d0241126624c861d075932ce06080fe941f3adc07f46ab8d56283a656c3b517f90d161a2836a994f15646274c8f883e0e5a03dc07b00912eee5dd8bb0946f078c51b4c658c1e18b25ddc55917751bb61b486ec984f07ac528424f8e6e1d0436386b30d7e093a612c5f7061e42ba611c1f91d4e1cda60ec4330c712e8e12c85fa962f2e8c3158baa878f149c1e34305860a4022564c3351ba522b62028d60910b22b44424ab7956e2b22569cad3025a04ac58b4ad3800204a45694ac78b2a304a55bcac7025e04a455b4b4f8d660872505ca0b02950d0631c834080fb01f45a74b6f98ca10fa4b7c94312fa12ac4b7407f8a2601fa03ecc21183a309c6118c2516de100c03e45e787c2179a0a7c5ff029d321e20e840508763196695806098c7133c2404c6198f211fa5edcf831753390c78f4b9f889625925c5c5f716d3118422f801896c323fc16f899a9663108c22046eb8996146a2a4cb6921e215521e3c73d0dd61d242a483c703c2157a592c1d308663872591c2b71e3d2c6623b80e8961b14fc10185a6961710cc83c444f87a6446c2b88017089e02240ea4ae1890e0b2a03fc41d014e01fc690430b82d60c2c7624add973e2b7410b8ba893a7149c0d585489297353c31248db80b23892444c1a91111192e211864a8f33329c16547178476347a388c4151efa1042383c44b0b2f04242cb46ef8116023c0be46998a4e3bc234bcfa50a45175619985d48a2b1a742c0450f863a1e42125d0c70be238c20b7c4af089613d438b413184961f5c098816f0fa904c64a587df02620c6418e87990fa104c6570831d062a04c43c080d719a61c1c3888ccd0d321f0c0848cdb0a2a236a098cae104960c7418a84a7096a2c2c75882d90a1e04c434b450f8b1e1bba098c10902622c8c28789d30d692c2e4a587de95ef231c41f810911792b8618c87a681a3048c090900f01a2005404783a709491e663088451098e1e6255ac06b1e092abe11682350aaa39142d54aad85ca3382555c617069e39f41d34a9f8c8e24ba4abce63003214fc77f42f9813a0be24a5c24b220924166d7907f100710cc1fb47b582ce193a069c5f30be203ec0694799a17a127a125c24b0d2b129c28d413182122c8c34a81308d2f163c49346338356105a2a2c2670bb50fbe73183ee89d301042a98d5087df187c684879885f3101420e8d768497092c28d428f8ac63762125c4c3099605bc18e8319062a092c3c087a709861f443ea80d719a61c1c36387c304e2042417c87e10642374a125c31d0632084c317824b1fae40844c5864301ae11246478cd302121c1c66686c709d218cc69b424b8c5e416a0b7c31d06320c54109828f07420fbc28d905b099240342a28e4f020e0e847eb902101ae092c49c8d390d7a1a5c28f816f0261092e1d090211fae129c7008643191e253c3da824b0c3e0d9c779858313351ed6074833905d22414598867390061e4406b87b48a8b130c54f8ec887df0c5418e83a1051e40921d0ce4f0c2e0fba147c31d062a18441d0828f1c9e0fbe31e857315590e8630884591c9e132c557428f862a0c6418e83ef07423fdc7e986731ff2035c2c78b0b051e0b6469c86bb0d7a1cf4387894b11c211b425a85e30b16255c2a28ffa92972c2c1b1894b0c8a2582147c58f16163f4c3398ff701ae3ac4253858b1ff60d9c0d5828e9297255c1b189468ddf212c25a88548743184422c8221098e252c55584ed0dde10c41d08dd887df0c5418c831d07dd2ace2f9875287df0fbc26589a78fc2254632287d691af3b14663811c87df161c1f744a184e20c9a24ec45909390fbe75882d90a36163c78783ef0c2211641d38aab0942380484f8fd311ae25444ca89711272217c25a824b06ce408a46bc6451fee269c7fc898f10aa162c29680d71ff606ac46b4ab19e1a3fa420c45738c3e11643ba8e4f0c7a2a9c19a8ab109da10cc700835f0b3a047471d801306b615cc2c68540893b12742764ab188b2393c30b8aaf9c02127a556c16b0c9d2aae30890bd09410926124824517a92aa67e78236893b11647278e010939252e4a5845904423aec263838706ee13b4656849c88df3c2c276428f88de3ad41474aa788b2393c30b863d206e05ac7624aa395463bca552ce4f2126147a551ce011c9d2a86881899c953f40a472749198b7e1dd22fdc5ef0bea33aa0a7c6010bf6246204cc14f013116ee01185ba87df0fbc87041138026) (ReplayFast.packedGroup 6 0x541c74ad18b7a336a55cc5350aa92ade55b81e11571289e53c83b114f528967398be09447095c356907e921f243c52342a98552288c5688a2714492fee020838c94b729240f18bfb14ba306c1d88a5a97ff300c5ff83b118093006574907f0b212f866208f4b14e1243e5f383b917d52436486890e97bf364c2d34bab97be3cfc52081e517552f7e5ef8c2717292e365208bcd07722f225abc03f071d2b1e5d883b91769298e2a989dc8b2b16540f181e51cb116562ca8c07158e305a2cac1e70b29293e5318a4f076e292a531c3bb07863002528cf8d14a2078c0f38a6294a329440f78bde94cb294460183b9180929265f08a4893bb27741c74a5f802a004407348af874a0ab2454c8a9115e2d5c4524a3f83de07b40f38b8c947728f451f83b1147529265248a4e94ab3bac5664a4994920ec4525459594be29942ca8a5497f7079c5f0cbe1077e0ee45fd4be1995a30025eec01f003a00025e9cbd317c22f725acc3ab0559293652d83b114b9290e5218a4c82ef027c0bb4ad1877e0ed45ac49c5938a399c5688a6e9ce739cc53783b714d539ce1dd8e9e9cd73a3417e4e69a13618f242ec36710ba3be2733cf43076229a2481c367120632ea732cf8305a528ce5da8a6f03c22faa516ca2d146538ae7138e631dfd2b561c380df1c7927b6208873b07fd01c60388f588c93115c4f6407187022bac20c803918c2437c038808b07fe19224b4c969095a25da471cd5d0c32410c31c8a0308660fe4281801502391d3e39c874f1dee238c56a45399cca14e479949559c56255272fce5f0ed1097e12f863a9cbf14b48394d5789ae2fb22f1c4591db111b62f1846c922712b448949558c2e355a4a9c9531ee62552453c8a70a4539665368a750b2a295a723cdc50bed280685183dc92c728044b144b7870238f211ece47047a188c25b4e519e12279a723d1051e1208f44f387cd1f6a44123c4c78909621e1a722c7f109661f8a25bc4b91c2a1f4425b90d90fad08f611e87dc881706ac205423d847a1eda71fc28b0bc2189217dc4e1093508f617d823d0c020b7c312876f0e921f3432187e10b061f6c29681cd130e157c2d783950eea1f4a6e1d0010fa12d860078050933b037c06d8e2691273eac84e85da85f7163411e4273839a233211ec6010c4638fc4498b610c4a1dac3648e451c8e0c4c42b89311b8608f413982f705f6267419081070212260c710cd8909dd2c7e0f28c0e9127391c722860105be18943b587390e9e2b3477b83610c8e393c58f889308220f7c56a85af0bb633fc710851e963f180416f86250ed61ce4566862305da191c7278ef706c2249c7da87cd163e10642088cfd193e27141d883b514dd2c7e3e68b1f03522242727c1a9112d391e18c8e3e9c8b0c6c71f48938352224c48988909c7f1f643008b550c4a1dac39c8acd1c7706ac3d34e39835606a44404d679ace039a714c95307c2259270ec92b03f2224a703c64312c1381618d8313109137be1ac847886b737941ad4b3181522cc2555caab15b10a9e21082a6869717c41a54db9814e36e2447c0a7111d37162f78dc49ae311d46b84cbf82d632fa6f2c6171cf9044e00a811297470c245d149e188aa27822d1c6090b4526fe30889be8a130b84284464b8482192a023c155008d0a9e0aa82a686970d7c1a54db9883e36e2447c15502e9186e321888e89731f4425c87cc874717b428a42798c3617cc1d182789bbb38941fc808f01de3e426e2c5f51b8a13ba3f7c36706ca1fba5cfc5f706a611d456f490d86ce2432402c6431009279e25987d287470e8c2c049e39dbe278a4b1cb9f12c51ed63da863c9037279c40d4231846239626edc01507f12d761bc841895970dfc01e8480958305b431e4ab995962ae45608b5c9aaf355c32749158bfa24526ebc6450fc1375616f89068c6b10bc31a4dcb807a00626e3c643120d24562ff8601122927de32389f69b6b17ac6da43058a5e186c22884c3152237941bb83049b8b0c2c31e423d9132266411e89309b8722644cc81f91261370601f80e69b6b17c4237863891cf17fc2fe88e69b4b17fc2fe89789b37191c44b4d97a0fe36bc6c6c5cf07ed35ee66480e69af32b1482f4d7588ba34ea6b9cabb20bd0cce19985cb1e3d353e1bb8d4e9ae3031c80941c98bd617cc2f88753018203fc046816d0391353e29783871a9d223e44790029adb3ab472185a6839314d40ea81c89a77187c81d41b9837214cc22d498592f2267c4ad896b126634ec4c24d67998633226aec619066a18f20dfc017002206fa15ac2b50a21355e22c8110833f067c2d44d5388a617da6a8c03108fd353e63c8f3286570b3c169832b1ba9352e22f846107f2424c2784d3f9f7e0b3269dc5ff05e92cf60718d3a80cf1054276806716d11a4613e8fb3167a1a42329c4110ca610525afcb5f08f5204e54884c3071a3792402c813095a201269ec8130962208a69dc0dd003134d606082d29a672a2c7c7492789863792305c8f50c16249a681cd031c0d34c66f38ca49a57176417e4d219f9a05ac7c8424f8a52093c2a34d1782121ca6225872898fb09bc79e48db99e6236a099c13309d51ca63948eb893671cdc3a189b29867042463e4af38bee2534238841095df15ac2b090ce8207059408149af84e226ba509cd1714232844202840315dd2846619840915e5)) (q (ReplayFast.packedGroup 6 0x1f0a03ec07900ee17c46d7886b00fa13741ea81b3037e10b4231907d116e238a0d9c07700f2205403ec86b0c3209d422b84cf0b2206cc19981d50a6901e603e84df0b1201e203ec07910d601dc719876f10d6133c67185c5056e145203cc07700f2136c237807c8a9733f420c446f88a617c4435861904ea365c579863880fb01dc03c84db08ae114c22a886b1a2e0c6471982d90be236bc03e82f5894e1e446cd88711b4a274203cc0771a2e01e423784dd07aa22da03cc86b1b5e01dc71983190c3217c46ae8a0f066609d46f18d1719a631ec2a584dd1f3641f416c84a707aa0f6c17a8463002e004403c42f590d6357403b8cd318f618646f18f9b0be236bc83e8333141e0c6471982d904ea004c006807983aa01e416b855d1d460bd22aec5db0b5e1f7c2ae87d90a4e26122a5cd1708df133c2c8407d8b4e173c2a540779e0601f443582750c3217dc03b8ca10d5501de237807d00ee33f42c883d9083101de435861900fa0c6403b847b0eb6146c15e893f0666060441a8cff04d6235c0578832906b0af45d5475b90d6186466f8e430eb51f1e45787cc88df3c0c03e846f063221ac30c8275085a0ccc673853585363e3a237c86b04ea186429a846f0c7114d643582750c3217dc03e807708f6297429a8319057a060462d88350a8200443e3483590d6186462d807708f614d418c82bd0302003c3e3c079158a1f1c03e853500ee21ac23d82750c3217dc52e8ab70b220c6403c8e33066642dc15e8daf123a012c0598215106a20dc41c88871079247618c886b0c3209d45d5891112392ade1a98391001e150252ec86b063209d430c8c1b0bed20ce56287808a6b146c03bc077106614d426d88b790d6357430c84190666378c709851e80ef14d403b876f8b12137203bc86b0c3201dc65082750bee01f4355c319037e2b042a040778a6a13742c483190a6a136c26e807707b61aaa03bc0770a3d1aae43586190d5618e217ac7911b4a2adc17a46ab906614d4435861904ea01f425385f71b6a38cc16c83191a262e8429285af0fbe157618c87d91b4a2614312876b0ede1ce43a485470aba06a40f086ab112120ce29a8a5c8eb721ac5918e328a6b14d483484de8a6b133c29a45758aea390a29ac07d10d609d42c885671e0101f643582750c3217dc45b853517b621ac13a86190bee15446fd886b04ea18642fb8ddb08f60af40c083190a6614c445b8daf054a38142c6856f13d233f402980510832021c05985db001a41ac10a846f023e03fc562875b00fa20cc0ee8bfe9c0b21ac13a8619050937ee6ed851a9bd73e0c31d4ddd974a148a6edc86b04ea18642fb854f0aa2418c40a4daf86320c4c6cb886b0c3207126cbc86b1b1b18646894d178be215542388a5d87aa1372435c31310d5292e5c88a4b03ba2972667c0b702f524b62df86150b1224b24d9c9b3159933061028ccf1a250e4e6508dea84bf0e4c12f4231807208c24fec609039a394c58848679d4a2b3a432c6c10e723d123e3c7c710ca112c43349f78b9a08f2258c4b10f9121ae18c89f68b2f14b42cb47c78892111c43544b189621f1a25bc041218101c625b807093ef24fc6c449f187aa146a453c8a70b212746312876b0e7206a45888acd13ed1fce3f9881b03521e763ce84b10f35097e0d489d104bd0e4e1c98eb893a32c444e849e9855a251a4e6ce891fb2082249fc5bf0bb633fc6a182531f0d207e8498cc0902b163426e478d8f1a1df23f9c81b0c8e207c56687370e861f243ce87f31d72205243cc9e9127e27c44fe88791a2e27326c4c23d0fbd352e7da8590983714fc5604c0385521eda526cc1b18062932684c459206d194e4a68652914f133c7268379099e229a681c3850aa92f7e68981c497a709845e94b03898e323255fce270aa928166ee89491c491d2e6cb83511b5d152e5ef8d8d0b55000655f8b030001097e2a58e850a4e28120edc1db0e96097a669ccf30a3e1bbc6a5850309da376c8494ccf8bd641f2660c5ed09dd071664181c50c75317e0b3863c8ba3059c19b446f88de17da2e7c011001e17442e7820907ee16aa62dc12102d618f262cc3531ed5315601b80e692cf35740bd42f59c0a214442d884d109e215c17a885290bb0354826896710ba2bfa628c39d0b4d2f4e80d84ee87eb00641fa86ce958316fc560907d0bd618e2560ccc11a8529fe1fb863f011e3e1a1b9c37312921042500ca010821178e30b85e31582193a2cec59d1c5a334c6c44a7d938626b41f089ba8a2b17b439d8514925b14dc681419f9c92067c00b892c9487389427c497f8fca34243f547f7948625fc3fb4a4398a229dc1dd8c54944f37ec7c8497f87820ecc53c497189f225c2283c09120610fc629e850707e124b629e827a864b0c944bf420f8b42083a192c8fb064a24b2154c9c5055229224b8ca7f18b60ee462f4817999e25c2408cc5d14fa0ee462c419f874e3c9c7248091033d09ee13d85a48fef29f41da8c588f970294513479190561e4440888170f96209c3fb8d170f45247648e83dc87e30fc42d545958b2a2f4c77181ef1485336e2a98590995b296c4e24c57876a2f1a613c7f30c8e1fda60cc47720a92ade55b8a08982f158c88049dd80822772513cc17144e0ed41df8c56982f314c53b83b918a11e360e6878c980f39247938e2e98070efc1dc8c1897c3) (ReplayFast.packedGroup 6 0x73c01386211b4a238c312876b0e1216344b184690fa1073e22d8623201a0bfc22d846b07fa3f64013858d097203a431083331a1e082c3d38dc3039e25b47148e1d1655188631190211fae0814801446b9bee016418f446988d211ac5cc80d710960d8c42645cf8c320fb217fc58d05fd157666b85a48a97024467242ff88b6152c18f8223117214c422d862305de35b48068fe914b2176417f907e8a97009c22d8623044632dc45c853105de35b4806831f04fa3ecc353861f19fe13743f6903c8a6b2e445258a3c899317c44ce847e894b17c4559437d88a234ec1bdc38706ee38aa0e4c5550392418a162c4511c6a2d7c69d80e4804f009c3118ee9063a14d2102c0d7039f3bd472a8624836716fc83f414f976e29c40f58c14804f152c098823d0c46088c0d983750a62152c7f3837b070208140a78943004d053e1f98a29039e080c00c8b6909e6033c5c585670c41009e22d8623104a08f4111854b036608140a786250ed61c24173838106c20c5419c82c5185e13242858bad04460dec1c082130a622abc5408c2b15da009c2008c2d083e0c9604e8b6e858b205c7b9898a840b14c487341b38a9604c410281b3040316344a141b3847a288c22d8623104a0b9c10082050446152c18a837d03660ce40908dfd0ab908162a581310c46116c11e854b040a0804111831506720d840a784a5104a18943b58709058a205c65c8324894b08042528623047a14c42c186210b9e354a305c3250c16194e1ca8b128b9f08f422d8623104a288c173822306ee14c42a58fe5094a08147f485cf161a00640678f908b9f176452c44a58a9604c42524597985630b41dc8a66894b080411e82230a960c54311845b040a14c42cb88b9196e0a1c2c184a48b2f08f41118377120a08f42a582230c46116c1028b5505d2288c7f4822514b1081611183d507b20b9c4128a231c3d080611e8cf30a9608f4111874b040a08f42a582230e9608f410085758b7e15d41a88e2e8aeb16fc53f8e2e8abb2eb45f181dd181d152e11e845b0c46152c2ae90248a9708f422d853104463b4c5118623104a0b9c2c6854b0ae7332c28f455d863e14c483e82ff1a850f862df83e08a973fa452c4535847a088c28ac5bf19e60f82264c3d509ad12963108c5888df24442ed445b8c860d6a1f0ce2f0bb6244479043a18a9e3bfa1adc62300ee1f82162c4dd0fda3f8a15ccfeb1c21097e0af8a82837301dc77441b3864a12cc3054121a0222eb2073d02500ef0c6c03b40d3924a337a03bc3131e0621ac0698077031e33a45d4407790d6039c0698077066607543478e33056e374a073c0d300ee21ac30c82751dfe11440cd85751bd5034e06982a101a604843478a5f1b2e21ac03b861904ea039c6b38541006200fc01b8efd037227b40d941b983022b2430c85350c7106ce03b87750b5e21ac06981211b2e039c13a868f14be150460f8efd088a06ca073c0d30242365c4358077152e186413a81b907423c5413a829d05a603ec073803f082106e609080d3037221ac52f8077152e186413a829d05a603ec7cb80e7007e163427083a713d106e603b886b0eea186413a829d0a364364169849518323bec2ec8a5914b61f32090c0771e12118a069c31908de21ac09081a300ee186406981b904be18e42d79105104e20ac49b89b303f21e8a12fc91900ed034e03b886b0ae6048403b80d310d50486237812100ee21ac1d08a9706662b24162861904ea097c15c84e106b63c544fa435b9602024c05783d508310ae63ba84c90b7e194a12fc2c5024201dc1d0891903724414413882b126e257c44f825f131106e62648590824301dc4358ac90742048416281b90a36060415c858d09760d6c435807707422a5c1998f051a4635245d5435b8b7e088c717840f10650ae616281b90a360d6c15c87de86b7163425d42b980ee21ac1d081b90a362b240908e3306b60ae40c08c9b0aaa3b9c6bc435ba08221aa0dcc07710d60e8454b833315920b140dc858d09c20bce3ba85bf19e2147a0dcc2c50372163427041b990d601dc1d082c5159238cc16c8dd3057240e43ef891907fa0ccc4e684a70c32147c66580b106b606e43b582f30c4a0f842fe899f12b6430c5ce435b899217c41ad84a48373307c2aa844506c206e21f0c2f30c4a17f44cf895b21860f847618bd683731c24392846912a62594495884f186625b2069c2750372034c22d437399ea152a069c61901a603ec090833505ad0b1603b886b08a209d477f89d708fe153c2c84077862601dc150886b066601dc162868f06e6075418c820915d2162426e87ed0a36160c2c4885d0f990dce03b886b0c3209d46ae8cb3053a0b4a162c86b00ee09d406e8515053a210c82082c51e060c6443582750c320dcc14e875308e611d420c8de31a4628043e345159e0601dc43582750c32344c50283330a2a3ab40ea8cdf08e611d418c8ab92196146c0c09041066a378c31c85352232157403c87f3133621e40d4910715b9157610a8d9b0f2114d62ec8cce8a2b21ac13a861900ee037414e8f8e80ef0c4c03b846f8a36118e88287de85eb0adc820407d8bb218e203cc79d0f4501de781831900ee01f426d845708a6137c03c886b04ea1634231846f0c320ccc17a8ce705b23e3a231cdaf00ee17c483e407d863201f20d9c7cf0fba1e043ed87d50b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2282379c2750c2618b426c82af855e03743798cdf1f1d0ad634782af855e3e0c69a8f8e855f0b4416782af196507be30982b5059907b658d81ef143107a60f481ed1435077e0ef8a3f146e28d20efc1e903be07b45224753892236c23a7c751150d17a668785e88e570a048194729941e330c07f47238ea227821bfc0df06fe11fa383c0e51c791b3e2f885f51a651a567ee8f908d231ce472b467d80d20c7a2adc3670ab50f161b283c50d31093e0d6824e8ab70e543038cb90e1a1d242ad86388c372efc5e083b9147513ee30c84fa8c031e5c58887da8bd3186419686908ab716bc2ad45cd85c21ec227dc32d1f650a161428449863a0452142c115062e08f408a84490a86188c61d8b0112320a1467f89110a36164473883d507da33742f58d6b18a111263118115047a40945808cff062e39c46a143fd806a0e3a1d6c9af10fd0d360f889da83eb3e142d38207003107c600b9014822b07c432181150c4621ac6ea41f196aa0456311811510d608f43218dc7204a0c6430088a10352268c0e98527039a1cdc1a681f10e66098c391894083a7268c58888a08227075c7568112822f07d48694115822a0c540e9823d022e13ec2df8115075a04c478183fd0c8e245411e88f3125e21544c0898f12ea0424293844b0bd21cac27583df16890ff611e8117203a0eb628f8d431d0e2c0208bc623204a045411e86230a860df46a581d3047a04541be81170c46262c7eb90210c86371c2248cf913450df62de8ff515d1045e1f98cbd082a00ec0358233045a176c36886cf022e0e7208ac1151b3608f41be81150b9a188c80f8647035a23f463e898e822b0df40e9823d0c46150c48c8753114e0df40e9823d0b7e176c48c875321ba04547c2862307fa0b9c48883ad01d21e4c59a8b3b164e15643cf4115822a22521fec91907fa1f342c4861b0ed61a54223461b8e721b9c58888cc87fb188c1fe86250ed61b9c77788c286fb188c812823d0c860df4300c5bd0a6e176c7698572822b17fc3008115111915762d7874e822b06b408a41d38a86074a1cfc62301cd074e0e983190c46074c03b8201138e190c30d8dd506260a6c19c80a515d9074e0e99099047a0e7c10081a311ee09bc79e895b0c8617344b0439f9182074e5aa86430e0e08040d18729037a0e7c11e81bd0b9a068c2df891919e62c342ae81c1007a010423f867d04de3cf44b581d312f119f647c81d311f50e7e11e8dc70cfa09bc1cf8f3d13451ca611e86430402188c46988b5123233cc0de8fa705ce1d4c66088cd1f422bdc0918b0e8e1716bc52a4707907e1c1c41f86430402068c422885f04de3cf44fb88588e0f0b743be41fb8e1e07ea2e7c6230b9d15762f8855c8b9f01dc7ea4201804208043ec435b82620c7a100c6430402188c1ad900c84031f3c311820100ee30ea1b4c32d0b9d080610083690967410c61d4201840212cc3ee84a10f85080625987b30a520da4311883f117a190c46986190402230c3858881203e357478486a71bc6345446288c70e0e1c8e2d785da8e1722f432188d30c46407c78486a7118a231c57b872884031ecc3858737199a238c10046a788a636d472344b386d2190c25981ab1b1a19f6321893904e2105c79e83650cfa268a259cd8d11a50da6311836916aa0b7c4358dc686d30da470388f70c4601dc46081ab04de3cf4781895a86d31a9c300823d0c8612cc0d5826f08163cf435d86bf0e7a1dc42a3854d0c4a14941b0836906ca129c3e687230b7e16242d2896b19e6335c23c47238b12268a259c6a70c0208f4311872300ee407c2df8775118a244c461875309663ed445f475395d2095c49647238c46190c0dc88d28d4f08f401086230c86241c32388fd0b7e1dd441688fb122623e43538fb511e91a9e1d785cd0b2119f62c487cc8967231446684b30e461a621bec6231b8e40844d1837d114119263fa87fd06c61faa31ac7ef12fd15d629389fc88170b6c205434b88660d2a28acd5315e512b630e8aee88d7093431a4469814e27fa22dc6171de50ff61d7896e874307e4753437d835a31f2142c92d19022ba20e9c4ad040907260e98b2507ed066e1b4854c8227066c2d34027a1c62522010c583039e16340e4831d0392145401084c90aa900861428027039211ac30c851502260ff423483170666083401084a706fa31ca010c62308b60bbc1c3805106ee11ac555846508d2072418b80270c32049c73183a109be2edc5388c47181a31042a7802103160d242fb8b9f0c922ce45bb80bd0cf9044e0898ad51c4e2afc6a983771cc5145623481c9062e116c31184bb0c46191c80f8d9b131e24bc0d385fd129511ae311902508d3009c61d861913d60722223cda50c490bfe04e8c86850b07241118c3b063a14520e7c45b16a90726882845b004e073c61d82ff0c4607241bb8387050a11c428d42858c32398c14242ff839e3c2488241c985de0722100c8c115ee233c46341cf88b62d542358201004e073c17f8469062a116c223846b11c636944b6892b12d6230c4b18e5f0c4911a601381cf05fe0c542ba444788d6080422d846b0d4e17fc22386250ed61c242c684688aeb088c1998cf30ae90bfe235880505fd1d2e22390728d57112c83946a7918a081442846218c3e2a8a235c131039d0bfe22d8620839f116c311900d039e188c70a845b05fe) (q (ReplayFast.packedGroup 6 0x229452388c717b202bc05a8ae31702144c46e8b2708ee00fc6648279068243c45f18127049a225246ec12f1a0a41621a0c087011221dc7318340919f11ac5f148c797d62fc4120826317de108c04a808b1e2e11ac3988be30b6a164c5d18ee31d3a0fec41d48a597d6108c04a80b3015602c45ec8ae31702090469288a4918b2fbc5f58423012a0efc52380b3015602c45ec8ae31702102445c851313f5230e1d78beb121e2f9c1d88fe917c922fe1a88b0b07f20e345ea85930aa639845c748a5806a22e4200840517d20d44452838b08ee2c9a45ccf5719622e3a452c8a51ebe154c5c748b784b62f52457ca9b148d229e030805f042e049c7498bd4914b0e343b384011eb62c9a420ca4717d6243c1df8dd917c91cee420835a89571cec782448d89561232387cf2d16d117ee43b85fa87eb08f44d2411b82360fd2236c70f08d9228611d8468912b027c6cc47838f061f92446c8dd034e2292443c347080e16b44e7805e90f311dc80944e78896139a437ca4f14c91ebe0fc87af1a7121ae3b581a31d81217e5c690cd07860edc51e45d58ba635742ea8092836f0bbc4e241b1836e06c400c485d85ca184c177485597ba0122427c16f10c5209607f900b01f90fee2fb8ca1019e42521aecd4306b90d7e2c6835f0aaa37f42ed435f9916176a1aec85506a20d7c2aa858b00ee21742c6885506ba0054820863f00b210cc1fd831d104a35f404390f8904b162c41282e7047a163442789c5129d215642a83f890bb3fc442ac4330c7d21462c58ee8909f160c2c68e4890970c6c18c8630908f05bc80387de908738e446581a7113120f687d80509077077c52c48118c1a20447e6483985c638ca106c317041920de4e287cc906b29b453984e5145520ce4f981cd123520be6148bf303ce29da2e0c9110b81083e41781911be63ba418b8cb5041e18fa417c58b1be515762ae85da8f531ea41d2482b8112021c19b481182da193a38bc09b0e2d201620e84030ec910f61d8843c8ffb1b547c547f78cfe1b7c245842b21da3d923f5c0230092420c04f8b828f9f249465043c782ce3f32176d09309dd0a4e176858705360c6c14982ed078e3bec7f4862b09010f1e176862b078d1e1e306864e878f0f1c14987cd05da1fac14e83130902390456c86290f0e0e0c18c847b18f2224c7968bdf06721fda3c3c48115b2390418990a51b3e048c0eb87870f9e0c643fe478783ae12040c08a4f0f0e1d2c18c8ee68fef02944b847878f0e211a1e3c2ed0b660a4e18d87cd053a0c4c18c829319fa014c7bc80511fd2022404380b30162003c00681d90412047400087f71042136410a8bff105e073441d429386320c4c3e687eb0fee208426c82930de60f1c17686291b66003c0eb87cf0ffb2eac67f85d91ce233423e7c339014a20421e3c4d910420c4c17683c70f9e09745d547f785da1fd6315851a84af095c7d582368fe700345f047ef8112021c19b8fcc8fd7162c17647cf867202943fb47c795f22f2410d8c208f630edc5304787895e1e1a12ec25d213a33423a5ca090e960ee452947ab87560ea40458b088f471d3c1d4479d94562dd41dc8b708f272bc450683b915e91e4674686388eef0ea462047718502331a367c5ed0d9d1dbe5f3842b17dd1d6e0278c891aa1181e2c5807682df181c0b787538b1606e2379c3ab1d1a11ba1e3c91116b10abe13a8613078e0abc13a82a306321bca303c60702dd00060008a5307621d2e5698b6715a62b0c583473f9f06390c668472b80022b141d98a528e1b03ec38583ef03a905be0b787d88e17187c395455f8c32153c2af44e789ea139a303c58b20190d6685183a906b213b227dc4fb063d167e3098fb085c30b84465420f9906167c1078ed68c0314c451441ed83aa249428841e983d207b21bac375070a398a2afc38708e20ddc78943eb9fb610520b7c1cf02de1f7a1e2c6c70b5e3eb46d6416f8c26150c16c816f1db618b426883c50b0e0f1a1e2c16f05b2184c31684d109aa129c76d85870fa21f341b3855f063a0fac3d583c50f610fae0d583eb2002415a2afc16f05b2184c31684d10fa213543e683670b0e129c76d87971dba1cdc2af8781062e18044f587e08c031e9c3ed87d30f86149c301874a8abf0d9c76e873f0e1e06a447089030f550fae4e987da878f0c6438543c599760e5430383c682df163c0b7855f0c260b64316813109b105be2af83190c260b64300855f134e1f5c18a8333063a06043d382d90b0e2c0c3e687db0f861f4c29383c504e21f3c0b78ab10faa114c69083eb1a2a024c03580b6878f0f1c386473383561eca2afc58f0abd1c2e13a831b056a0a8c379c42d0d1f3e3c6748ce705a2023407f460189a618b22afc7d70de60b642af87cd0c2618b42c384d906360c4c2538dd71a021f44300886f0fa9157e34786f305b2338418d86130b0e150c6eb87d30f0218041898e6b0e6e1f0c2af8ccd0eee242c3ea46f38d1e184c16c87d70c5a129c2c386f309b21f346eb87d10c020d9c39f870f1ee61f546fb89190eea0f7c38587dc8de70b642c387d719c2269c7358543037a157e3e687d30c021f6c30387370a4e0f141ca87330f9e157c0f38ab114791a3e309854305b2068c31685870b1e38e413a8e3306361bcc2638a5f0d1e1d6c19981d5059e0b4c3a98da305f91d6e72781a90c8a) (ReplayFast.packedGroup 6 0x2e0405880b5148e2f64004850d00c62fb45f3808101962d3402e90b1020a2db202ec01d1a1a19a4042826500b9041605a8bd90162291c13c81911a8d032e06584951f7d02060318be717de2fac2868bed008e056c0af816116da2d345f182c10209002611d8b81016a02c410d8ae317de096c040828f054e2f9c0048be884b702545f5827917de108410d8ae304762e0413b823f17ca011c282848304b62d340658fbe84ef1cbc380844084b72fbc04584830916121c4208be6847f10244ea8daa84772fbc0aa8beb0a2602540b98bef17d609e489a86a284372fac5f78421008e025404380af015a2f645c0851302aa086c11d8be3047e223c34d872d0ef2141445c8b6c8477032c74c421b97d62fbc0568b810a2602bc5ec80ab148e09e404a808b169a1b2c34f869b0d4619743fb87050fd62f9c5988be51bb215a45f841fd806209da0c8c0470be617bc2fa80890426085c6128bd482d333d45f6415d883a2fa2066c57f16d9011e5f5808b17de011c2868bed00c62f9c1e7807f031a0eac1d18ca280ff0f3c249848f1a61018e043808901162fac5f785131702384c57180b1016a14345f6806317d201fc200840917ca0d4441d855307aa2fea03fc06317d2021c044808b17d6144c5c08e1315c602c452380b517b2108413c807f0426086c10b8b8f17aa096c70c8bf10b260904325876d09fa16dc381407f810e02240458beb0a262e047098ae30162291c2108279012a43bc6b0406397d6144c5c080b517b2021c044808b1c262b8c0588a47084209e41a4840500c622b433386631a3a1b5484284f507c5018e5f5840504f2025404482130436085c5c78bd51c32164c87b404797d62fbc13c834117ce01fc5718047170202c405a8a4717b200740048be9054e099417f40098162291c05a8bd902ba2fac2108279012a002421d86fd107619946b08213042e22da004c0b517b202c45f5842104f202540458087080210243698f0b17ca2f541a88f2104760fe42c980091a521abc3378f171076056c5a6804116da03244124009842e08ec1a881fd1cc2061c0048b8f212a1184031871702b6057c5b680c91699018e68e83970906122c6fc8fa51699011e0ae8beb084209e404a808b02aa018c0238d1f0cde1bec1648d290876291c2008405081202cc5f48be517b200d41ec88be80c705745f5842104f2229452380b317b208fc11d8be317aa19dc37f86fd1a3a1bc4332806317d20d2420290850b5a0f8c2458b6d09c62d34186816880c72fac04a80890b421b4c7ab8b8f032238640668213061a22bc03146d388021024585835117c905765f8815d17b202cc52380b5170209e45f5876105921bfa234c4e31e410b2613c865d153505765f5842104f20254045808704c6090459884690dfa1bec5c086650e6a05743bc80b11076057c5f18b6d148e0a9c5a6801d17d203244538401081203f47ee8be505924314650909480ff0d045f38bef04f22fac05780ad17b22e04369807f17e20904234407f97d20d240568b81015e2f640558a4717d62fbc13c85af00fe22545f2407f8046201420186ff0dfa01fc0f586db0de208ec1b689b3153922560568b81015e2f645f58279112a22845ea4895807602bc055883b04563e4a369cbeb084209e404a8441015a2e045f588950da522e62418fdc912b02bc5ec824104762fc45ea85a1112a08b47dc4895815e2f6411d8bd504822fc405588c286832fbc44a834117d20d5c45c8ae3015602bc5ec824104762fc45ea8b0b118701ac12d883a91732fbc5f58421117219ac382867691732fbc44a834117d20d5c4528a47016602c45ec8b81048208ec5f88bd5161616842008caf1eae3d6c5c78b271f5e06446e548a597d6108413c80951b9a2292457c12b16d9229613c8a9a86832fac2108279114a1bfc37e865d0db61bc4332834117b202bc05988af15c50d065f5823f048208ec5f18bf117aa22e457183411f1636ac27184e5024e32fc5b648b98156291c5f8827917d607fc5f2802308060d1c54e836d03d626ca452c27917d6025421d840508062b8c5f280af17b20904452489597d62fbc210828f15c602b433b8b8117d61b4e02386fa8cef09e45f5809508810a3e5f58bef084209e404a808b051e2d340af87350cee1bec369843b080210242028be517d2321427185050906121c420ce0f17d90a3e5f58bef084202540458089051e2e040588f2917b222543bc815d16da21045f148a583fe2fc2420c0c9148e00745ec827917d6025454d865b0cc219943828841114d225613c8beb012a1bec21d8841966210245f8834183fe2f92153ca47003a2f645f5842104f20254044840505fe10ec10982170df620ec5ea877902ba3a245b6830d17c50a3e5f58bef08420a3c241804704f22fac04a86590df610ec204840517ca2fa464f83cd214e291a13ccbeb01160ebc13c8bed07860ef41db8a4717ca2f9c05980ab01620d3c0ff8bd915c62e041d28bf10a2e120c120828f97de05545f58421012a356c4da8401080a138c6428be884f3230c1d78beb011609e40ff818d0ad22f9424188411c922fbc05980ab01622fa45088bd915c62e0445c86630daa1cb40238a9d054e08ec2c9862f1afe2f5213cc8c3075e2fac04a808b17e2108c5f788c517ca37641a78e0f051e155c60b856d090612542478b4d02be))) (q (q (ReplayFast.packedGroup 6 0x240788cef063203a2087c009004603c468d8a470a162f9c0878beb121e107c051815d17ca11dc0bb8401087605fe37f865d153642e45718b8f046a33ba0bbc15d17ca028c07880230a1600247068adf15c60d4454d8be90cc210148a3410f97ce2fac0048d1b148e107c087815d81e2008c285825b210635543b241498802103c0ae843a81e3051405fc51f0045020e5f58a470786243c24a8bec80972a6c04b8d4480472fbc0118083169a03040bf804b04f22f92041cbeb017e2fb40258be5010603c40a48a4681e302fc5f6848701e22fac286804b17ca05dc041417f97d602fc5f6850d00962f9401f8083004606145a684870292291c0bbc3cd094620220a4c3af029205361e58be68293028c0af8ca90fee3e72031c15500c61c02025c0bf17da2fac0048bef0a1a10840258b811a36291c84185bb0cc2049c382825b0ec9012e004817717de02fc5f68beb00962d34243808315c205343428be70cbe420c1e98a46809700240b28d1b0095050e70582ca8097291c0a1817e806300c402540bf97d6002405f8149047d05363cc8640829305345c081490475096e0048401081215dc571423b97ca420c3308705014e020c1d7800904762b8c2bb85190802110a11dd0830cc21c1405383af1b9208ea0a4c14d17ca049c0a4414d87aa020a05fcbeb010602fc087c3d517c902fe05f8d41148d02fe01180090146420c32c867f0d12050c074817f17de05340b2816302ce10845a68b6d06262f8c16580bf1a161de419187c909ea043a0a1c1270286096a0bbcb6d02723f0a063c6590dbe1dbc6db408382ee031c5f287cd01062faa0a4c14904b73744571417797da008c25d8eb117da008c41040c7818e008c01f825a818f031c5f380230182030c65b8b4d16da10040bb848305961a1c3428705051e2fb414c8a471a322e046dc8bea853335a45f5428f82ee008c3f984e10c2209de2a78cc882ef008c0608b4d018e2f9c01f817709b22fb20bbc009091225141dd8176818f00fc0118c71069e0e2c200827716da031c6e08013017203140608b4d051e14bc5738cc90c1e1f9c6ab428f82ae0d3c72483a9074e361c6038be90906024420d8bef05961394340868b0de2043c1f382f104223b8a063c28f004600fc638854f018e03141a78cc90ada0ea481b86111dd10a3e0118279807e3ce213bc023007e030c12dcf391b81086e2438bee806f420c33087050cbe1c7c25e88050906086a011c03700462fb45f5800904b60ef41e18be5148e11d43ad425b80462fb45f5803704932fbc28687e8806f008c5f68beb006e09dc5f28e4b04b62f9c085824884b70f4c52390830cc21c140fe880517d2428c642856908022fc421187648493008c13b8be5075e2fb45f5846504922f9c1e98a4704b6420a124c27717ca0ebc0118bed17d6119432082490dc909de01b83af00462fb45f5846506f20f641e58a4717ce0994571857b1702145c085880884cb042c54d825b8492197a01bc3af00462fb45f584650012120c01b8be71abe32245238d6904931c7c25e81fd8a1a2fba01bc3cb1abd008e5f58465001211dc5f281fd006e1004011823f9a36291a011c0830046420c32d86d9068a08ee1e78be68437327c5f441fd97d611dc5f287cd010700241d883bf17ce020c5234075877e1f3201bc037098a1f4a01bcbeb090601d42698c2708ee2f94004803680eb11dc5f28beb08ca002403a8be70106327c5238be9077e008c0ced08308060d1c0ce407588ee2f945f583b100e9067679d865a80eb00243f1803788122b8c01b8577063a01d20c9c7a1100d064627c8bee82ef013c523410b890a2fba082c0e901ca031c23c40cd805e012a055cc89148d02166c78a4681031b3c6514061813a43bc02f405d9f7e2d32025c009009500a62048028808f2fb400ec3db00a600260048ae3015602bc5ec8bef003a2e045f5827911422f54023822b1075011e0048ae3015e2f645f7801d170205545f585130842011c04a8089033a082418490a917c500265f7801d17022fac289842104f2025402e843b0e021a844478061164e00745c08009010e049c09580cc80bb2fac204805d17c901865f58bef003a2e04289842104f20254012812f047e2f9402e89d500bd01760048beb011610042028f2117d100765f780470116021c0448e13016a2b8c5ec805d164e0204346801d0426085c0c88bd516da056c0ce8209025a02f4085401d8102199c04380890116384c57180b1148e00740048beb012a37c4456806117ca2fa42008f208103021c044808b1c262b8c05882c9148d017604380890116384c57180b1148e007402385ef0bea09e45f580c500ba02040c9829913b60d0c0e081bb0a86154c1098be5081237c436e836c810302c405a883a80bb02d4058803d1075002602385f509c613bc004812717d62fbc2108047010e033c185811d17c60c3c0b08bd500ba2b8c05580af015a291c5ec8b81217e144c031c6a102ed01760238009024e0c2c5f180cf010e04741878bd517de05845f58421012a01745ec80b3148e0b24889405d808e002409380cf010e04741878bd506162f8c1248bef02c2098c10b805d148e02c45c0812f03fa2c9a02ecbeb17de108402385f30bde17d404a8043003a0be46bb883b17d210241fd8be480132fac5f78421008e025410d8ae30476) (ReplayFast.packedGroup 6 0x2a606c8ae317d601840178bed0a1a10840018b270012049c7018401081e2f940158467077a02a421d86ff1a3a1a0c36d871d153242241b5836f09822f9c5a68343022a10c470084991cc60caa054cbeb17da0364571812707be0184701840f17ca0ef40018b2700561004691850d0842041c05380a917022f64055822710022d345ea8b8f090e062c12f844d0265036606c80831701036606c810f80c22fba06cc0d901e22f942188bed00062c9c5f580070812049c0968b6d01562d345f7809d0842121c0bb40f18012443206ccbed17ce2fac1db8be717da000c5938beb000e049c0558b4d17de1434244841f02be1fdc07887190c8612fa055c51b192d020e0018b27025e001a030cbed00062c9c523801f0e8e2faa02ac4670fc9012e1a88f61190900a61db808317cd001e5f5809d00062c9c012804b17da01545f283bd08ce36ac0148667000e090a02ac04b17da2fac04e8003164e009402a8be9080a107402f866b0e0a07f421f405580aa0d3c0258bed17d6000c593802501062fbc286842100c2373c2008a47190a00d41e68f6080ab012c0018b27004a2fac5f3841f17da00245f7850d1b9e02aa025cbeb00062c9c012804b00aa03645f3810f19ea2f92087c41f021d036604e8003164e00941e8849517de2d340c280bb0d02199433c8dab00be03645f2840108ca00d46d0405580962fac04e8003164e009402b805517ce0f4464f8be9080a107402f86630cd61b54382843f0436324c5c0851317dd086e1e88c9f17d22fac5f284131f162fbc27a87f080ab2fac0018b27004a107c02a8be5021f10241d8806080ab012c00483d700a9012e5f58003164e00945238dd117ca086c54d804b0cb21984202870517d2050c1158be717de027420f84410ec21fdc5c0810f169908ae1e48c9e84372fac5238dd117ca02741d7890f01060d3c5f48a8917de39ec20286670cd61a0c382843f0a1606142b28ad8830b000c5938483092a23ac5a641838012103c0988ea882870f542418003164e050c041849517de2d340af8fcb0d0a197c54d8cf5148d050e5f581430f9905fe34281699eca2fba0a1cbe7076e05a44874083875e00245f7808300aa050a041c3af06a210c464f817f190a138c5f5848300062c9c004842101062d3412f84390a2610dc0bb8b8115c604ec7064083875e000c24a80831c6a00d41c5417f875e327c2418431001210042078beb15c602742108177169a0154041417780062c9c00480bb02be1b8c7e582390d023f843328f5b1701050e52383af193e120c0018b27003e2db40bb8401081e2fac0418ae3013a2d34096814300bd05de7248c851f22160c1c4415d82b62fba087c50b02ca00240c140f18176122c7a68f6481db2a643708d90818b120c2458fdd169900c60048031221a2fac018834f0796327c5f480bf074a2fbc09a8bf108362b642ab8a470146000c593801f0a1613a42358c9917c61bf4332883b018a2b8c01d8f74818b000c59383251eb6084c6f08b80817f1004202838b00762b8a011c34f07960e945f7808f15b22fac5238bed078625142438023169902161e88052806300c45f2850b17d60074523803717d201261e78c9e806f420c6aa88048063000c5938be517d62fb41de84670a1600c45239083006e1984382880517d21624851403197ca2fac5f683bd00062c9c23383d30fc9008e2b68563141d000e01180f1018a000c5f28031169a03045f5825b010a3e5c523804918aa2b8a042c9270d2d00c65f58031148e02fc0618b6d010a2f9c0018be502ba420c211865917e219fc2bc8483059502fe0018be5018a2fb400480bf075e0f048288a46817f2fbc05f8b6d018a2fb4011850b0012121c57086870d0a1c8432f84bd08ca08fc078800915362b8c0768cee817f000c06280f1017e15f46fa8e4b02170c4c07440f58fee2fba076c31901d902165f5800317ca002420f815d047d000e5f5800317ce03145f680f100120edc04286ff0cba03d45f4810b15c62a6c11f410b881e15da042c00317ce02140bb80c517da0edc20f803f01e2008c2858031148e028c087843b15c6100454d83910cbe1c7c2a98201021612fa0bbc0f114bd03d60628bed076e34740859084810b11945f380c517da0edc0788009010a03d452380a302fe03145f683b7021e099457140f597ce03145f683b7021602661ec8944810b11d406280231b2a1482001c03f001202145f5800315c602641a7803f018a03c40118049080210145f484311fb632141e58dd91b82367c1d28305093901260628bed07862a6c3308705012e008c285823b0875000e0628bed01e200246778577081e10045f58be9083a03d452380a30786043c37f86fd0cba1bc485c8049171e000c400822b07ca07fc2ca40f5818a008c1e68d190a4502660628bed001202e406080c3169a2db40ab809915c60f2c10d80f50d0e1c140878055148d043e0788beb001215dc0628bed0046142c05183c3029102661e580c1169a030c5b68157017203145f680230a16086c07a86830d0a1a7c32f8099170234645238a9b07862faa062c0f1021e05dc0c2827917ca00fc23b834f1b8231c456f80c5150243942978ae684f309e45f5412b8256221a13cc0091a36291c0ae823b88422fba0c2c3cf021d05de011800901e215dc0878177099e130c23b897282ef)) (q (ReplayFast.packedGroup 6 0x7400380050906008c003834f000a120c1d2813515b200bc5c0800901960204081400997de00745238beb01462fc420d8557169a0094004846b17c632d441d4025803a291c0518bf100522f5477182471e2e1cc42da400997e22fbc00e8a470146155c0178b81119e08946f0400580062c9c00e8a47000e00a45f4800903fe2fc42148beb01460094002849517de2d340c280bb02be1a043418e6f1b7e199411c824117aa2f641358213044e22b45714005800a2fac00e8a4717da0f0c1244025800a2fac00381ff003a291c4a283c317da137c17e84d9005238940c84005800e07fc1a7801d0052009401d8ad900620e9401180050ada158c1c18471012217dc40785fb1dc500ee0128029082a00bc5c0803b028e00bc5c0813112110096285801d148e2fac051802917d2001c0ff8bf10852000c593801f17de373c5f680250fe2326489e8184804b00745238beb00522fa400381ff17e210a40018b27003e142c6e78bed069e101405f8ae30986389401d82ab0325007600380f1000e0f4c0018b2717ca00a45f48beb080600745f68467077a00944d58f0d0825009600e80030901001e012802f1702049c0034025804a00bc5c08165001205f2003c00700c500965f38b4d20ea01240238003164e2d3405d802917d22f9c1a48425005e2e04025908500c21a043788665142e0f94271859317de13945b6807b024e04ec571802500be026c032864d17b2084c0c381f70dea2f5203dc02f1702058c1d78759023d018e0a38ae280c32f9c5a68003164e02ec0b4404b80062c9c05d817f0dc901265a68be700522fa40018b27148e007c025890f00924212025d0771699011e5a6804717d5012637286e90d0a198403d8fca808f10040148be9005e2e04202840315c62f9401d8a15140e049c5b6815700062c9c05d802917d2011c340868b021a13945f7404780062c9c05d816917cd00be0418ae3005e2f940048047080202a2023cbef17d6144c053802917d2109c0aa8d5b01062b8c0178be517de2fac28980a700522fa421381550096011c0ff8bf10482091c5ec8bd51efe049c21f89d902e5011e024808315c62f9c0238f0d121d011e0148be90692197468e8beb014e000c5938c8f008e3c1c523404b97de2fac28980a700522fa437f8c98805f01240418ae317de2fac289802917d200dc017404997de2fac28980a700522fa42138003164e0ebc0248be700962f940158347080600dc21d8a470dfe0f4436d908117d9012e0a68049875e020c5718bef17d6144c053815500522fa4004834900962f941ea8bed090a323c3728d1d0d421bfc0248874809700a45f4834917de2fac28980a7084e100c01b843b148e1bfc0238d1d191d011e5f78485008d012609381491c1900be7868a46805301245c0802901062b8a014c04917022fbc0aa8beb005e2f9403081270052025c32c9083148e04c46914029810a2fac0248b8117de144c210809917ce029c20080290096327c21d83d100c6291a030c0491702029c5f7806102e902660428beb005e2f941d8841f00922e04053840100062c9c5f7806102aa144c0b9843b02521bfc5b68d1d018a1902042c04917022fac053802f17ca2fbc0aa851300c205cc0938e03148e0efc031876080c300bc5f2869f0cba420c523801d0051012e0178be5075e0ec464f8be6809300a45f580990096012202ec4e307fd012e0178be5010a291c84186610e0a1974051809900c22b8c02e8b4d1f7e012c0b2800d16da057420f802f17ca002468f8239012610cc5f88dbf04822f5421e8bd908023a5202ec09900ba00bc5f28085148e420c32c867f02d101760018b27017202ec02e4099805e2f9404b8659210602145234097890600bc5f280290dbe19fc3208be7030a2fba042c061019a2b8a030c02f17ca000c59380610906025c0428be717d6001c04e84090c82107c1d88127025a34745b686ff01e60afa042c09700120214014409780c2120c02b802900062c9c0048a47012e001c0968b6d013210c41ab84951fc22fbc5a682390176057c371842f13722fc204cca47090600bc5f2800317ce3b94063885480c3000c593806116da04b400340618052012c5a68bef00062c9c05d802f17ca2fac030804980922f9a030c3b1083e3d9424586870dd236da017c02900062c9c0178ae3028608ac5f38beb000e0274097812d17022db46498a47121e215432c804b01ea2d32025c0c91f7d00be01d8009081e01cc18e8ea88053000c06c8ae3021e00bc014806117ca103c1e6804a80c30264093810f00c22db45f7815b00062c9c05e80d915c62fb45f585b90155026601480d915c6043c0178bef00c22db45f68003164e0024039840f09022fac5f283bd0a1a119c04c84bd0982120c243862300622d343c28c9702522e0204cc003164e02f438d86791b2204a4055402981b22b8c087802f17de2fb40018b2700122f9c242802900e610042078beb17ca190436b881880532fbc5f68be7090a043c0018b2700c22db405e80d915c6049c0768be503062fac0148098815732545c040a99d520c74706406197de2fac06c8ae317da1434054806102762e040aa80a702e61a8c38280ab17ca00a43b040ab814e14340aa81730d461c141de876080c302a406c8ae317d601845f6850d00062c9c701840f17ca1204233851b10d1) (ReplayFast.packedGroup 6 0x97403b860d0b1601fc6468d2b025e11c418c8129107504be03f8133107504b603b860d0b1e162c03f8587191a131c097407f862601dc2c380d900fe27140b7825d1022300a03fc07f00ee161c646858f0c1a1e4426387d080ff01dc64685870b1e183409687911bca123c03f90530a2234ac14b883a825b119403b858b0b0e163c306812d025f04bc695813304ba20ea099c0770b1e162c18c89dc825f09d43388e83107104b603b858701b227140b7825d08ca162c64684a70c1a04b476d8e6905521f4c3df855b0f7904b603b858701b227140b7825d191a163c26c8cad0bb21dd203fc0770c1a01fc3c841298082367208dcacd0f65046630f8fcd00ee011a087c89d07f1043654b8ac90666024a085c1050901041e3e681070512161c3cf8e39021a042c375879a82170a242a181bd0b0e120c3798395021618ac5d8410d82de0b6c3ca410b9bba217a083c289005e16cc18e87cd062a041c3e881ab06ce105a083c7c50efe0d9c081c0d703560a4419f846d0d7903d60d5904e81e7161c17182ae81e33e8412b40ef8bd61292076c03b04b103662c787cc819b010453140cb87421ad2064c9f91241031e19a8d14818b2b1c51c409b9126000a015c1ad0a5209c40fc8d2f19aa26dc35d86b500561ac43a686c71f6e08742cc859b1b5a026c0968407049a10a40ac8d26817f07e40b78d390f5e0f1435a40bd966e18ac5a340a98262137a053c36503562a3c205407185c6184c13a86711d060a8a00fc1ab0d210076781851f003a01c409c84ef09e217b460e801e80e300747d78071014e207c3da40a7803a01c4053807711b603a2053c60d0b660f1c085864e80e3371400e8faf1aba186482180ef154a3e44074829d05690076053851b0c32410c05480bd003e371400e862109ba114c3538d5305da16740388cc2803b029c8218d5d0c3202f400f8dc5208200747098e91015201dc0628e012126004c05f40c5a1b2410c6ae8a031b8a01dc8208de90c3213bc1a58461141e0bbc05f8f8f0d1e065c11b831e817f0bbc73240bd814e17246f440a9814e37a42df80a70a36135437585b31bd218640048cf712ce371447180ad083218ac6d987f31f1e003c39f40a799e6029c30690051f9a0f1c327803b0602140a053ccf300ee029c0b380a90c7217b427684ef00b220ac7a940a9814e059c03b8cf3047a17241308e2302f63a4419b80b1108e0ba446d81d9000619cc05440a780ee33cc11e80090c7a18fc05385ed0b5e17242e584ed09de3f840bc83df00b202b47e7831f046e068c1fa8a55104d02e603b82e6814f02d431e863f0bda09542768433014d02ae35c8e3c81532cb40f28a1c814f3f840a98e20814701dc80f40998132134c3ef409d9c62008204cc4cf2209021621b840d0dee1a6203dc7830caa0e543fc40658a5a302449b40098a3e00242a9807b00c9020e49e89c3114623642968c0880cb162c774858b001202140da83150106176c2e58235063a04c403282ef0b1a06342c5900d0012436c2a981a3138a025e5098097128901960328f4906ba238c2e84097935a235449d8e450bfe252a042c0090106176c6c2858d21b6154c2c5806510a201dc2e485cb201a0cec7f887731eba0bbc0338a13135a08f40bc84fa8107020c00480650aa6163486d85d9046208bc4888de10b16214403b863b1e3e403419d885d195608f450989c51359020e0048065046208bc48883f91fe2382400a845f06360c4c17640098b160022031c0290096000a004c063001102063c9879d025a3d3a004c009221218fc77440638bb200262ed858d00ca3ba403b85cb0b920024010823d1aba05e4709841508320bbc78286b90a9e17a403140099dd217242e581790b063ba42e58077010202c417780091572075441d40099dd2020405685c90b1a01942a780091e0a38c401d8063954e3fb2004c5831dd216346c38081016202b42e5854f00ee0bbc423858d0a3630640048131098619cc7a7806280131374238855f001220ea040cee900ee05f46ae816705d218f42f5855519121ab441d407b8ee61062032c58b00ca01ea031c9ad1146218402d89b100c6152446c407b96023ba2033c8470aa6271414d82ee80cb14c47f785d920fe08942b94063801a00544f2906080c32c7c533405587020de42c8403b862a0c4c01d81bd039601642a98410809707845dd403b862600ec02a80590095017e44488b3034e23ba025c315062e105438880af0bb6012c2e2805f2086224a02fc31500760c5c02f87108097105418a803b00aa0c5c38880af0bb6012c2b5805f89da3cb4033405587e61b4425485a902360464181839c809710547e487108093085444f403b80760fcc847404785de0b3a01dc30709e100de15e8b38805f05bc017403186260ce2017c8630f4d00a68388a74804b16343f3402387962b6200fc179003b18e4130863c8013076430a8f1a800f07a458e8b2d03d62872002c8290b9a19541638b3880070014003800307962f92001c00917da00141d78003164e0074523801f00522fa4233819d17d5002600283cf000d001600e8a47000a2f9400483bf17d500265f78009000a2f9400e8a47000e008c0c286850cbe420c5f54023801200145f28003164e2fb471b8054801300145f2801d148e00a45f48beb17de0efc8418037128a196427a87fc800b)))) (q (q (q (ReplayFast.packedGroup 6 0x60c268862f02fe161c0bb87d506b2061a0bbc175030a0ebc0c184d102f20b6476d87d302fe161c0bb84a70c5e05bc19c86050a02064c1ef80090822064441786530e25064e0ba82d91db61f4c0bc850102de377c3938715091a161c3df419186c624320c3c16f06721f2a0c2c17505b23b6c0c184d10c4e161c0b782d91f42075c846800f03320c6c4928f1d0545060e28d817482ff0c64066417d94f2079c5fa417982de05e40174175909e1e9c0ba816f02f301dc3e041758c8a05d20bbc16f0f7105d60b787ba80ff183403f8e6a82d705ac7e641738c5627120b4cceb124a08420b3c13102cb002426f416385460c6c6ff403789b600da064c8291066032427a815d922e025c474415b80ee0b92089c7a705d6044c04b4159935a26ec4e184e71379055e6538c4082ab0c642164117822a02fc18e8d9a81db366c05fd0270c8e00ae03b87ad035a188c464802b050a23f41378923184e3cf435d898f0e7a16244f787cc805701dc3d681ad0c462324076861920be00ac1f6836906421f2469782710d6a3cf4363898f022e0bda015c0770f5a0c5c4c887c90a5200ac05f40ed8426150c093811502de191c81380770f5a22140de86e704021dac0aa84a701da264403c85290a12035406b8e350ff503b603b87ad0c3205bc1f6836901da0c843e48d07130105560b786251c7e177476741539d9240920a1ca2708b5046642f886f03ba07845d587b10a6903ee00b853f01f504360e0819501f7080c07d40e58c3628ec1df8c5680cb019407240fb8b4e200c2d5406581f6187c032810d0796425a086c3d500cb00540328b570ece03741624065801a117407d8281002a187c03283ef0e161d5c2884065801a03ec30f80651632326c85940659aea0b8c0048d5880971eb469787c8808f01a454b8119123217e46fb81310232012c03485530bb6008403b89190b16160c41485af159205bc023901f209a019444f404b82322a5c0868ac90c3201dc03380af0bb2153c31d8d65065a0dec0a19013141500a60258028828701dc18f41198b1604640a1858d07d201dc177858d02de27144a34119828616342aa858b0be204642648eec829307845e041198666160c0a68555029217cc08c414d83aa339c55c4119865a04620a1c583152e163403b8aab074e005c00885330aaa04c40dd40698b062b240868143015e176c2c5804700d2052603b835a808f186403b827d065a011c1418e42828f0adc5124143952e186468984190a9e0dd477e8f048107020c414413580a20ab2099c131037904be2a98e82825b3fa477d848081873e9c33640ab9f4e39d204bc1cd05b6000a02fc8850c8a017a040cc6718de15646024073977207845394055825e0152037c74f07490156026805516c60c740c080090b21015618e818100120152033ce910c79015602680550b423fd202ac04d0b2216f4600404d863a1bbc18a8319009a015422981c305da3e447128013018602ac0e0405580aa0c740c0807309a2013426790db0ee61bbc09884ab1c1201bc1d28f710102211c0d18315063204c42a98067012d02063778f7102620e942c8884721b608bc18a83190262176c2b58fa71a7e04ca037c04d063a0c643a88aeb03e1015618e818100e61344423804d099e436c3b9867b0dde0c5418c813102ce31d47c38637066e007462d85af095601bc02a875108aa2bac543847f0f9a0d841a982b30102215c426885b19b2214a02ac3a500a901be22b80090502159c3b84055908e06c417787cd096e2712026c31d0cf61bbc18a812d1f220c7418a86ef0cf604b40c083190262015403784ab040201cc26784d1108e143c3e68143016a013400883a500a606da026c18109a2211c26786ef009a051c63087510269051e4238013002e03941d282ef0101050e0c084d1108e133c377867b046e08440078017009a04d61d281b680e70c7428d818080df0c740c08fb5063a01cc02a83150dde19ec09681811c1212ac1008131073601bc2d98f7080df0c7425583150b66211c287806f144a134423b80810a1d01ce0c08c930a3501be53e893d137604245b94055863a19ec3778181062a0c6409880ad1c2636040b3812f108e3dc40398fb50e4601bc5d283a507fe10441c0851b08e204cc8168f3300a904ce11e87cd0b2e26a4671859080e702b42bb8e0d00e6380c6318011074a20da097c31d0b660602096cfe1212202d4554407980f204b4639858d103504b603c80090fb101e63ee812f063a04bc0968623108e0c5c03c84b10c8634f403b83ac825f04b4311823d0f12190c69e807710fe04bc03c824f208612c2097c07710fe188c4238315094212c2096c12d13ce1f32096cfb5168104a662f851e81e705ec049863b04a6176a068c451093501fe6f2913680ef01dc03f87f500ee34ac03b807f05c6161c12e81290c560c6c0c0812d01a22eac2c78293152e181c3e6812f1bb203cc1d3829508fa1f4425a87d6825f18ac3ec83190f2e06a442f40d180ee01fc171858f05262a5c3e6862b0b0e0c6c3068f0d1df601447f483130022178c06883a70e5504b618d878082530a6c03f40f380ee01fc1718293152e18346f38587074d01fe03b8c8d00fe32c403b858f191a01fc2c38f0d1f12036467a8efb00a2014c18d82a30022021c0458dff074e00043c0407f80ee162c2c3812d01e6) (ReplayFast.packedGroup 6 0x162c01087de8107163c038408180e20c6c08a401f8a4e182400f86c10e8a02044728986810300043b1407d85ce05d2024c2731169011e2c581190c3201f400480470c32012403b858d0b06154c0d18083004a410c3c8816f0bb6020404e40498012011c19980c90b1a1f9c2c180831bda01240a68baa80933574004804700ee04d404586190092410c33e8d5d0012011c064858d0fce01dc0a18083026a022c30c8049070a153c01290431bda03dc7f9841481ef009430c81c502de2e2c0d0863d056e053a041c1470b1a3c346ae80250c32410c0e280770012011c2c180c90fce05bc09a80b30bb616bc07b85510832085401088a9010503de2c680f6828f16347f441438b1a17cc07b861900fa163430c8009008e160c2fa80c90fce0ccc2888a510566410209ac3330c3222c2097c6470095046600480c9008e136a04ec5af055a020a040c0c90b1a00242c587e700ee4034012823d00561dac35b808120860272040c5e10516239a024c087011203242c680090b161f9c26b85830f2200947ec802103aa082c4148081205e446402440818fce135c03b8bab0bb202044c9894710be10dc44640eb8012032430b804708b2374c4aa8d8b06163424299858d0b16329417d40c98b1600240648047004a3622064c58d0b1600242c186f3019203ac4a38119001e137c09a411980ee06ec01984df055903ae064858b001215542f88882819301dc01281190b061bcc2c5900d025e03240048cdb004220a40a180eb205e052c2ed909d128e051c31e40eb8b061bcc1c3837719b60084414854f201a00240a9835f0b5e055404180eb10ee354a0aac829113e264c4be8395095e1f1a0a9c0211052052c756889f0eba08520a5c021128e25f41ca85348287162c0b2412f819201f208cc12f0b160462097c583070200940048077008e2a5c6dd81431fe6104208cc381082201dc2c6838101920094004888308a6378c7f940c9801217b430686170b1a03241c088828193009403b906d1c4a01dc012906d0c2a185c2f5858d0de6186430682e7201a08f42f680090232185430688290c32185c03b85af213a03ac0ae8003072a032462141198b1a1bcc173900d047a00241af81190aa6220a08cc82902322ecc61e8c4914da15640f580031f56304a08cc829139629f41ca8bb114d607840f580031f563042075c945138614b40ac409da03a252c54f4025804a02741c08d8d07c206cc832835d1cba3e4204ec02500ee41947b681b30a6215542e08d4d007a070c1fb83110bda344a012c1b30a6201dc04e8555041e1d7c48c8024813b16fc3ba85bf0b1601dc2c181b31b1a02740128c77007e353429880090b1a403417387e706be387a012c025013b162c40a402580ee00246c685bf0b160b9c0d9858318ee4034001906521460094414858d0fce055a012c58b0012027401280ea813b16fc097809d0c020082075c1b30b0600246c68c7720ca428c2df862300ee2d5417380031882313c2ac8004813b41942988077025e00841118119013a0c5c2078b011da6332c15c8cff00260494075814a825f083c0d941199a06008207bc3e91fd21552015c6430c8e03dc4ca81190c8e011c4c6802b0262225a08cc4b30f86191c07b816f0c86265403b87ad04e225d42ff862518e616342c4898d1e82263a07bc16f01ee30ec03c8f03088d01e66c6807881ef30ec004816f1e06436448c8f090f9a12e431285df0bfa267c4cb886d12d5039e5488064818301dc69640718f9a03dc14d80f705c60c64189811901ce01c40b682750012164430e8ad10182104409785db1096147a097c5610ace253428a845909b904660738ddd00e205b415640e781ee0b8c07340f780e205bc0b689c507d238cc77d807102da05bc4e240c1863608043ef40718182160c03840c180e2187407b816d04ea04bc08c8e33007e030433884750a71046603881190ac205e40b680f700e20b8c13a861d06a604642b085371fd201dc0a988ab07f20ffc0bf803b06360c642ed8e010c621d2c82d415380e209d430e835311be03dc03881190ac217c41718077053a054c18d85db193a0a7423d851f09bd046613a80710c3a05b407b82bb06a604bc7f485f70b0217640aa88df08e204620aac2e302da03dc15d80710c3a16042ec85bd0b8e09d42fb8353025e3fa41ff84531dfa13743f68baa825f0a6c020861d04ea0d4c09784ad02aa1be400c40718ea61644171807119c20aba07bc17d01ed05fe29d8355167a19c207bc27502fe18744ae81d101ee0d4c151831b007e2cf46bd80190a5e1fca07bc1d10c3a09d407b812f1a9e05520bfc275030605fc1684183837203bc13a861305a63e0c674831b001e0a8c72d84771af505b60b682751bce05fe30981b882db05b40bec2e3037105b64ef827502da3d741d38179863211ba0b6cca30ac615c45458b1512ba05b424b80fe82eb0574414400180020b7c3ef802f00ee05d400082d90b0e1f643f0858f0f9a05e476d895082f31f6c7ef857506321e5a0bbc009204905d600082df02c7162c3ef4001908e163c3e6802f108e00041898176800305d416c8edb075e05bc7868053174a42b477d83e91ef2021c18d816300021df20bbc319030a05dc0ef83af02f205d416c8edb0fa618bc0b783391222161c1d580a50f7e0e540be4177875e05e40ba82d91db6)) (q (ReplayFast.packedGroup 6 0x37c18e814d0102112c294852b0c86216c0848cc51c3634dc27584ff02c2091419483e50de21b320a6c07902621f4a06fc09b03560a14015876b01321ce456689348133188c00380790a860df42c8400780f20c7404c80df029a026404d828901d201e42a1862305de054c28d837307aa10641198dc3000d053604c809b050a00ac3b5873900f2055477b836102990556144878f03562d9204dc09b063201e204dc09b050a188c6c6902082a70df411a841913e216420a7c31d00f1053620c82330ab9026e03c82850a86188c7e2901d0096026c04c8590822f13b43ea40ed9f221f52040c5ff0d5501e6076807920de0c6c0a6808102de1b9c7e280798102150c67b8078810305342a186230102045c423831b020a3f14373906e829b150c3b5802b0102045c61d81059f6a012a076c0ed063e04bc08a802b0ed61ce42c4864300ee074a076c0ed062e150c051906f029a0454015876b0c46211c37381050132053a082c1150c46211c015876b0dce1ce410081a30a9a0d84082814f825e4082082c4cf1596318c1508104829b188c7eb864308ca012c3f0414b912e21f447e414798463afa0a1c0010c65019e28d84cb028e0bf426a87cd09a2019c03b802f028633d40a589dd05ca0634062c8430189052e00e851b09a218340a384cb0b0a00dc0a18cf500ee0bf417285d90aa620ea0a1c0770a3600bc17e84d50f9a132c0a141478a361354265860d05fa414c2688067003a051c3158cf5019a176441d856b03d9051e28d84d502de1f3426582fd028706340b98f890a3d019e033851a82530ab41ee87cc80cf019c26a83e9099613540948e6b0b0a019c26a84cb025239ac2e9807703e20e92094c067046a019c00e84cb0c1a13443e784d50f9a01dc0948143071201043f983ea825301dc03384d50f9a00bc2a9817280cf04a4033851f063a1bba0a1c02f02e5019e30680670a3d04a63068de30252183411b86eb028e146c26890530c7a00740a183311a2605a20a3c51b09a2022409486eb046e007430683150bce05a20a1c0931cda2682094c60d063a050c03581292071050e03b851b005e13543e68f0d09a21bac306858b0712161c3c8817281c3003c006801101c20a1c7b540d986ca0362097c071017d04665bf8b5b09ca2dea04ccb5d19fa0de46dd858901322802089c2d7196603fc22b847e81c3003c008854081bf012c81340bf810202fc0258850817f020405f80c9187502fe00280818102012c61d4081817e045c3e68115047a188c04080e101be036c4238285025e39440a1882d0c4a1dac35b811906ca188c423882d0c4a1dac39c81128287249c4098d9f1fb614f418b827a825f112405f4081817e02043e680bf022e3b2441681150c460c7442389e7050a18943b587390d6e04641b28112823323dc46089231121044e71c854c817f21c447f85cf119609bc08987cd017e226478482d512ed02fe47f831d017d044e0258fd4821b00940bb40f78752008c6f740f183e20432073c0710525035e1b387cc81a7039c11040a3a086028a063c53f0026003c58681f5063d02fe15280a3822a1f62034c3bd0f99012e311806900964134034804b014608f4015876b0e72188c03b8acd0356407a051c0c70096011e11e8005008d012e012806910e2028c03b8b55017e01a408a802b0ed61adc1b486470356012a051c0690c46028a063c06910e102fe03480bf022e08f40128870817f0c74034804700f3366c05f887080d300844f587d10012035c015876b01a601a403b807910ae20c4373883e80f3035c0638d5d0042378c1998079003a0bca03cc0d701a601dc03c82050f4d035e0048115047a034c03b801d0fa223fc46588571306246406b896911e1034e03b816f022a002417040c7840201a403b80090379027669787c28137174c00e8ab50ba901a603483330042378c6c68d5d003a024c55a863d0402068c004802b0ed61adc39c816f00ee0cb428d84a70fa2026c69782051091026e08d88ca80d30084689823c804301dc30c80a900d2008404d831d022a0024465409b81520024010809b018e02a400e85eb00ee16fc83e85a5160206f42e0820107ee005c4e4402180d2183430a861900ee008204dc06900ee183446880690c3202741428077119501a6054800900d2186404d82850fb1026e04e80690fa2186430a861701a60c7410081a30135034e04e80690fa2186430a861700ee210c04dc7d9013623dc47d86ed1201026e16e826f13823cf435e895b03f62032010c82905ce4034010809a818f183430c8d888153186403481170c1a2bfc04ec0690c3208f4012c005004901a630687de806f034c0ed4005862a00242c58005036a40340d18163006e08f4015876b0d6e04ba01bc0050b16002411481b3204900860e688ba800b162c0bb8069000a162c010809d04961634004806902621f9c05c8077201a160c078803704d240f201bc58d0042162c03b900d00d202e404e824b001204c43f3858301e2387c6448418800b162c010809d0496163400481310fce02e403b900d063a160c0358f0d000a02340ec8e1e800b02e403b900d02f61f7c0748037000a08f408987a4813b16342c5816680d316342c58009015200842c68ab10042162c00480690b1a092c3f38077201a18646f1809d0bb22eac17a814e813b3c7c06385da8043) (ReplayFast.packedGroup 6 0x32406981450a45032675d80388187030c622402180421922062ca1d01522cd2061cc4d09ca2dd2060c02b08f50026004846280b3019402c40bf87621f3205cc3b70f9902a61da87cc814f0ee43e6409587761f32022c0450f99024e1e087cc810b0ecc3e6408187861f3203fc3950f9901f6271812480db13bc3ea406b89e21f52032c3f30fa9018614f80c280b700fc032405780020ac2025c0011f51011e00081f280773e9c1a64037909e0cfa013c0010b45009600080608043150c31a401f8002048200dc0012079001e58b8bb1163a2d245bc8bb9085602ec2458f6e800b00e4002831d0b1e18342c5800500ce001c199801b003e0214689832100ee210c0b781bd041a008472b87370e821d0c3598025117a22043d981f9028e3af45a78b97043e09b413182b700ae195c03f855900d5009603b88431cae1d0435f816f0139008649888cb1132266413880cb1a5d007e003801b02de18342c5800500ce01dc42188cd132e24cc00f841707da0d8406c833512b6337409a401f919a265c49984a1133d006e18b8004800f001418b8026800b019c0268077000a01f404c87cd003e00dc003858b04ba06f44cb8843131a23fc21b81cd1725001e04c87cd000201f4013801b000a019c02680770096164405c802501920164010832f1bc6076407580070f22135c3f38b4a806f007c03e8027003600ec023858b12b1007e04c807d004e006c01d806700ee150c2c880371182256c00f88f6806f02643e6807d000a01dc033804d006e1eb441f888100b6233201bc3650356029c2a687410d7e24040a5888b00b6211200dc0390b1e00142c58077037a019c03e825d0c1a02042ec801b1e4e0044362862b00a220ea00dc067007218342c5807d004e021419880810b7e00dc03b80590b1e00143ea806d0c56028c31587cd037a210c0728d231f12014c0288119005e025400d8baf17662dac5dc812b15ad01b601c860d00fa01b2042c04d015218f203ec00500ee410c18f405b86ca016c0424005800a344c30c807c800b001403ec315004d00163ee831500ee05bc00287c30f4e09c419387d880f32e143158b88806f047c63d80cf198d009e01c860d018a009c03b80670b16030403c80e1006e1fbc2c780bf0f9a39ac027809300fa0ab2049c0770125031601c860d00ce01dc2c78a970d8a03146e9882b02621f342c5862b005e3cc405189c4818b1d541d340c18072183406083c70c9d030601c87ef00f2056c6468f310072183405f806704ba01dc0178003191a009c2c5883b037a030418e847318b61e3411a8aba818307c47d3839319420a1a051c1bd005e1f3485680c48127369c1c740278072163c01c860d004e01b603b86c4804f00e40138cd1014618346b14027814600e403c806d004e18346f1858b00ce172c060845309e6024c46b85d9181604f40a090ad016d030601c807900da009c6fb804d09b1028e01c807900da009c0b584f080fb29340b981e31491009e3068077004e043a036c0a30072162c03b81bd00ce097403e831f01820f1c0b581110e1e4124036841881831e1c01c40bf9a5600e2051c0390b1e00e403b831d0c1a1cec026864f1a42028a04dcca10135028e03b88ec8133163c01c408185fa00e203ec0391f9a01e401c860d10ce114c0e28acf001e117c2c5807d045a163c1c7841880fb01e401c860d10ce397422f810f09e101e62f3803880d72e6c56d8217174d019e2c38038809b019c01c4007800e01f2025c0071051011e003895e8073001c3ef402b88a61f5200ec27d0bed001e023802b000e1864689801c800f02fc0038039020a21c2023c01d0c46043201ec013001a0054386401d8c4600748128009003a00ae0038fd4803b01dc0038047003a0c7411e802b0ed61adc0e783171196210c6978930803b011c11e8619009601dc31180a3007a35746f1801d040206f468a804d0bb62df4676401d9bc6007403b8f05063e01ac079403d808e001c4384039847a0094428400780f2001c0b78448800f01e431180070102026401c80f100561dac39c86b7029e08040d1854d0a8e0d841b285e50f9a030406f831918f200f41458c63203d0306078802b0ed61ce4003814f0402068c2a385e50d6e03ec078802b0ed61ce4003814f0402068c5668623018103ee145811a81e3112403c403980f2112401c808100561dac39c812f0636001c10081a30a9a0d84768839e8073001c01c814f040100e6015876b0e720264040800700f2150c31181a31f4e07c42a3854d0a4a0d841b287cd1da203ec07880df038200e40e1803d03020bbc0e481231ae503c67d3813108fe0dfc04d834d05de03c4586818f0c320c5c34a8bd3059903ee04c802b0ed61ce42a6836101020d943e68ed1159a412a06fc00f002603ec0d78706813704dc0e04099800e381c003807900ee230418e809b013224a204dc0790a860c740514099800e0454100886b0055020603c84490c46012c7eb802b0ed61ce404081a30096066c0038e06810301e4003831d0401001e03c8315000e026c1448079063a0d6c3e940078c86020403c80070426191c3e4801d1921001e142802b0ed61c2400387cd197617fc04d86b70e721da41388d3901aa02642948ef70ca20d84222847f0fa1026604c87dc8103026404d828500561dac39286c90ed20a9420080790faa))) (q (q (ReplayFast.packedGroup 6 0x264010803701662c140278c37002202fc3bb405984fa0cf201bc059006e008c08c8c4080b30164034808114d1016661b807514e1015605c8c31086a30e4572850d104500de05c80a714e100665b0801900b2081c00780131b260154045801700ce0e9c01b80df0b5604a445580b680b3015403380051c2d0156045801700ce0e9c09480af00320c4c06f83170bb2367c20a80c700ba016200cc0670116005c1d3801901be2bec0944019806e1474004800f002e0154731811d0116019c1d3808700260014759803f01fe0b5c00c80e50055018618e805f81be06f400280e51086038a02ac08b002e019c1d380870026015408d80fd094501560338005010e022419b8055005e0b9405281048073034c04080a7007101561728134806f022c00b803700ce0e9a01bc0b1025200dc06f8afa806f037c01b403f81c200fc54680b9152900fe04080a718d500de004811b00ce02c40948005015a02d40458089002e003c1c684150bb6175c032813d006e11ec2f680bd05b201540de81150236017a01dc4f50a02208a01bc13d103900ce5e68095178d00c60338021013200cc77d80e7006e04a407b8e49000a037c0308031023e25ec04883990242052201bc02101320334019803702360a5400480df0ce100de1b080df0076149401b87d88077026401080cd0126039c019814b01ee037c00280091ae200ec172803f05b217dc859827f206a0c7406d8843022b039408a414b829609dc80940e781860082049c0210186146a018c083062600c404980a518a5033606680e710b9052e35282950ce1024e0418313012500ee2a9803a81270ce40a58c5d012629ea0a5c81701ae2a820a4ca8502922ff203cc02101862f3201cc0790071034e0698038800f001c01c4107820e00e20a3c59f0071051612e8038828307bc01c413d8b6600e209dcc8d007104e64398038826f3b6c01c41359d6200e2097c4d5007104ae2668038824f18a401c41258c4e00e208ec6130071033630880388197183c01c40c38c5600e205ec62d0071027e26880388033337c00c40338072163c01c802105b202f4019809f168602548568a1e813f00e401980210c56030c50f8067013e03dc04884e91642078459483990b162bea061c039069e32240458dd90736161400483fc806700e401082d9017a2cfc0498085143e2d0c2278b2901862cbc0ee8b21006600e401082d9017a2cfc0498051143d030e01c8b3f00420b6405e809315fa287a04fc03900420b6405e8093012a2cfc6ec8b428043008403dc01f005d008601c858f004101ae01c82810026184c0ea82d3178a31fa010c021189601ac61f8095010a29bc7f48c3480d700e4035802100f629bc75887aa80f700e403580211896024c61a8eb115b101ae01c8c65004300e400f80c3166e047404f802103021bbc76d8067075601ec61f40218072162c0668c35013e04740108ba500ce032c7248413027601aa04fc51f013e030c59b801f023a048e6e187a6813f027c066c11d063a00e400f80cd176a162c421409f824e047426c8483170e030c59b8c35024629bc065809f092a2d4c0a890590d061a7c0b8412380723c3420c858b004104760338123187e045c03f87da818700e408e801f018630d409280671c92162c09041258072007c08e8efb0c4e11cc09185850ae200ec51941238072002464f84d11cd6290c62641218822008208fc3ab074e002480c411d803e030c77d8836818721e43ff80390c4e09da035c0c300d5037600480dc8237039c00f4119810229aa07bc00901ed045e00487d2822b00e4071862b1771020e04180388223008c5998075166d04267f4805300a22ccc59b808b002202fc1d38b3481e72ebc51c8075176901ce072807280e328740538b34803f00e404180010072163c01c8587006204340388a6702120434018807114ce04446158115001203cc0ec84e9003d0446018810d00e20444533411595b204260848c288223029c61640f381e600c603b803081e700e4086809900e20444001825101e6161c7d0411180e204340e38025003e00e4086807114ce0244046858b0b0e34540df8c2d074e029c61540e581ca344441140e58a020392086c03901060432087c5850071043603b83130149042603a8c2c820b299c6178095012630ac56c8c2881f72bec41b40f38002299c5d681eb181d01c6028800d06260c6c0298087023a02240078afd174a3bec1f48f0d00e201dc19c83190412029455e82190ef503c609c818081d700e42c38eb10755039627b880881c72f2c5e880b9179d03866348c6d012a2a4a06fc58b0071037664f80db8056045a06cc86500ad034e5168a31017228ba068c0c3019f20d40538c4316e2139461e40c5818a29a40538c30818b02fc03a8a6a80b70314599400980720024556858f019e131c00486111d760344228822100b635ba067c221098e184475d80d108a2037407189e280b7023c67d849e8013016c2c58008819730d453780a9187d0026004805b80b601c42628e5b0071016e065805b019300147fd405b88a200e411080c901a6149430f801d0a52016c06c80cf0f65036606985e5019203540b780390c3e1144292801d051a1aec39e852904420d8406787330a99034e01c822106c2032406a8037806e1e9a067c0db007e04c44ab83f106e226fa065c039098e) (ReplayFast.packedGroup 6 0x15c4047854b0225003600e8117001204747f48007002603dc2b1839b069e15c4047854b003e283c7b390491e65000600e808300021eb43e480090fa600347f4836100121f4c00380130f46043c0a187d8801b007408e80830012001c096810b002611e43d1806f001a17d42b8808f0a961e2a000c0070001007e7ee807d01420a0486b400b81da04fc8154001825a007c005812d0182035406e80310a32000200fc0670012142c07b80e5007d002e00e80070a160024791800b00ce0eac0c0808300c1007600480110132046a00bc09f0a45000e00e87b7000e155c2d78083003e008c014809901be00940de80170f4e210c0168021147a071c756800300fe021402385a70d52326c07a880a805b020c0de8007010200ca014c0990046007c04180070aae16bc06f8025108606f452080291792005e0cf827d002d00a60538078802f005c6f385db12220e9a012c09915fa176a011c0990426020c3d380df0c8a1f6408387d6804328d42ac8a3c803f16c43ee401d803a026406f811b06260a9431780a500121f443ec87c301ae036200ec099003a16c43d985af01be232c15286030aae18bc024801f11022c3418a81d706722ef445e8057000e1b0c5fc874920ba02e45fb401f81be0a942ab8213009615d40d481bd00fe02a404a87d3000e00245ca8bc315f6075a00ec289054a0042000c0010071006e00081028033000469740038576000a00bc127000500560008290802704f401d803e80230b94001400f800202743d3400b818203c407640078186000e002801b02de006400f8007025e04dc0a380df00ce003c00580030022016c07480ab063a210c07940118006002c0038137003600640978067001e037c0b7801f0ffe0092005c007026e0064097806707560ea448f80150202002a001c01b02de001c09b8019025e019c007811d0022000c0098017058615bc41b40178006004c00d816f000e04dc00c812f00ce003c06f801f107607c401a4013800e04dc00d8019025e019c00780df028e007c6d48016800700440038137003600640978067001e037c0a3816f000633fc37980ff0fe620da001c01b000e00440b78137003204bc033800f01be051c08e801f063a099c32a8003058607542b780fa8007006c00380210bb205bc09b8019025e019c0078003018a0eac48f800a8007006c0b78003000e04dc00c812f00ce003c06f8147003e008c6d480288023006c0b78007026e00640978067001e037c0a3801f002a004418e865500261764133883715f636a40ea806280270064003801b028e007c0b78137025e019c007801501be004c41d8da9106d004e00d8007028e019c00c816f026e04bc0078013106d005e009883a802b006c0038137003204bc033811d075600542b7401381be2bec6c185da8023007c06f801b037a001c09b8019025e019c007816f108603cc01180a28017006c08e80070016007409b808f0a96283c166400780ce001a005c01b00321b3c2488674800f002c00c80070256120c00d80df002e00bc24a848f01de04e401b803d0026006c0b782a5003e047c1d38011068601445348a2114e62874016815f017603e4340864d0312062c0018ead14ad00f600d816f1472004c41e4037803e07c400983a6805f037c003801f0266005c00d80df0032001c095816f003e04c44218bb1175e02fc0104017800e006c01e80df00160064095800902de007c67a88791b52287451c8e3b10860c74349400b8032001c0958009003605bc00f8043008a0084053807501be002c41b8da9176204c4421400b803e00643d3812b0906006c0b78495091e03bc09c80131ade047c1d38b5118722ccc1a181f102be02ec5d781a50015005613e8013803602442a58140800f026400d800f0032136408e816f000e0054009801704fe0ea47c7883708e21442003c01909b2006c007802f0a8604740b7801f011a02447fe83ab106e11c404d80070e52170c2a280a2800f007c00c8543003605bc41b87ff0472129c0518267000e1e9a00ac01b005e150c08e801f03aa01040e0801505a609f401b401580360754020801909b2003c017854302de007c026801500d60ea418a80a3106d01367ee801b02de03fc04780ed075620dc7ed80d08083006426c80210036003c08e816f001a00447c783a904fa20dc1c18041006e3f7407f80ed019e023c234403780361b3c0b78003001e0504039901b00d9003e00d811d00a601440448087001e00340ea80ff1f1e0164166402f81be032200dc06700361f5c01b8645005d00de3228005120d00be00f802f006e1f843ed8145012d00de00f804911a605140014035906e3c9c2ed40078356001a00dc067003e006404f801b01d204dc097812300f6042450e8111003e006404f801b024603a4097807b02120096038802080370064097801b174a147a00dc317003e00bc010801b00ce013419c8137003204bc56c802514d6182c5334025809a0ce400c812f014e0294615401b803204bc010801f005e03140268339026e04943aa87a90752024404785710a3e36f400180a50049006600f802f013204d428d80190042006c05c8069017a047409d8c3101d6141c02a401ba15a019c01b80208033006406580bc8033007c06f8099017a047402785db031a1ab40108c41006e02fc61b8c89006a00640e0801a809f)) (q (ReplayFast.packedGroup 3 0xc3db4005821a0002001c0030009000606f80670012000404c800a8003000400387a7001206ac3e883171266006435d873d0132035c76e831d1135002e00087d101ae001c3d3801b10b100260038067132d001e06f87d9000e002418b800b0f4e06ac00786bb10f61e5a005c31d00131e9c80087a7208a1e9c0d587410d7e0052003c0010fa10016293802680030264000800700ce03da000c0050012046c008800b0002001c18a805e800b001c28d4001800a026400e8001001700ac0038b5f0182020c0054001822e00045d28067000e03dc0094001802e0004004801d023a0034003812d08f204a42fa80f70d3a) (ReplayFast.packedGroup 0 0x831300ee020c06f8067000a1f643ed87c30fc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27163 : (runProg 6 (evenMask 217) (s27163,get4 s27163 0) p27163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h84 h94 h96 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z3997 u12 12) u32 32) u76 76) u96 96)
  have u67 := (R (R (R (R Z3998 u12 12) u32 32) u76 76) u96 96)
  have u5 := (R (R (R (R Z3999 u12 12) u32 32) u76 76) u96 96)
  have u69 := (R (R (R (R Z4000 u12 12) u32 32) u76 76) u96 96)
  have u20 := (R (R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84) u96 96)
  have good : Claims4 f s27163 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4864 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,Z5858,Z1053,Z1053⟩,⟨Z1924,(R Z7613 u104 104),Z1924,Z1924⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z5195 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),Z6856,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2188 u110 110) u122 122),Z3424⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5438 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u94 Z1476 94),Z7059,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2413,Z3692⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5625 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1755,Z7413,Z1755,Z1755⟩,Z2665,(R (R (R (R Z4738 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4887 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6754,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3069⟩,⟨⟨(R u7 Z340 7),(R (R Z5246 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1331 94),Z6889,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2239,Z3472⟩,⟨⟨(R Z649 u69 69),Z5492,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1553,(R Z7090 u104 104),Z1553,Z1553⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3732⟩,⟨⟨Z859,(R (R Z5645 u32 32) u96 96),Z859,Z859⟩,⟨Z1799,Z7508,Z1799,Z1799⟩,Z2761,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4946,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z6802,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z7750,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R Z5341 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z6925,Z1379,Z1379⟩,(R Z2268 u12 12),Z3574⟩,⟨⟨(R u94 Z686 94),Z5576,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1605,(R Z7149 u111 111),Z1605,Z1605⟩,Z2556,Z3783⟩,⟨⟨(R Z914 u84 84),Z5697,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1833,(R Z7541 u104 104),Z1833,Z1833⟩,(R u120 Z2854 120),(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5000,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1175 71),(R Z6834 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z7798 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩,⟨⟨Z485,Z5376,Z485,Z485⟩,⟨(R u20 Z1409 20),(R Z6956 u111 111),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R Z2294 u76 76),Z3644⟩,⟨⟨(R u7 Z725 7),(R (R Z5607 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z7298,Z1712,Z1712⟩,(R u116 Z2640 116),Z3833⟩,⟨⟨(R u20 Z973 20),Z5785,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1879,Z7587,Z1879,Z1879⟩,(R u57 Z2941 57),(R (R (R (R Z4837 u12 12) u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4869 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u69 69),Z6715,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1937,Z7634,Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),Z5207,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z6864 u104 104),Z1288,Z1288⟩,Z2198,Z3441⟩,⟨⟨Z609,Z5444,Z609,Z609⟩,⟨Z1484,Z7064,Z1484,Z1484⟩,Z2426,Z3708⟩,⟨⟨(R u1 Z814 1),(R (R Z5630 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z7470,Z1759,Z1759⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4896 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1107 94),Z6764,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1993 7),Z7733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z344 7),Z5275,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1349,Z6893,Z1349,Z1349⟩,Z2243,Z3509⟩,⟨⟨Z653,(R (R Z5510 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1578 u32 32),(R Z7102 u104 104),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u57 Z2512 57),Z3738⟩,⟨⟨(R u20 Z877 20),(R (R Z5652 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1815 u67 67),(R Z7517 u104 104),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4966 u32 32) u96 96),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z1146 7),Z6810,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z7758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨(R u65 Z424 65),(R (R Z5345 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z6933,Z1386,Z1386⟩,Z2273,Z3591⟩,⟨⟨(R u94 Z695 94),(R (R Z5592 u32 32) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1672 1),Z7205,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2584 u52 52) u58 58),Z3789⟩,⟨⟨(R u20 Z922 20),Z5717,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1846,Z7548,Z1846,Z1846⟩,(R u120 Z2859 120),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z5014,Z288,Z288⟩,⟨(R u120 Z1224 120),Z6840,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7824 u104 104) u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R Z489 u76 76),Z5388,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6983,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R Z2318 u46 46) u61 61),Z3651⟩,⟨⟨(R u71 Z742 71),(R (R Z5611 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z7303,Z1729,Z1729⟩,(R u116 Z2645 116),Z3858⟩,⟨⟨(R u20 Z981 20),Z5800,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1897 u5 5),Z7591,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4842 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4874 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u69 69),Z6725,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7690,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5236 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6874 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2219,Z3449⟩,⟨⟨Z629,Z5464,Z629,Z629⟩,⟨(R Z1499 u125 125),Z7073,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u64 Z2462 64),Z3715⟩,⟨⟨(R u65 Z843 65),(R (R Z5634 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z7494,Z1763,Z1763⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4924 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z6788 u104 104),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z7741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z365 71),Z5297,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1363,Z6897,Z1363,Z1363⟩,Z2248,Z3531⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5515 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1595,Z7128,Z1595,Z1595⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨Z897,Z5670,Z897,Z897⟩,⟨Z1819,Z7524,Z1819,Z1819⟩,Z2836,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4982 u32 32) u96 96),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z6814,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z7769,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R (R Z5350 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z6939,Z1390,Z1390⟩,Z2280,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5597 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z7249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2590 116),Z3805⟩,⟨⟨Z958,Z5745,Z958,Z958⟩,⟨Z1853,(R Z7561 u111 111),Z1853,Z1853⟩,Z2866,(R (R (R (R Z4828 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5035,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1242 57),Z6844,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2164,Z3385⟩,⟨⟨Z493,Z5408,Z493,Z493⟩,⟨Z1447,Z6994,Z1447,Z1447⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3663⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5616 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1740,Z7355,Z1740,Z1740⟩,(R u116 Z2649 116),Z3864⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5821,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1903,Z7596,Z1903,Z1903⟩,(R u121 Z2961 121),(R (R Z4850 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4882 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1082,Z6734,Z1082,Z1082⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7705,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5241 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,Z6885,Z1322,Z1322⟩,Z2235,Z3458⟩,⟨⟨Z641,Z5480,Z641,Z641⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7078,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u64 Z2474 64),Z3725⟩,⟨⟨(R u65 Z851 65),(R (R Z5639 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u3 3),Z7503,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4931,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z6796,Z1129,Z1129⟩,⟨Z2048,(R Z7745 u111 111),Z2048,Z2048⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z387,Z5318,Z387,Z387⟩,⟨Z1373,Z6919,Z1373,Z1373⟩,Z2256,Z3566⟩,⟨⟨Z679,(R (R Z5520 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1601 u96 96),Z7133,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 Z2547 121),Z3776⟩,⟨⟨Z910,Z5683,Z910,Z910⟩,⟨Z1825,(R Z7528 u111 111),Z1825,Z1825⟩,(R Z2850 u56 56),(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨Z261,(R (R Z4986 u32 32) u96 96),Z261,Z261⟩,⟨(R u71 Z1169 71),Z6829,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z7778,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R Z462 u12 12),Z5361,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1394,Z6950,Z1394,Z1394⟩,(R Z2290 u76 76),Z3633⟩,⟨⟨(R u7 Z719 7),(R (R Z5602 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z7273 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3821⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5768,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u116 Z1860 116),Z7578,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R (R Z4832 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5040,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1270 121),Z6849,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2183 u110 110) u122 122),Z3413⟩,⟨⟨(R Z519 u3 3),(R (R Z5433 u32 32) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7018,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2407,Z3679⟩,⟨⟨Z788,(R (R Z5620 u32 32) u96 96),Z788,Z788⟩,⟨Z1749,Z7401,Z1749,Z1749⟩,Z2656,Z3881⟩,⟨⟨Z1032,Z5845,Z1032,Z1032⟩,⟨(R Z1920 u69 69),Z7601,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3018,(R (R Z4859 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4866 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1056,Z5862,Z1056,Z1056⟩,⟨Z1925,Z7614,Z1925,Z1925⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z316 7),Z5198,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z6857,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2189,Z3425⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5439 u32 32) u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u94 Z1478 94),Z7060,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2417,Z3694⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1756,(R Z7418 u104 104),Z1756,Z1756⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4888 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6756,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z7719,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R u7 Z341 7),Z5256,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1338 u122 122),Z6890,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2240 u111 111),Z3475⟩,⟨⟨(R Z650 u69 69),Z5497,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1564,Z7091,Z1564,Z1564⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3733⟩,⟨⟨Z864,(R (R Z5646 u32 32) u96 96),Z864,Z864⟩,⟨Z1805,Z7512,Z1805,Z1805⟩,Z2764,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨(R u7 Z1141 7),Z6806,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),(R Z7751 u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5342 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z6927 u104 104),Z1381,Z1381⟩,Z2269,Z3577⟩,⟨⟨Z689,(R (R Z5588 u32 32) u96 96),Z689,Z689⟩,⟨Z1659,(R Z7153 u104 104),Z1659,Z1659⟩,Z2560,Z3784⟩,⟨⟨Z915,Z5703,Z915,Z915⟩,⟨Z1836,Z7542,Z1836,Z1836⟩,(R u120 Z2855 120),(R (R (R (R Z4813 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5001,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1182,Z6835,Z1182,Z1182⟩,⟨Z2131,Z7799,Z2131,Z2131⟩,Z3372⟩,⟨⟨Z486,Z5377,Z486,Z486⟩,⟨Z1424,Z6961,Z1424,Z1424⟩,Z2295,Z3645⟩,⟨⟨(R u71 Z733 71),(R (R Z5608 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z7299,Z1723,Z1723⟩,(R u116 Z2642 116),Z3837⟩,⟨⟨(R u20 Z975 20),Z5788,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1893 u5 5),Z7588,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u57 Z2945 57),(R (R Z4838 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4870 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1072 u69 69),Z6716,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7639,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5209 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6865,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2207,Z3443⟩,⟨⟨(R Z620 u5 5),Z5447,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1485,Z7068,Z1485,Z1485⟩,Z2454,Z3710⟩,⟨⟨(R u1 Z817 1),(R (R Z5631 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z7489,Z1760,Z1760⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4899 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z6769,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z7734,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z361 71),Z5276,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,Z6894,Z1352,Z1352⟩,Z2244,Z3519⟩,⟨⟨Z654,(R (R Z5511 u32 32) u96 96),Z654,Z654⟩,⟨Z1590,Z7112,Z1590,Z1590⟩,(R u57 Z2515 57),Z3739⟩,⟨⟨(R u20 Z879 20),Z5653,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1816 u67 67),Z7518,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4979 u32 32) u96 96),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z6811,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z7759 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨(R u65 Z427 65),(R (R Z5346 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,Z6936,Z1387,Z1387⟩,Z2274,Z3606⟩,⟨⟨(R Z700 u110 110),(R (R Z5593 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1674 1),Z7211,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2585 u54 54) u58 58),Z3792⟩,⟨⟨(R u20 Z924 20),Z5723,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u116 Z1847 116),(R Z7549 u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 Z2860 120),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,Z5021,Z289,Z289⟩,⟨(R (R Z1229 u84 84) u96 96),Z6841,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7827 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R Z490 u76 76),Z5397,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6988,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R Z2320 u46 46) u61 61),Z3656⟩,⟨⟨(R u71 Z745 71),(R (R Z5612 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z7310,Z1734,Z1734⟩,(R u116 Z2646 116),Z3859⟩,⟨⟨(R u20 Z982 20),Z5801,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1899,(R Z7592 u104 104),Z1899,Z1899⟩,(R u121 Z2955 121),(R (R Z4843 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4875 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z6726 u104 104),Z1076,Z1076⟩,⟨(R (R Z1973 u104 104) u118 118),Z7691,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5237 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u94 Z1315 94),(R (R Z6875 u104 104) u111 111),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2223,Z3451⟩,⟨⟨Z632,Z5468,Z632,Z632⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7074,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2463,Z3716⟩,⟨⟨(R u65 Z845 65),(R (R Z5636 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z7496 u104 104),Z1764,Z1764⟩,Z2719,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4925,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1116 94),Z6789,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2019 71),Z7742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z366 71),Z5302,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,(R Z6898 u111 111),Z1368,Z1368⟩,Z2250,Z3534⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5516 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1597,Z7129,Z1597,Z1597⟩,(R u121 Z2541 121),Z3757⟩,⟨⟨Z899,Z5671,Z899,Z899⟩,⟨Z1820,Z7525,Z1820,Z1820⟩,Z2837,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4983 u32 32) u96 96),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z6817,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z7771 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨Z436,(R (R Z5351 u32 32) u96 96),Z436,Z436⟩,⟨Z1391,(R Z6941 u104 104),Z1391,Z1391⟩,Z2282,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z5598 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z7252 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2602 116),Z3806⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5748,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u116 Z1854 116),Z7567,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2868,(R (R (R (R Z4829 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5036,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1248 57),(R Z6845 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2166,Z3386⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5424,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1461,Z6995,Z1461,Z1461⟩,(R (R Z2346 u110 110) u125 125),Z3670⟩,⟨⟨(R Z780 u12 12),(R (R Z5617 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1743,Z7356,Z1743,Z1743⟩,Z2651,Z3866⟩,⟨⟨(R (R u20 Z994 20) u52 52),Z5830,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1905,Z7597,Z1905,Z1905⟩,(R u121 Z2962 121),(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4883 u12 12) u76 76),Z35,Z35⟩,⟨Z1088,Z6737,Z1088,Z1088⟩,⟨Z1977,(R Z7707 u104 104),Z1977,Z1977⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5242 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1325 94),Z6886,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R Z2236 u111 111),Z3469⟩,⟨⟨Z644,Z5486,Z644,Z644⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7084,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),Z3726⟩,⟨⟨(R u65 Z853 65),(R (R Z5641 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u3 3),Z7505,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4932,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z6798,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z7747,Z2052,Z2052⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),Z5325,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z6922,Z1375,Z1375⟩,Z2259,Z3568⟩,⟨⟨Z680,Z5521,Z680,Z680⟩,⟨(R Z1602 u96 96),Z7136,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u121 Z2548 121),Z3778⟩,⟨⟨(R Z911 u84 84),Z5685,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,Z7530,Z1827,Z1827⟩,Z2851,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4987 u32 32) u96 96),Z267,Z267⟩,⟨(R u71 Z1171 71),Z6831,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z7779 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨Z473,Z5369,Z473,Z473⟩,⟨(R u20 Z1396 20),Z6952,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R Z2291 u76 76),Z3635⟩,⟨⟨(R u7 Z720 7),(R (R Z5603 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z7293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2634 u52 52),Z3823⟩,⟨⟨(R Z969 u67 67),Z5772,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 Z1864 116),Z7581,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R (R (R Z4833 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5041,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R Z6851 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2185 u110 110) u122 122),Z3415⟩,⟨⟨Z535,(R (R Z5434 u32 32) u96 96),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z7054,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2408,Z3689⟩,⟨⟨Z799,(R (R Z5621 u32 32) u96 96),Z799,Z799⟩,⟨Z1750,Z7405,Z1750,Z1750⟩,Z2657,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),Z5846,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1921 u69 69),Z7605,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z3019 57),(R (R Z4861 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4867 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,Z5864,Z1058,Z1058⟩,⟨Z1928,(R Z7623 u104 104),Z1928,Z1928⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5201,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1280 121),(R Z6858 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2194,Z3427⟩,⟨⟨(R Z545 u67 67),(R (R Z5441 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u94 Z1479 94),Z7061,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2423,Z3696⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5627 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1757,Z7446,Z1757,Z1757⟩,(R u116 Z2694 116),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4890 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1104 94),Z6757,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1990 7),(R Z7723 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z342 7),Z5266,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6891,Z1341,Z1341⟩,(R Z2241 u111 111),Z3501⟩,⟨⟨(R Z651 u69 69),Z5504,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1566,(R Z7092 u111 111),Z1566,Z1566⟩,Z2507,Z3735⟩,⟨⟨(R u20 Z866 20),(R (R Z5648 u32 32) u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1813 u67 67),Z7513,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4953 u32 32) u96 96),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1143 7),Z6807,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z7754 u104 104),Z2083,Z2083⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5343 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z6928,Z1384,Z1384⟩,Z2270,Z3579⟩,⟨⟨(R u94 Z690 94),(R (R Z5589 u32 32) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1663 1),(R Z7158 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3786⟩,⟨⟨(R Z916 u84 84),Z5704,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1839 u52 52),(R Z7543 u111 111),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 Z2856 120),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5012,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u20 Z1183 20),Z6838,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2136,(R Z7808 u104 104),Z2136,Z2136⟩,Z3373⟩,⟨⟨(R Z487 u76 76),Z5378,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6973,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2310,Z3647⟩,⟨⟨(R u71 Z736 71),(R (R Z5609 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z7300,Z1724,Z1724⟩,(R u116 Z2643 116),Z3840⟩,⟨⟨(R u20 Z976 20),Z5794,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1894 u5 5),Z7589,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u57 Z2946 57),(R (R Z4839 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4871 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u69 69),Z6721,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7648,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z330 71),Z5213,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6866 u111 111),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2210,Z3445⟩,⟨⟨(R Z621 u5 5),Z5454,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1487,Z7069,Z1487,Z1487⟩,Z2459,Z3712⟩,⟨⟨(R u1 Z823 1),(R (R Z5632 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z7490,Z1761,Z1761⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4921,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1110 94),Z6783,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),(R Z7736 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),Z5292,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z6895,Z1358,Z1358⟩,Z2245,Z3522⟩,⟨⟨Z657,(R (R Z5512 u32 32) u96 96),Z657,Z657⟩,⟨Z1592,Z7118,Z1592,Z1592⟩,(R u57 Z2518 57),Z3750⟩,⟨⟨Z882,Z5661,Z882,Z882⟩,⟨(R Z1817 u67 67),Z7522,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2771 u125 125),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4980 u32 32) u96 96),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1149 7),Z6812,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R (R Z7760 u104 104) u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319⟩,⟨⟨(R u65 Z428 65),(R (R Z5347 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z6937,Z1388,Z1388⟩,Z2276,Z3608⟩,⟨⟨Z705,(R (R Z5594 u32 32) u96 96),Z705,Z705⟩,⟨(R u1 Z1675 1),Z7217,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3801⟩,⟨⟨(R u20 Z926 20),Z5736,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1848,(R Z7557 u104 104),Z1848,Z1848⟩,Z2862,(R (R (R (R Z4826 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z291,Z5027,Z291,Z291⟩,⟨Z1235,Z6842,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7843 u104 104) u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z491,Z5404,Z491,Z491⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6992,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3658⟩,⟨⟨(R u71 Z748 71),(R (R Z5613 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z7322,Z1735,Z1735⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R u20 Z984 20),Z5812,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1900,Z7593,Z1900,Z1900⟩,(R u121 Z2956 121),(R (R Z4847 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4876 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6732,Z1077,Z1077⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7693,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨Z334,(R (R Z5238 u32 32) u96 96),Z334,Z334⟩,⟨Z1317,(R Z6878 u111 111),Z1317,Z1317⟩,Z2224,Z3454⟩,⟨⟨Z635,Z5476,Z635,Z635⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7075,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u64 Z2464 64),Z3719⟩,⟨⟨(R u65 Z847 65),(R (R Z5637 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z7497,Z1773,Z1773⟩,Z2735,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4926,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1119 94),Z6793,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2022 71),(R Z7743 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231⟩,⟨⟨(R u71 Z368 71),(R (R Z5314 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,Z6900,Z1369,Z1369⟩,Z2253,Z3563⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5517 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,Z7130,Z1598,Z1598⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z908,Z5673,Z908,Z908⟩,⟨Z1822,(R Z7526 u104 104),Z1822,Z1822⟩,(R Z2848 u56 56),(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4984 u32 32) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z6818,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z7772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨Z440,Z5352,Z440,Z440⟩,⟨Z1392,Z6942,Z1392,Z1392⟩,Z2285,Z3620⟩,⟨⟨(R u7 Z714 7),(R (R Z5600 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z7265,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2611 u118 118) u122 122),Z3808⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5749,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u116 Z1858 116),Z7568,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2869,(R (R (R (R Z4830 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5037,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1265 121),Z6847,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2171,Z3388⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5431 u32 32) u96 96),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1464,(R Z6996 u104 104),Z1464,Z1464⟩,Z2402,Z3674⟩,⟨⟨(R Z782 u32 32),(R (R Z5618 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1744,(R Z7357 u104 104),Z1744,Z1744⟩,Z2652,Z3868⟩,⟨⟨Z1023,Z5838,Z1023,Z1023⟩,⟨Z1914,Z7598,Z1914,Z1914⟩,(R u121 Z2963 121),(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4884 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6738,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z7708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5243 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1326 94),Z6887,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R Z2237 u111 111),Z3470⟩,⟨⟨(R Z646 u69 69),Z5488,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7085,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3727⟩,⟨⟨(R u65 Z854 65),(R (R Z5642 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u3 3),Z7506,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2757,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4933,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z6799,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z7748,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5327 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z6923,Z1376,Z1376⟩,(R Z2264 u12 12),Z3569⟩,⟨⟨(R u94 Z681 94),Z5530,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1603 u96 96),Z7137,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2550 121),Z3780⟩,⟨⟨(R Z912 u84 84),Z5691,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1829,Z7532,Z1829,Z1829⟩,(R u120 Z2852 120),(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4989 u32 32) u96 96),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1172 71),Z6832,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z7787 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨Z476,Z5371,Z476,Z476⟩,⟨Z1398,(R Z6954 u104 104),Z1398,Z1398⟩,(R Z2292 u76 76),Z3641⟩,⟨⟨(R u7 Z722 7),(R (R Z5604 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z7294,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2635 u52 52),Z3824⟩,⟨⟨(R u20 Z971 20),Z5778,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1866 u104 104),Z7582,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u57 Z2939 57),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5046,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z6852,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2186 u122 122),Z3417⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5436 u32 32) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u94 Z1474 94),Z7055,(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2411,Z3690⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5623 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1752,Z7407,Z1752,Z1752⟩,Z2658,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z1046 u5 5),Z5848,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1922 u69 69),(R Z7607 u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3020 57),(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4868 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1067,Z6713,Z1067,Z1067⟩,⟨Z1931,Z7633,Z1931,Z1931⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z320 71),Z5204,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1282,Z6859,Z1282,Z1282⟩,Z2196,Z3430⟩,⟨⟨Z599,(R (R Z5442 u32 32) u96 96),Z599,Z599⟩,⟨(R u94 Z1481 94),(R Z7063 u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2425,Z3707⟩,⟨⟨Z811,(R (R Z5628 u32 32) u96 96),Z811,Z811⟩,⟨Z1758,(R Z7448 u104 104),Z1758,Z1758⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4892 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z6759 u104 104),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z7727 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z343 7),Z5270,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1346,Z6892,Z1346,Z1346⟩,Z2242,Z3505⟩,⟨⟨Z652,(R (R Z5509 u32 32) u96 96),Z652,Z652⟩,⟨(R Z1574 u32 32),Z7097,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u57 Z2509 57),Z3737⟩,⟨⟨(R u20 Z875 20),(R (R Z5649 u32 32) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1814 u67 67),Z7515,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R (R Z4786 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4959,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1145 7),Z6808,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z7755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5344 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z6932,Z1385,Z1385⟩,Z2271,Z3589⟩,⟨⟨(R u94 Z692 94),(R (R Z5591 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u1 Z1666 1),(R Z7163 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3787⟩,⟨⟨Z917,Z5716,Z917,Z917⟩,⟨(R Z1842 u52 52),(R Z7547 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u120 Z2857 120),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨Z286,Z5013,Z286,Z286⟩,⟨(R u120 Z1212 120),Z6839,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,(R Z7823 u104 104),Z2151,Z2151⟩,Z3375⟩,⟨⟨(R Z488 u76 76),Z5385,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6978,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨(R u71 Z739 71),(R (R Z5610 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z7302 u104 104),Z1726,Z1726⟩,(R u116 Z2644 116),Z3854⟩,⟨⟨(R u20 Z978 20),Z5796,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1895 u5 5),Z7590,(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u57 Z2947 57),(R (R Z4840 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4872 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u69 69),Z6723,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z7688,Z1957,Z1957⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5235 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6869 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2217,Z3446⟩,⟨⟨(R Z625 u5 5),Z5458,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1490,Z7072,Z1490,Z1490⟩,Z2461,Z3713⟩,⟨⟨(R u65 Z840 65),(R (R Z5633 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z7491,Z1762,Z1762⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4922,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1113 94),Z6786,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1997 7),Z7737,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨(R u71 Z363 71),Z5296,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R Z6896 u104 104),Z1359,Z1359⟩,Z2247,Z3524⟩,⟨⟨Z663,(R (R Z5514 u32 32) u96 96),Z663,Z663⟩,⟨Z1594,(R Z7123 u104 104),Z1594,Z1594⟩,(R u121 Z2535 121),Z3754⟩,⟨⟨Z895,Z5665,Z895,Z895⟩,⟨Z1818,Z7523,Z1818,Z1818⟩,Z2825,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4981 u32 32) u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),(R Z6813 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),Z7765,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3321⟩,⟨⟨(R u65 Z430 65),(R (R Z5348 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z6938,Z1389,Z1389⟩,Z2279,Z3610⟩,⟨⟨(R u7 Z707 7),(R (R Z5596 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z7244,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2589 116),Z3803⟩,⟨⟨(R Z943 u3 3),Z5739,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u116 Z1852 116),(R (R Z7558 u104 104) u111 111),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2865,(R (R (R (R Z4827 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z292,Z5034,Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z6843 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7845 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R Z492 u76 76),Z5407,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6993,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3661⟩,⟨⟨Z758,(R (R Z5615 u32 32) u96 96),Z758,Z758⟩,⟨Z1738,Z7349,Z1738,Z1738⟩,(R u116 Z2648 116),Z3862⟩,⟨⟨(R u20 Z987 20),Z5817,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1902,(R Z7594 u111 111),Z1902,Z1902⟩,(R u121 Z2957 121),(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4881 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z6733,Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),Z7696,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5240 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1319 94),Z6884,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2230,Z3456⟩,⟨⟨Z638,Z5479,Z638,Z638⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7077 u104 104),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2472,Z3722⟩,⟨⟨(R u65 Z849 65),(R (R Z5638 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u3 3),Z7502,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R (R Z4771 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4927,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),Z6795,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,Z7744,Z2041,Z2041⟩,Z3255⟩,⟨⟨(R Z386 u104 104),Z5317,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1372,Z6918,Z1372,Z1372⟩,Z2254,Z3564⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5519 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u96 96),(R Z7132 u104 104),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2544 121),Z3775⟩,⟨⟨Z909,Z5678,Z909,Z909⟩,⟨Z1823,Z7527,Z1823,Z1823⟩,(R Z2849 u56 56),(R (R (R (R Z4800 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z4985 u32 32) u96 96),Z247,Z247⟩,⟨(R u71 Z1167 71),Z6819,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z7777 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339⟩,⟨⟨Z459,Z5353,Z459,Z459⟩,⟨Z1393,Z6949,Z1393,Z1393⟩,Z2289,Z3632⟩,⟨⟨(R u7 Z716 7),(R (R Z5601 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z7267 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3818⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5754,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1859,Z7572,Z1859,Z1859⟩,Z2877,(R (R (R (R Z4831 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5038,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1268 121),Z6848,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2177,Z3390⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5432 u32 32) u96 96),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7017 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2404,Z3677⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5619 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1746,Z7358,Z1746,Z1746⟩,Z2655,Z3875⟩,⟨⟨Z1030,Z5843,Z1030,Z1030⟩,⟨(R Z1919 u69 69),(R Z7600 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4885 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6743 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z7713 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5245 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z6888,Z1328,Z1328⟩,(R Z2238 u111 111),Z3471⟩,⟨⟨(R Z647 u69 69),Z5489,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u94 Z1547 94) u96 96),Z7086,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),Z3729⟩,⟨⟨(R u65 Z856 65),(R (R Z5643 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,(R Z7507 u104 104),Z1796,Z1796⟩,Z2758,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4939 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z6801 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R Z7749 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5340 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z6924,Z1378,Z1378⟩,(R Z2267 u12 12),Z3570⟩,⟨⟨(R u94 Z684 94),Z5570,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1604 u96 96),(R Z7147 u104 104),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2551 121),Z3782⟩,⟨⟨(R Z913 u84 84),Z5692,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z7539,Z1831,Z1831⟩,(R u120 Z2853 120),(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4990 u32 32) u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1174 71),Z6833,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z7788 u104 104) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨Z484,Z5373,Z484,Z484⟩,⟨(R u20 Z1403 20),Z6955,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R Z2293 u76 76),Z3642⟩,⟨⟨(R u7 Z723 7),(R (R Z5606 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z7297,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2637 u52 52),Z3830⟩,⟨⟨(R u20 Z972 20),Z5781,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1871,Z7584,Z1871,Z1871⟩,(R u57 Z2940 57),(R (R (R (R Z4836 u12 12) u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5053,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z6853 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2187 u110 110) u122 122),Z3422⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5437 u32 32) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u94 Z1475 94),Z7058,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2412,Z3691⟩,⟨⟨(R Z806 u76 76),(R (R Z5624 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1753,(R Z7408 u111 111),Z1753,Z1753⟩,Z2659,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R Z1049 u5 5),Z5855,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R Z1923 u69 69),Z7608,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z3021 57),(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27163 ok27163)
