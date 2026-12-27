import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s23599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136351522422836) (lf 90117) (lf 90117)) (node (lf 15570698406) (lf 1044946171204288520) (lf 15570698406) (lf 15570698406)) (lf 121509793800333) (lf 7986798679)) (node (node (lf 112711552868493) (lf 1035913683047874588) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 6789149498030877360148) (lf 3691421747) (lf 3691421747)) (lf 9003002017000365523092) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1008926169741606984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 891813885987192868) (lf 105015911276715) (lf 105015911276715)) (lf 15504023779) (lf 3244369)) (node (node (lf 8117414157133615890572) (lf 1044917583901540360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1026932878448541828) (lf 16712016103) (lf 1116987274916986924))) (node (node (node (lf 1204363) (lf 14362001472) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7674512144379207122956) (lf 1417261) (lf 1417261)) (lf 7449731143) (lf 1941725)) (node (node (lf 81605370723245044590002182) (lf 1116987273641459756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 8560226080294565445652) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16711950549) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 1117010363386036310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 7674728331454972461094) (lf 35738356244535) (lf 35738356244535)) (lf 130307766132933) (lf 3342687)) (node (node (lf 12819095707) (lf 1044923081459761160) (lf 12819095707) (lf 12819095707)) (lf 1035941177349128326) (lf 129207851638955) (lf 1026932874555457612))) (node (node (node (lf 13221666949) (lf 125358016593996) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025420) (lf 7231844329804901122060) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 101553901350691461298454544) (lf 3162371)) (node (node (lf 1187857) (lf 102262098100282) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 882787996645490710) (lf 105015777091735) (lf 105015777091735)) (lf 15101305051) (lf 3473717)) (node (node (lf 120407194837147) (lf 1103509465343000646) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 7674674293757002055728) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643271) (lf 3260783)) (node (node (lf 1335331) (lf 792726996127137800) (lf 1335331) (lf 1335331)) (lf 1663051) (lf 13503521126143666995246) (lf 98966515908636))) (node (node (node (lf 221195) (lf 14630649946) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 7231952416195958210572) (lf 11745452199) (lf 11745452199)) (lf 14295916691) (lf 3260685)) (node (node (lf 14027202705) (lf 1008923970718318656) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023605) (lf 7231952427191074488352) (lf 66524816023605) (lf 66524816023605)) (lf 12913153249393756454942) (lf 3211591)) (node (node (lf 1279039888305635348) (lf 720657306387382280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 7674737351848366751806) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 1044936275599491080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535388921925) (lf 1666396739890462770) (lf 11543248940)))) (node (node (node (node (lf 155659) (lf 117659958689846) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 5534689831825006821388) (lf 1400875) (lf 1400875)) (lf 8707854109071898132620) (lf 16712130775)) (node (node (lf 7527046280383705464964) (lf 1026906484464451612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 7674611227969055965204) (lf 12550840499) (lf 12550840499)) (lf 52232641372183) (lf 3277083)) (node (node (lf 99516339626131) (lf 1117018059967332424) (lf 99516339626131) (lf 99516339626131)) (node (lf 855787295844221082) (lf 6789167522324991524902) (lf 855787295844221082) (lf 855787295844221082)) (lf 15772475619) (lf 3473749)) (node (node (lf 4228128799) (lf 765696601867108360) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 61030076604459) (lf 1116991672963498036))) (node (node (node (lf 1597587) (lf 15435874368) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 675616912335618060) (lf 26941055082509) (lf 26941055082509)) (lf 16040730831) (lf 16577847487)) (node (node (lf 1433745) (lf 98963563216948) (lf 1433745) (lf 1433745)) (node (lf 9002857885867424759956) (lf 792716001010810902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16644833494) (lf 3309863)) (node (node (lf 118209782210711) (lf 1035951067114553440) (lf 118209782210711) (lf 118209782210711)) (node (lf 96111964126363120197550110) (lf 1044926379995152422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1099008066820260036) (lf 3457381)) (node (node (lf 53330676293661) (lf 104457765683208) (lf 53330676293661) (lf 53330676293661)) (lf 44535120453701) (lf 1062978719843958954) (lf 1117012563684425818))) (node (node (node (lf 319495) (lf 119860995244116) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 936825693676011532) (lf 4228259887) (lf 4228259887)) (lf 1008921229322190992) (lf 3252619)) (node (node (lf 5435957261) (lf 1116994970223247418) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 8560199059796312801302) (lf 105015642742935) (lf 105015642742935)) (lf 15101305045) (lf 3277113)) (node (node (lf 120409073901723) (lf 720652908340805640) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 7674737344151785357360) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 3408241)) (node (node (lf 11476983971) (lf 891806189405683720) (lf 11476983971) (lf 11476983971)) (lf 99740291233317385855918090) (lf 16040943847) (lf 112160655638556))) (node (node (node (lf 1269899) (lf 15301738596) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8559964871516177481748) (lf 16040452263) (lf 16040452263)) (lf 14698569923) (lf 3211535)) (node (node (lf 1812111379) (lf 1035947767908483136) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 7674728328156437577760) (lf 136901614297269) (lf 136901614297269)) (lf 6510338129) (lf 3342663)) (node (node (lf 103914654638235) (lf 891794094777597960) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505183301) (lf 8560199085085080240196) (lf 55530505183301) (lf 55530505183301)) (lf 57731273498697) (lf 1105984)) (node (node (lf 12282290339) (lf 936853181466918920) (lf 12282290339) (lf 12282290339)) (lf 1495239061920104516) (lf 2007219) (lf 125355869110316)))) (node (node (node (node (lf 548883) (lf 136351656640566) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 6124985642184786214924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436465227) (lf 2023607)) (node (node (lf 385041) (lf 1116978477548830748) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 7453367392674450538516) (lf 12282388643) (lf 12282388643)) (lf 16577650887) (lf 3440925)) (node (node (lf 117110136283269) (lf 1117004865827897420) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107381) (lf 7305739406784581795878) (lf 12685107381) (lf 12685107381)) (lf 8634112179769926238370) (lf 3359067)) (node (node (lf 6375596059) (lf 909811792090447880) (lf 6375596059) (lf 6375596059)) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 126450682822667))) (node (node (node (lf 872488965) (lf 14227767368) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 8559964867118130970636) (lf 130303739125901) (lf 130303739125901)) (lf 1712209) (lf 1949886)) (node (node (lf 1695883) (lf 1053942375476887606) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 7305703369191469744150) (lf 1499191) (lf 1499191)) (lf 1558297154224275482) (lf 3309867)) (node (node (lf 963870386419851398) (lf 1117018059967430756) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732417495893667069982) (lf 7305739408983605051434) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029942616103) (lf 3228009)) (node (node (lf 123705863954589) (lf 114354578292744) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453641) (lf 15906726061) (lf 125353654616164))) (node (node (node (lf 1630343) (lf 14227996756) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 7231889365801174908940) (lf 7449468971) (lf 7449468971)) (lf 123159329734800) (lf 3211529)) (node (node (lf 3288604689) (lf 136347495497792) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 765696601867190298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832803997) (lf 3162431)) (node (node (lf 8043618172539944263818) (lf 828739301008310280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 7674737348549831868472) (lf 13356277955) (lf 13356277955)) (lf 131407143526567) (lf 3473779)) (node (node (lf 15235113123) (lf 828759092217905160) (lf 15235113123) (lf 15235113123)) (lf 129206375243971) (lf 16040911023) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 16643981424) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 720657306655916052) (lf 62126769446957) (lf 62126769446957)) (lf 186922681647172) (lf 3326223)) (node (node (lf 10403094675) (lf 1035951066443415616) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8560226086891635212320) (lf 1531963) (lf 1531963)) (lf 15101304993) (lf 3162443)) (node (node (lf 103914654638221) (lf 82465788182536) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289283) (lf 8781695121958818873412) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642341) (lf 14228217940)) (node (node (lf 15503646887) (lf 107758448312328) (lf 15503646887) (lf 15503646887)) (lf 130306155323595) (lf 1859795) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 136351925076026) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 7010429357724455305228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5302214727) (lf 2039929)) (node (node (lf 385031) (lf 954857684640202796) (lf 385031) (lf 385031)) (node (lf 6863008549520194945170) (lf 7674737328758622568468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1108003719927611542) (lf 3244321)) (node (node (lf 954862087049461892) (lf 1117009263874408532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058205) (lf 8560118003799113007142) (lf 12685058205) (lf 12685058205)) (lf 1603336999258325028) (lf 3211615)) (node (node (lf 10805829787) (lf 882793492458504200) (lf 10805829787) (lf 10805829787)) (lf 127007486173379) (lf 130307900137643) (lf 125353654517832))) (node (node (node (lf 2483134469) (lf 917576) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877965025450) (lf 7231817308207136849932) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 62128917192781) (lf 991297)) (node (node (lf 1433759) (lf 1053942375879884854) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 8560117995003019984918) (lf 34638307581975) (lf 34638307581975)) (lf 120960977617050) (lf 3244337)) (node (node (lf 50031738740763) (lf 1103463281961631756) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 7453376411968333201450) (lf 12819292319) (lf 12819292319)) (lf 65427854647335) (lf 3441003)) (node (node (lf 123156108132508) (lf 891803990382395400) (lf 123156108132508) (lf 123156108132508)) (lf 57729259970569) (lf 1067481769849749676) (lf 1117019160754192486))) (node (node (node (lf 1188989884648439812) (lf 14362214486) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702699) (lf 8560054939110678544396) (lf 11879702699) (lf 11879702699)) (lf 6107619411) (lf 3326217)) (node (node (lf 11879456909) (lf 1008922871206674496) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 828747000140202010) (lf 1515577) (lf 1515577)) (lf 53332690001951) (lf 3547567)) (node (node (lf 18143888236565) (lf 909804095508938760) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 936849883871707192) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3449251)) (node (node (lf 10773348923200854310916) (lf 882806686598234120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8634004080183119200394) (lf 62129856716849) (lf 10469900316))) (node (node (node (lf 81000834017453136196747268) (lf 981870486714056732) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702701) (lf 7674566191972782178324) (lf 11879702701) (lf 11879702701)) (lf 14295916693) (lf 3211543)) (node (node (lf 12013723795) (lf 1117018059967332416) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1044928579017981988) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859683) (lf 3342667)) (node (node (lf 8117288054694580748428) (lf 882787994900283400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840311429) (lf 8560226107782356140102) (lf 125907840311429) (lf 125907840311429)) (lf 13282196222757368004680) (lf 85771236016156)) (node (node (lf 15637880999) (lf 108857959956488) (lf 15637880999) (lf 15637880999)) (lf 121510062301381) (lf 2040053) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 12214337590) (lf 155653) (lf 155653)) (node (lf 15570763942) (lf 114355518177288) (lf 15570763942) (lf 15570763942)) (lf 8707854109071898132676) (lf 7986798647)) (node (node (lf 112711552966797) (lf 9150539909450900865052) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 8560036929110215540756) (lf 3959857203) (lf 3959857203)) (lf 1761367) (lf 3162395)) (node (node (lf 1220629) (lf 123152819290184) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 891820483057057828) (lf 105015911276699) (lf 105015911276699)) (lf 15772459235) (lf 3342673)) (node (node (lf 1302559) (lf 720660604922314760) (lf 1302559) (lf 1302559)) (lf 1026937276495052932) (lf 16712016101) (lf 98965375221812))) (node (node (node (lf 1335435) (lf 14630469696) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 666609716973174796) (lf 26941055131685) (lf 26941055131685)) (lf 7449862223) (lf 1941693)) (node (node (lf 1187979) (lf 9150539918246993887276) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 1044916484390502420) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 136354475983060) (lf 3211559)) (node (node (lf 10256777044239291965446) (lf 8412724223781565628506) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244511) (lf 7674737338654227218470) (lf 35738356244511) (lf 35738356244511)) (lf 9003074085041039229124) (lf 3514795)) (node (node (lf 12819095703) (lf 93461307228168) (lf 12819095703) (lf 12819095703)) (lf 1035945575395639430) (lf 1071986469458690250) (lf 112159515082828))) (node (node (node (lf 107762072780933) (lf 13691125836) (lf 107762072780933) (lf 107762072780933)) (node (lf 1433647) (lf 7305631306099873546252) (lf 1433647) (lf 1433647)) (lf 123709085573325) (lf 3187075)) (node (node (lf 1140957193) (lf 1116994970222854202) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 7674737329858134196246) (lf 101717107859607) (lf 101717107859607)) (lf 14832853205) (lf 3506485)) (node (node (lf 102814874558611) (lf 666609712007053320) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953509409) (lf 828759094768107568) (lf 35737953509409) (lf 35737953509409)) (lf 128108608643239) (lf 3285391)) (node (node (lf 2617548835) (lf 828755793682972680) (lf 2617548835) (lf 2617548835)) (lf 58829979623499) (lf 13503521126143666798638) (lf 100066027552796))) (node (node (node (lf 352267) (lf 136354072559706) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7305739392490930634764) (lf 12819226795) (lf 12819226795)) (lf 14698602707) (lf 3293453)) (node (node (lf 936845490254913676) (lf 117655261069376) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1405158271937331252) (lf 7305739403486046912544) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 12913153249393488019486) (lf 3227975)) (node (node (lf 1279038238836817932) (lf 792714901499052040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 7674737355146901635140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1908841) (lf 10470121500)) (node (node (lf 10847144912192639614982) (lf 882809985133166600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 44535388921869) (lf 2023669) (lf 11543314476)))) (node (node (node (node (lf 286731) (lf 125356540198966) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 5682263784414951669772) (lf 58827831877675) (lf 58827831877675)) (lf 8707854107422429315212) (lf 16712130743)) (node (node (lf 7527046286980976582794) (lf 9150611967044938924060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 7231952420594004721684) (lf 12148170915) (lf 12148170915)) (lf 12618104422856248672326) (lf 3293467)) (node (node (lf 117110136283283) (lf 126451354222664) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844155546) (lf 6789194543922755797030) (lf 855787295844155546) (lf 855787295844155546)) (lf 15504007331) (lf 3490133)) (node (node (lf 6375612447) (lf 855768595756695560) (lf 6375612447) (lf 6375612447)) (lf 47834058006599) (lf 58830516477995) (lf 1116992772475125814))) (node (node (node (lf 1597603) (lf 917568) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458404) (lf 6272568601973985820684) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 13893198023) (lf 2015470)) (node (node (lf 1695889) (lf 1116991671687970868) (lf 1695889) (lf 1695889)) (node (lf 1098979476296319124) (lf 6789149499130388987926) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16644833492) (lf 3326247)) (node (node (lf 819742003734659206) (lf 1117015860944175200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935570990) (lf 6789194546121779052586) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1099008067021611204) (lf 3506533)) (node (node (lf 10625612834976808796176) (lf 107756703219720) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 57729259987013) (lf 1071985919098699946) (lf 123154631360608))) (node (node (node (lf 581639) (lf 125358553464916) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1044912086343516172) (lf 7449485359) (lf 7449485359)) (lf 114912791199888) (lf 3318163)) (node (node (lf 2214731785) (lf 119852807815232) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 7231844337501482516506) (lf 135802505322663) (lf 135802505322663)) (lf 15101305037) (lf 3359035)) (node (node (lf 120409073868947) (lf 76968229961736) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8560145035292481929272) (lf 4765294659) (lf 4765294659)) (lf 135805324288199) (lf 3441009)) (node (node (lf 12013854883) (lf 909820588183601160) (lf 12013854883) (lf 12013854883)) (lf 99740291233317385788735498) (lf 16040943823) (lf 116558702215196))) (node (node (node (lf 1400971) (lf 136354743648356) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 7231817312605183361044) (lf 16040583343) (lf 16040583343)) (lf 14698569875) (lf 3244303)) (node (node (lf 1812127763) (lf 119854284357696) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 8560172043696106668064) (lf 16711622839) (lf 16711622839)) (lf 53332689952801) (lf 3408201)) (node (node (lf 86322065875085) (lf 909808493555515400) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 936856480941473860) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642343) (lf 524299)) (node (node (lf 15503515811) (lf 891820483057057800) (lf 15503515811) (lf 15503515811)) (lf 1495237412451287052) (lf 2023651) (lf 128654404042796)))) (node (node (node (node (lf 548899) (lf 12482773050) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 6272559594774731063308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5436465223) (lf 16577781975)) (node (node (lf 647185) (lf 9150395803058917769260) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7674728321559367811092) (lf 12282388627) (lf 12282388627)) (lf 14430036119) (lf 3522845)) (node (node (lf 810733704834072708) (lf 8265123246295321624660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107373) (lf 7453313359374526644262) (lf 12685107373) (lf 12685107373)) (lf 1876069) (lf 3473755)) (node (node (lf 4228112407) (lf 1044919782924828680) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 131407546245347) (lf 9329049664))) (node (node (node (lf 1409359877) (lf 15033172040) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 693631310845132812) (lf 103915728511117) (lf 103915728511117)) (lf 62128917192783) (lf 16510730430)) (node (node (lf 1302663) (lf 100063074844726) (lf 1302663) (lf 1302663)) (node (lf 34638441930791) (lf 7305739397988488773654) (lf 34638441930791) (lf 34638441930791)) (lf 1558295504352788506) (lf 3375405)) (node (node (lf 7896026205551422750854) (lf 1117019159479058534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 7305793452179133595690) (lf 12819325111) (lf 12819325111)) (lf 57731273252903) (lf 3309929)) (node (node (lf 123705863938193) (lf 6308528136) (lf 123705863938193) (lf 123705863938193)) (lf 57729259986953) (lf 15906676941) (lf 1117018061242564708))) (node (node (node (lf 1188959098322862084) (lf 136353669906516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243495) (lf 7305676342096147333132) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3227913)) (node (node (lf 5436088337) (lf 1117004865827602496) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 792718200034066458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738461) (lf 3244351)) (node (node (lf 8043618171440365453450) (lf 855760899175186440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 891813887597920312) (lf 13624713411) (lf 13624713411)) (lf 127008828350631) (lf 3506547)) (node (node (lf 1017911383730471075) (lf 882802288551657480) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 129207314784459) (lf 1076488969238724782) (lf 125354795368476))) (node (node (node (lf 80999653353768227677749252) (lf 9150359765465805717532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 6125039689778361270292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 186922681647124) (lf 3522835)) (node (node (lf 12013707411) (lf 123152819290176) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 828753594659684388) (lf 34638576115755) (lf 34638576115755)) (lf 123709890896033) (lf 3195211)) (node (node (lf 103914386137229) (lf 747680004065902600) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 7674755370644922777670) (lf 125907840311491) (lf 125907840311491)) (lf 62129454227529) (lf 1106032)) (node (node (lf 8486322024707295297670) (lf 1044942872669356040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724082829) (lf 1859763) (lf 12080119860)))) (node (node (node (node (lf 1335429) (lf 589888) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 7231790286609372577804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6375989323) (lf 16712016057)) (node (node (lf 385055) (lf 981879282807078956) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 8560181044298291658772) (lf 1482805) (lf 1482805)) (lf 15101255893) (lf 3277089)) (node (node (lf 7822230220957683957892) (lf 8412697199984778100822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 8781478932684030279718) (lf 12684992669) (lf 12684992669)) (lf 1603338648727093284) (lf 3244383)) (node (node (lf 10805829783) (lf 891800691847462920) (lf 10805829783) (lf 10805829783)) (lf 127008023044291) (lf 131407411962059) (lf 126453166161992))) (node (node (node (lf 4630618117) (lf 16643981384) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 7305604284502109274124) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 62128917192777) (lf 925793)) (node (node (lf 1695903) (lf 1116992771199991862) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 8560145016600784257046) (lf 105015777091763) (lf 105015777091763)) (lf 120960977551514) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 1103483073708097556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 7674737340853250474026) (lf 860289795624386718) (lf 860289795624386718)) (lf 108203214782563847118798918) (lf 3457387)) (node (node (lf 1008894837821505680) (lf 909818389160312840) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 57729796874249) (lf 1957999) (lf 1117021359777448042))) (node (node (node (lf 1188989885118226438) (lf 136353804124246) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879702695) (lf 6789194529629104635916) (lf 11879702695) (lf 11879702695)) (lf 14430150867) (lf 3178765)) (node (node (lf 14026940557) (lf 116555749425216) (lf 14026940557) (lf 14026940557)) (node (lf 35737953558581) (lf 8560172040397571784730) (lf 35737953558581) (lf 35737953558581)) (lf 52232909938767) (lf 3195205)) (node (node (lf 18143888236557) (lf 936825693675814920) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8560226100085774745656) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3187075)) (node (node (lf 1368103) (lf 891813885987192840) (lf 1368103) (lf 1368103)) (lf 8634058124478226456714) (lf 7584161873) (lf 136349911810076))) (node (node (node (lf 112709673787525) (lf 1008892084880932892) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 8560009907512451268628) (lf 11879686289) (lf 11879686289)) (lf 117112149942421) (lf 3227927)) (node (node (lf 14161207443) (lf 126451354222656) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 936845484885409828) (lf 105016045559987) (lf 105016045559987)) (lf 6913040483) (lf 3391821)) (node (node (lf 8117414157133615939732) (lf 891795194289242120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182341) (lf 1044943972181196870) (lf 125908377182341) (lf 125908377182341)) (lf 13282196226605860044872) (lf 1116978478823964700)) (node (node (lf 15637881009) (lf 1044943972181000200) (lf 15637881009) (lf 15637881009)) (lf 130306155323589) (lf 2007269) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 112162400469046) (lf 286725) (lf 286725)) (node (lf 127555698294950) (lf 1044949469739221000) (lf 127555698294950) (lf 127555698294950)) (lf 8117504253868195217548) (lf 2040055)) (node (node (lf 6346382602072256233604) (lf 9150566931048665137180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 6494019607249497178132) (lf 3959873587) (lf 3959873587)) (lf 52232641470535) (lf 3195163)) (node (node (lf 46732801187861) (lf 1035953265466703944) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 936856480001851428) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3375445)) (node (node (lf 2214846491) (lf 84664811470856) (lf 2214846491) (lf 2214846491)) (lf 8412670172895966150788) (lf 136355080093924) (lf 1026919680415924276))) (node (node (node (lf 1597579) (lf 15033172032) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 8559955859918876213260) (lf 26941055131661) (lf 26941055131661)) (lf 14027448523) (lf 1810621)) (node (node (lf 1187975) (lf 1116987273641852972) (lf 1187975) (lf 1187975)) (node (lf 103915996995733) (lf 6789095455934860443670) (lf 103915996995733) (lf 103915996995733)) (lf 15034138836) (lf 3227943)) (node (node (lf 84023517546408279781031942) (lf 1117012562409291866) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 8560181054193896308774) (lf 35738356211759) (lf 35738356211759)) (lf 1099008067021611234) (lf 3391845)) (node (node (lf 1318945) (lf 96760244764680) (lf 1318945) (lf 1318945)) (lf 1035945575865442438) (lf 1071986469458690218) (lf 1117004867103031372))) (node (node (node (lf 73735) (lf 136353133035596) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7453205258689818394636) (lf 3288719403) (lf 3288719403)) (lf 123709085556881) (lf 3195139)) (node (node (lf 2214731789) (lf 8265123232001670463546) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 891795195900248086) (lf 105015642841255) (lf 105015642841255)) (lf 14832853197) (lf 3522869)) (node (node (lf 120407060603027) (lf 675616911396012040) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543137) (lf 7305793455477668479024) (lf 4362543137) (lf 4362543137)) (lf 135805726957799) (lf 3309935)) (node (node (lf 2885984291) (lf 855777391849848840) (lf 2885984291) (lf 2885984291)) (lf 99739700883462732043010058) (lf 13503521126143398363182) (lf 10469507100))) (node (node (node (lf 614411) (lf 15033303136) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 7674674273965792755724) (lf 16040452267) (lf 16040452267)) (lf 14430134467) (lf 3326221)) (node (node (lf 1204243) (lf 1008926169741606976) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695606) (lf 828750298675085344) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 12913148743045081579550) (lf 3260743)) (node (node (lf 88521223397525) (lf 828743699054886920) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 891820484667686980) (lf 1613893) (lf 1613893)) (lf 62129454243941) (lf 11543863340)) (node (node (lf 10847144912193109417990) (lf 891817184522125320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 42336231399437) (lf 2007267) (lf 112161729380396)))) (node (node (node (node (lf 548875) (lf 126456051843126) (lf 548875) (lf 548875)) (node (lf 58827831861283) (lf 5903624713299868942348) (lf 58827831861283) (lf 58827831861283)) (lf 8707854109071898083468) (lf 2023655)) (node (node (lf 7527046286980775231620) (lf 1035913683719208988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 7305739396888977145876) (lf 12148170899) (lf 12148170899)) (lf 14430134471) (lf 3326235)) (node (node (lf 99516339626117) (lf 1117019159478976584) (lf 99516339626117) (lf 99516339626117)) (node (lf 846779546229620890) (lf 7010591501604692099110) (lf 846779546229620890) (lf 846779546229620890)) (lf 15772442819) (lf 3539285)) (node (node (lf 2080595991) (lf 882790193923571720) (lf 2080595991) (lf 2080595991)) (lf 56630687899719) (lf 1630363545429098570) (lf 1116994971498381370))) (node (node (node (lf 7158066364012550996100) (lf 16643981376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 6493929530858903093260) (lf 103915728511147) (lf 103915728511147)) (lf 16040714443) (lf 16510730430)) (node (node (lf 1302667) (lf 8265123228703135580212) (lf 1302667) (lf 1302667)) (node (lf 1098981675319574676) (lf 8560036930209727168534) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1794139) (lf 3162411)) (node (node (lf 963857191810515078) (lf 1035953266137808996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732417495893935570974) (lf 8560081977201117233194) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1892455) (lf 3408231)) (node (node (lf 10625756950164884652048) (lf 108856349065224) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 40136939708425) (lf 15906726117) (lf 1117015862219309152))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 6789149493632830849036) (lf 3154468903) (lf 3154468903)) (lf 1008921229322190992) (lf 3326211)) (node (node (lf 3288473609) (lf 123151745351744) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 7305631313796454940698) (lf 135802505322647) (lf 135802505322647)) (lf 15101304989) (lf 3440955)) (node (node (lf 6862900449933387776138) (lf 765688905285599240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 7305793459875714990136) (lf 5033730115) (lf 5033730115)) (lf 128108608413863) (lf 3482023)) (node (node (lf 15235080355) (lf 936842186350477320) (lf 15235080355) (lf 15235080355)) (lf 120410416455883) (lf 16040943791) (lf 117658213859356))) (node (node (node (lf 1663115) (lf 15435956326) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 7305604288900155785236) (lf 1450033) (lf 1450033)) (lf 8043744303020015894674) (lf 3260687)) (node (node (lf 82814444134824463330082835) (lf 1117012562409111616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622837) (lf 7674737335355692335136) (lf 16711622837) (lf 16711622837)) (lf 6510338081) (lf 3424585)) (node (node (lf 103914386186389) (lf 936830091722391560) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 8560226106682844512324) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243913) (lf 1138752)) (node (node (lf 12282355879) (lf 909834881834975240) (lf 12282355879) (lf 12282355879)) (lf 114912724082885) (lf 2023635) (lf 11543642156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456320278586) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 6493920523659648335884) (lf 129205167038635) (lf 129205167038635)) (lf 6376005711) (lf 16577781943)) (node (node (lf 253963) (lf 9150422824656682041388) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 882786897133862932) (lf 12550824099) (lf 12550824099)) (lf 16577650839) (lf 3178785)) (node (node (lf 954848892909928580) (lf 1008922872280514644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 7674674288259443916838) (lf 12685107357) (lf 12685107357)) (lf 57731139018789) (lf 3490139)) (node (node (lf 6375596055) (lf 792721498568917000) (lf 6375596055) (lf 6375596055)) (lf 98531217821735768226848774) (lf 131407546245323) (lf 136348770959424))) (node (node (node (lf 2483101701) (lf 15301640264) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 6272586616372495335436) (lf 130304007577741) (lf 130304007577741)) (lf 53331750395977) (lf 991345)) (node (node (lf 1433735) (lf 9150548930943806783542) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 7453313350578433622038) (lf 34638441930775) (lf 34638441930775)) (lf 120410684874907) (lf 3178801)) (node (node (lf 1269787) (lf 1117021358502314090) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 7674728333653995716650) (lf 12819325087) (lf 12819325087)) (lf 56631493189671) (lf 3359083)) (node (node (lf 88521290514576) (lf 828753594659684360) (lf 88521290514576) (lf 88521290514576)) (lf 57729796874309) (lf 15906676909) (lf 126451354222603))) (node (node (node (lf 9740205138888510980100) (lf 119861129461846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 7453250294686092181516) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 3260681)) (node (node (lf 5436219409) (lf 963886874261880896) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 6789149501329412243482) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8265136760400524181660) (lf 3309887)) (node (node (lf 8043618172539877081226) (lf 882782497342062600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 8560181064089500958776) (lf 14161584323) (lf 14161584323)) (lf 135805726941383) (lf 3539315)) (node (node (lf 55528894341157) (lf 891809487940616200) (lf 55528894341157) (lf 55528894341157)) (lf 129207314768067) (lf 62129856913489) (lf 126454307012636))) (node (node (node (lf 81000833945388945089052676) (lf 9150395794262824747036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 7231844334202947633172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1531270608053633044) (lf 3195157)) (node (node (lf 14161191059) (lf 1117015860944044096) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 828755793682972708) (lf 34638576050203) (lf 34638576050203)) (lf 15101206689) (lf 3244363)) (node (node (lf 121506572181645) (lf 765694402843820040) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 909835982688829510) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738633) (lf 917515)) (node (node (lf 12416589991) (lf 909835981346619400) (lf 12416589991) (lf 12416589991)) (lf 130305886871749) (lf 1728691) (lf 12080185396)))) (node (node (node (node (lf 1597573) (lf 13690830912) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 7305577262904345001996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7449731147) (lf 1121531563521933496)) (node (node (lf 647199) (lf 1026915279751872556) (lf 647199) (lf 647199)) (node (lf 31339638579237) (lf 7674755343157132083220) (lf 31339638579237) (lf 31339638579237)) (lf 16711868629) (lf 3195173)) (node (node (lf 954862087519248516) (lf 981902374027870294) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 851282596235411612) (lf 8560145025396877279270) (lf 851282596235411612) (lf 851282596235411612)) (lf 128108474425541) (lf 3277151)) (node (node (lf 12819112095) (lf 909815090625380360) (lf 12819112095) (lf 12819112095)) (lf 127008023109831) (lf 131407411962027) (lf 9329049672))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 7674539165976971395084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 101553310987325458780586000) (lf 925761)) (node (node (lf 1695919) (lf 981886979388473402) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 7305793441184017317910) (lf 101717107957911) (lf 101717107957911)) (lf 990912328639266970) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 1103483074916057126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356228145) (lf 7231952435987167510576) (lf 35738356228145) (lf 35738356228145)) (lf 108203214782563847118798886) (lf 3162479)) (node (node (lf 123156108132496) (lf 936839987327189000) (lf 123156108132496) (lf 123156108132496)) (lf 12101532530700077023300) (lf 62129856929895) (lf 136348770959472))) (node (node (node (lf 1138699) (lf 125358956118106) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 7674638245168773726220) (lf 12819243183) (lf 12819243183)) (lf 14698586323) (lf 3195149)) (node (node (lf 11879587985) (lf 1117009263874179136) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 6789149504627947126816) (lf 66524279136309) (lf 66524279136309)) (lf 105784551419033653416149022) (lf 3342661)) (node (node (lf 15944730714125) (lf 1044912086343319560) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 7305793463174249873470) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 56628540203047) (lf 936849882931986440) (lf 56628540203047) (lf 56628540203047)) (lf 8634058124478159274122) (lf 62129454063665) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 85769423683612) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 765693303332306964) (lf 97318457409680) (lf 97318457409680)) (lf 14832803989) (lf 3277079)) (node (node (lf 12013756563) (lf 1117019159478976576) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 1044931877552914468) (lf 105016045559979) (lf 105016045559979)) (lf 7181475939) (lf 3490125)) (node (node (lf 8117414157133615939724) (lf 936831191234035720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276964839618) (lf 936859779476357194) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 136904835916005) (lf 94567328645164)) (node (node (lf 12349472934) (lf 936859778536783880) (lf 12349472934) (lf 12349472934)) (lf 114912724033677) (lf 2007253) (lf 128654940913716))))) (node (node (node (node (node (lf 548869) (lf 116560447045686) (lf 548869) (lf 548869)) (node (lf 15570763952) (lf 127550328913928) (lf 15570763952) (lf 15570763952)) (lf 8707800064226900869260) (lf 16712130791)) (node (node (lf 7526974222789667537028) (lf 8486529180390187106332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 7305676346494193844244) (lf 12282405043) (lf 12282405043)) (lf 65427317907527) (lf 3244315)) (node (node (lf 10182981059645553156100) (lf 125351842578504) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 855787295844221098) (lf 936857579513495588) (lf 855787295844221098) (lf 855787295844221098)) (lf 15369789603) (lf 3424597)) (node (node (lf 2214846487) (lf 747682203089190920) (lf 2214846487) (lf 2214846487)) (lf 1026937276964839556) (lf 1925227) (lf 98965375549492))) (node (node (node (lf 1335443) (lf 15301640256) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8781316788803793485836) (lf 24741897609229) (lf 24741897609229)) (lf 14027448519) (lf 134156258083004)) (node (node (lf 1302673) (lf 981883680853590068) (lf 1302673) (lf 1302673)) (node (lf 1098981675520925874) (lf 765694402843934742) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16644751572) (lf 3260711)) (node (node (lf 118209782145171) (lf 1026943867859796064) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148527) (lf 8560226090190170095654) (lf 34638576148527) (lf 34638576148527)) (lf 1099005867797004484) (lf 3424613)) (node (node (lf 53328528777233) (lf 101158828146696) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489704943750) (lf 1071986469458493610) (lf 1117009265149542484))) (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 7674566187574735667212) (lf 3288719399) (lf 3288719399)) (lf 123159329751244) (lf 3227907)) (node (node (lf 3288473613) (lf 1008908578629353530) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 8560181045397803286550) (lf 105015642841239) (lf 105015642841239)) (lf 14832853149) (lf 3178809)) (node (node (lf 120409073885339) (lf 693631310173929480) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362477601) (lf 7674728336952530599984) (lf 4362477601) (lf 4362477601)) (lf 131407277777095) (lf 3342703)) (node (node (lf 2886000675) (lf 882798990016725000) (lf 2886000675) (lf 2886000675)) (lf 99740291179273090748661770) (lf 13503516619794991923246) (lf 10469572636))) (node (node (node (lf 1155211) (lf 126459138850916) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 7674737324360576057356) (lf 12819226791) (lf 12819226791)) (lf 14430134419) (lf 3162383)) (node (node (lf 1543675923) (lf 1026940568519524416) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7305793446681575456800) (lf 12416639157) (lf 12416639157)) (lf 1843297) (lf 3293511)) (node (node (lf 88521223397517) (lf 882786895388639240) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 8560181070686570725444) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755045) (lf 12080734260)) (node (node (lf 88859811120685952352403462) (lf 909831583300042760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388872717) (lf 2007251) (lf 116559775957036)))) (node (node (node (node (lf 286739) (lf 12214730806) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 666609713080860684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1695823) (lf 2023639)) (node (node (lf 139275) (lf 9150638988642703196188) (lf 139275) (lf 139275)) (node (lf 12550856883) (lf 7305793440084505690132) (lf 12550856883) (lf 12550856883)) (lf 14430134423) (lf 3375389)) (node (node (lf 117110136348821) (lf 136347495825480) (lf 117110136348821) (lf 117110136348821)) (node (lf 855786745484361882) (lf 7231952430489609371686) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442787) (lf 3490135)) (node (node (lf 4228112411) (lf 891797393312530440) (lf 4228112411) (lf 4228112411)) (lf 56630687948871) (lf 1630363545429098538) (lf 9328721984))) (node (node (node (lf 1089541) (lf 13690830920) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 7305586270103599759372) (lf 103915460059277) (lf 103915460059277)) (lf 16040714439) (lf 2015422)) (node (node (lf 1433739) (lf 1008905280094470196) (lf 1433739) (lf 1433739)) (node (lf 1098981675520925844) (lf 6494019608349008805910) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 52232909840411) (lf 3195179)) (node (node (lf 963870385950048390) (lf 9150621013826612281444) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732417495893935505438) (lf 7231952432688632627242) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 61029942616135) (lf 3457383)) (node (node (lf 10625756967207516225552) (lf 111055640756232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 57729796874311) (lf 15906726093) (lf 1035953267949748324))) (node (node (node (lf 1368199) (lf 128657088397396) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 6789167508031340363788) (lf 4228243499) (lf 4228243499)) (lf 123159329751184) (lf 3178761)) (node (node (lf 5435957257) (lf 7516782656) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 7674566195271317061658) (lf 135801968320663) (lf 135801968320663)) (lf 14832804045) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 792710503452475400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 7674728341350577111096) (lf 5033746499) (lf 5033746499)) (lf 131407143526599) (lf 3391859)) (node (node (lf 12013887651) (lf 93464796938248) (lf 12013887651) (lf 12013887651)) (lf 120410282221763) (lf 16040911055) (lf 119857237147676))) (node (node (node (lf 1155085) (lf 136355146301546) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 7674539170375017906196) (lf 62126769446959) (lf 62126769446959)) (lf 1744981) (lf 3293455)) (node (node (lf 10134659219) (lf 1026943867054456896) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 8560181050895361425440) (lf 136351858475188) (lf 136351858475188)) (lf 15101305041) (lf 3457353)) (node (node (lf 88521223348365) (lf 1044916484389896200) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1044942872669569092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755017) (lf 1138760)) (node (node (lf 15503581351) (lf 936856480001851400) (lf 15503581351) (lf 15503581351)) (lf 121510062301387) (lf 2023603) (lf 136350985551916)))) (node (node (node (node (lf 1138821) (lf 12483166266) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 6789068428839538032652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449747535) (lf 16577650871)) (node (node (lf 385035) (lf 918828887084367916) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 8560172037099036901396) (lf 12550824083) (lf 12550824083)) (lf 135804116066455) (lf 3211553)) (node (node (lf 954862087519248530) (lf 1026937270790029396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 828753597209968678) (lf 12685058221) (lf 12685058221)) (lf 1603338648727339076) (lf 3162463)) (node (node (lf 6375858207) (lf 828750296124751880) (lf 6375858207) (lf 6375858207)) (lf 98531217821735768159698950) (lf 131407546245291) (lf 112159514787912))) (node (node (node (lf 4630585349) (lf 15435874376) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123788) (lf 6493947545257412608012) (lf 846773498580123788) (lf 846773498580123788)) (lf 62127843418185) (lf 991329)) (node (node (lf 1695879) (lf 1008906379606097974) (lf 1695879) (lf 1695879)) (node (lf 31339772698647) (lf 828744801116946454) (lf 31339772698647) (lf 31339772698647)) (lf 120960977617098) (lf 3211569)) (node (node (lf 50031738724379) (lf 134705744510984) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8560172049193664806954) (lf 12819292335) (lf 12819292335)) (lf 61029808136231) (lf 3391851)) (node (node (lf 1008894837821505680) (lf 882796790993436680) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 44535120437257) (lf 15906480301) (lf 126453166243942))) (node (node (node (lf 9740205138888510980100) (lf 125358687682646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 7674611223571009454092) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3293449)) (node (node (lf 10805715085) (lf 981901273039798336) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 7305676349792728727578) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690034775) (lf 3350935)) (node (node (lf 1286173) (lf 891789696731021320) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8781541992974418231352) (lf 15235326147) (lf 15235326147)) (lf 135805726941351) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 936845484885409800) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8043708269824413548682) (lf 62129856913457) (lf 128653330300956))) (node (node (node (lf 81000834017446539126980612) (lf 9150422815860589019164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 7305631310497920057364) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 186922681532436) (lf 3162391)) (node (node (lf 10403111059) (lf 125351842578496) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 936842186350477348) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123709823778976) (lf 3260747)) (node (node (lf 6936696433977169445004) (lf 855766396733407240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377247941) (lf 936857580453101638) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642313) (lf 16644137080)) (node (node (lf 15637815463) (lf 936857579513495560) (lf 15637815463) (lf 15637815463)) (lf 112713566560397) (lf 1108019663920054450) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 14227767360) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 7453151215494289850380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6375989319) (lf 2007229)) (node (node (lf 647215) (lf 1053936877918748716) (lf 647215) (lf 647215)) (node (lf 31339638464533) (lf 8560199058696801173524) (lf 31339638464533) (lf 31339638464533)) (lf 16711950551) (lf 3309861)) (node (node (lf 10256632915856606773254) (lf 1008923971792142422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 7305793449980110340134) (lf 1564735) (lf 1564735)) (lf 130307497681093) (lf 3318163)) (node (node (lf 10671579287) (lf 936836688792256520) (lf 10671579287) (lf 10671579287)) (lf 963883583311200390) (lf 131407411765419) (lf 136348770959432))) (node (node (node (lf 13221601413) (lf 123158993305676) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 8559982881516640485388) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 101553901283135817486237712) (lf 794689)) (node (node (lf 7600842271574581133446) (lf 1008908577555349562) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 7674728322658879438870) (lf 105015777091751) (lf 105015777091751)) (lf 120410617757850) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 1103509465208782916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356228129) (lf 7305739412282139934768) (lf 35738356228129) (lf 35738356228129)) (lf 131407277777123) (lf 3244399)) (node (node (lf 123156108116112) (lf 91265773649928) (lf 123156108116112) (lf 123156108116112)) (lf 12101532530700077006856) (lf 62129856929871) (lf 94568469331996))) (node (node (node (lf 106507) (lf 126458467762266) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8560081960708442816524) (lf 16040468655) (lf 16040468655)) (lf 14295916739) (lf 3244301)) (node (node (lf 14027071633) (lf 981902372551442496) (lf 14027071633) (lf 14027071633)) (node (lf 66524816023607) (lf 8560036935707285307424) (lf 66524816023607) (lf 66524816023607)) (lf 12913153249393756520478) (lf 3162439)) (node (node (lf 18143888187405) (lf 693635708220506120) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 7674728344649111994430) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 101161378447368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1679437) (lf 13577312605488242360368) (lf 100067101294636))) (node (node (node (lf 112710479126669) (lf 1116978477548437532) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 792714901499183124) (lf 1466419) (lf 1466419)) (lf 14295802005) (lf 3293463)) (node (node (lf 14161240211) (lf 136347495825472) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 882806686598234148) (lf 105016045559963) (lf 105016045559963)) (lf 7181492323) (lf 3178833)) (node (node (lf 8117414155484147122316) (lf 82469680496648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 954875284410613892) (lf 1044949469739335760) (lf 954875284410613892) (lf 954875284410613892)) (lf 15638257893) (lf 94567329038380)) (node (node (lf 127555698294950) (lf 111056983244808) (lf 127555698294950) (lf 127555698294950)) (lf 130306155323533) (lf 2007221) (lf 12080513076))))))
set_option maxRecDepth 524288 in
private def p23599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2234dc7430d3519163ae86448db71d7436d469d8eba1a722f0c7550bc119ce3a985e08c9b1d442f040ed8ce603b200ac64d0029191e32380148c8b191400a46418c820052029c0cb008a014a63bc2f5031e093c1944c51809231425f0c0eb008e2f82228c06b08a12ef60358bbc972301445c843d780da0f5a046c0670119022603380888a4b17ec29242ab8bfe0aaa156c5ff05591186027846087b301b41ec41f3809e07ca10fc06b043d085e0358216843301ac10c4b8980d62e2210ec06b04390e8602883a0825701340954131809a04c2099c04d0265021e0338086810b019c042408b80ce022a097c04d025d04b6026812c8a4717ec291452b8bf614aa293c5fb0a4d14a62fd8528890317f424042a98bfe0aa2157c5ff055d0a9e2ff82a68c3b17e430e414f80d2053a0a6c0690299054e0348152874701441d143a580a20e921cfc051073d2e9e2ff8ba6974b0d645d24b83809e2e0a60bc26b18191ab6356821080a7305c0294c7583362f560268bd498e714340164c718b5e189a637c5030b5131b62d9862682f301340cd812a82ef05e4312817698d716dc11c4bf3849203441a082728d5f2fcc3574c698b6e100a633c04500a50e9e02883a697a7037c227430b86260c2a36ac71f0da91aa60668bd28d171a2c3544c65856e2f4a5e4c5ed0c5d1be636b86f88d071d6c3414663848e031c5e482250cc5318e02f80c7045200e40394c618c7a06ba605c19b017d2e2e60582128cdb01ac5c541e180920782050c66d0141317e0708427017d31760228be28ccf01443334c5b8dbe193a62cc6850dc1315e1ef844a98ab14ec3a7c74f0e59314e2748440982330440d74c2f869e30ba350c6a1014131461268bc8989f038462646f38eba1bca626c06b04b202fa1edc06d07b5199e249812c80af011405086670eb6193c02b80051795311627484e097db056c3b146e381422fb4090466b8142199c335875b0eae193c3718c4507210f7603683dc9897013c12d80be98930edc21e4c41831e01846204c47808a3116003805698870ae45e94c4181d60ae46014c3f806201da61dc411008a0d3c61d4c3d808a30ee1d883929873033420f8533185530de37f843e986b02ec0538c248ce319c40504c338142199c3ad864f00ad30c60228120985f16241e54c2d8ca61c02615c3b30c9301143244c29844609ca613c66701412f2e5e581e08e9f1d7c3a785e08cc701cc33186a8984b13d42274c21808a30825e2c6530d71016e5e2805a9847011402d4c21806a014a60fc0cb048e2f4a60ec63f0359306e1a08276983313ac2204bd3808a2fd438f86a903be003c0028bd297eb011432b867f17e91a8635081e497af00540508bd70c891ac638f86b08dd31b5c374468b8e3e1a2a334c66901412f6617a80a117b204ea60bcc0503553056329865e841f0bd41074c1380c6083a608cbef0d31199638186d70cc9213e35886638e3e198a3fec7fd109e04143eb466f8cde0282607c28305452ece14182f68d5b1ab45d982729787035c5e14c0d885202fa5fdc28317f5302e0508bd70d5d30263ad86ac980f02843508bc88d4b1d5c3524c058d32194e3ab86529807011c0508bed02492fee15086bd05ed1b2e3b086ca97d71abc5f982748cbb1d7432e4bc7978e09d25f3c75d0d5d1a865f586a48c9701245fd46438d421aa4321864b0c9e1b9c5f34c018cd60282324c0a10cce19ac32186490c9e1b8c5f3cbe700ad2ffe3ab86e297fb1aa438f86e697f7071c0f04bf9869e12241cb4bf781be13d40de467b808e033405086670cd6190c324864f0cf62fd60298003023d2fce3ae86b697e301b421280be97d32fa40504bef8eae19ea5f6c67b17d71d5c3354be98cda2eac08f46bb8c961aea5f3c00707252f0e033816f178519de3ad867697cb011c01a80cb17c7014c5e2c0a1178a193a344c7430d112f3e5e786a097c3063408f4bdf868609ca5eec75b0d411a163ae86848dbf1d6c36f4bdb81422f663428bd78eba19a20a8c06902a12f56077812a8cfb19f43a186a697a7047c0298bd18cee2f3e3ad864e8ceb1d7433a421b80d6086a5e6c64b0d511cde3af873697971aa4050864b0cdd086e131821a9793071c0ef4bc781421ad45e2c75b0ccd2f0e01e808482ab01a40aa46bd8d7a1b2a5e0c1cb039a17da38ac13702c1122e300838d09151af63b086bc88e7115c23947078eb21c1a388c6050c591b3e38a87230d9d1afe3b087108d231a443ac86be977f009c0148510977b098c10b445184c20862223c447015611425ddc45508e12ee600c802906fd2e761ac8b9c976f01b4215835907b92ed6077811297671d6c35a4bb186260c32368c75b0da106de05580bb036d2ebe02883a10c260e7a5d6c6e517571d0c33e4ba9874215062a0854b0bed2e9e1888289054d02de05880b700592e96028842b073d2e8e07a846c9743132c20447178eb61c5a461c0ef022906fe265840c837306fc05381b89143228418988c2973f037413e4b9d80da10ac1eb44f389e6189a5cdc5ff0a552e4e036835317252e662138b9780a20d441d04b95884e113a5c9c3ed084a0f5a5c8c427073d2e3e269831b0c4d2e3626986269717099410d4b898392085a392c75f0e492e1e2658626970b0f0c25944618ab22e0a22fc45f08c200b25c1c1c904c207ca5c0c38d0779) (ReplayFast.packedGroup 6 0x17da6c7c063048a19ba320c049038619026c6c41d069e14dc1cb4d8b8a6e0e526c4c0eb0dc5361e1ec83dd098a1ce26c2c06508361c8a6c1c253032e30026c0c0c701a225226bfc1c303ad35f60d08d7b860a05326bcc0dd1aef067405f4d7589960fd43134d73885e0e926acc4270895242e0ce8d58920f15d42b8890a8ad715ac2b78567120d34a62318d288a3313f428c4d7187c60f8450d48b18c7a22c26b7ca45072135b6217862a9ad7037c06b8a209ad3104c1d88a450729359e1ae862b0a9e0e826b2c5890e1d358e01883e300e9358625783c49abf15640f94d5d833a320209dc18d01d604ea6adc225044e26926acc25d0675355e0358263017d35562d785a49aa7039c0758a0a9aa303f40aa46e3808e1b8a6a7c1c5044e304a6a6c6150bed1abe12282730d5e304a108c245038a088c1084d4b884214bc1c94d498bb209da6a3c19f01ee04ca393c42b0e4d35160d0830504c60cea6a1c3051779350624d837e811308d406c80888e73118c25c411d81e2053208bc11d0032045a226c0db08991c9e1ac83a0870f145c393873886fb0df400e83869a7f036c0444d3d807e0fdc1a9837e9a7717ac2924d398be614a269bc45d090134d630b84988e6b0a1c15546b38e6a1aca699c3770a511af635e8c0e9a631c1c3664d2f8a06168a696c4c507a612da695c4c71a53051c25c4d278a0e00b2692c5070a0a00b2691c45d096d34862f684b69a3f0c4c3134d1d836606c405f47b584d6174a3c8c7b50c7a1e4268dc28305f1346621685d29a2f183c31946e780921b9c5ff8bcd1802002c0f04d1580ca10743914d1380ce035c05f4d118c4618942014d0f898a12f23a7c351073d14f63a7853c9a1b00fc0434d0b8cba1b8252ec0cf0186033452e4d09869e0ecc67c4d07808e12243a88bad0249341612483410651340e01b80cd07720152680c5090b4533fe12483410cde1b541944cfd899a060267dc037075a33e61c98a4598b601524ceccf9133a030c5224cf9819603144ac4cf784be33d621485d299e703dc0bc4cf1833e03dc0a64cef8b6e102a676c2b5023d329e0398ca7035933ae0cf812a99d30d040c4805299cf118c26084b698e703c40cc8165029931be2d68c6e96fb05340a880ff096d1c3e11181c50e1d2dd6327805489e72f0c0b7803d046a08cc0dc8cb30bfa13ca287c50f18e52dce5ba8415083e2dca5bacb7d08262dd22aac54f0aaa17da672c627046a09f2655c1911955338e308862a99c30d741ad85f699bf1ba41c84bd980c6093c5ec4cdd86320a9a5c5c063049e0bd45c54cdb884e0e8266cc11909a205f263fc23518fd2e7e12e8b9e99af0cfc0294cd5838630845e781de99a710bc1d04cd1850e0a9a648c24d1921333e010812a999b18ec3de4ccb809a068c05f4cc984ba09f2663c131198b183c3174cc380620edc1f380551983305403a4cbf84be09f265ec5af0b5132ee2e5862a9973140c2914c8f849a071c0318049191d302e0268c0a993f030c64f4cb7817a112265ac4ad027d32ce08a811d01e60a9a658c5090b5132be1a58390995b120c0964cab883e2ea260bc1a3009a305a654c493025a00a41cf4ca78cba1a5a652cc2f0705328e15b8be0859b0b3416385f6994330140d64c7b98f63142427c227109d327e0188c66993b0ac419d4c9b870616cc5d04c1d983a06aa64cc02b0701325e2fc8626992b12240924c378e4630da647c66f179a1ac46474c938c360802640cc81067532460e38bdd1812323e0ef82130562317a646c6050c55322e62f82129913133c3134c878ca60152642c42f172d320e2ff85f905dd3206135862a98ff0ffc0444c7d8852306a5eac1a317a931ee35386c905c52fae17087fe847710bc05f42378476188c11b470f848a2fac108417182e20212339c70f0ce531e633b8be098bf0bc419d4c498ca6308a620c65318cd30fe06d83fd011130f61a88382987316c411e484f80720714039884f04211ab60318223038a1ab2618cbd118cd30be1ab83550bed309e6338bd117c1307e19d826b1837183c3154bcb9796193a60cc6a518a12fe6249839e97cb2ff41c94bcb8da20cc2356c2450d59198e02f8662975301245e546a180921a823b0c05117511d7e1238c388c87012c321475d830e2f92107c063041d1d6e0678c488eb3105460c47578492306a3aac065185d1d4e1298c408ea3106c5fc474d80a2317a3a3c18718611d160c38c1e8e87104c61e473d80be30fa02cc04500b1015602280548277018409d41df8092077a03bc05f00ed01e602f80788423018c108413d80c204f209fc061027d0e4e025839280e7017c03943c780ca0f1a1c8c04b07210e5e0258396872b012c1ca41e38092078a0f3c04903cd079602481e4824b011c0924121808e0482091c0470245047e023811e878b01941e243c980ca0f2203ac05f00e9084e0318212879701941e546ed8eb21bb2393c7590e4d1bee3af86fa8c8f1d5c32347318eae1cc2391c75b184d19063ad86408de31d6c39e46d98eb61bc2076c6d901d91b1636c86c48d271b64349470f8e461c3a385c7230e151bf639186fc8e771d3439d472f8e9a1cba377c74d0ddd1ca63a687288e6b1d8439a46d78dae1d1a390c6d70e411c0e36b87028dbb1b5c36e471f8e3e1d12399c71f0e651a7e38f869e8e3b1d0c38e46c98e86)) (q (ReplayFast.packedGroup 6 0x3a4e1bb8e9186a60f62747c5610abe3a36217839e9b8317ec2d98dc09d17160430e4e89807a02125b5cb6b16ee0eb4501492f89fe24ba743c50b0bed3a1601e80d9010936962838524861f07ac28581d2851f0a3c1874cd999b236926d3c36b1b4e336666c872a9d07158c6f34e8183e607f273fc489144539f628b8e739ce61caa73dc149066a2f2425c4d278a5614941bc8d269ceb185473a4e79896a17da720c315028e39e26ddc4c7062a39021afc35f1b7539e625c85e70c4d39de21680be9ceb07c42b04e738e1611da738c46b029612e2737c42507b139b61998e6b8c2218ba734c35908560f62495c60f0bed1b3e1ee842508190be636782f88c6f18dc31e86390c7e24aa31bce690c6e18d44794e6991fe18ec47a4e678052007408c4e65804e0552232c4650059398e06f817c9cc311d4385872a9cbf10b4132821f00560f7272ec5830a5538262be8e089cb72e8c2fb4e5988ce17da72bc1050f8930de06a8c369cab178c3134e53871a14ea728c36b177522be31e863f115d393e0cc80be9c9b0724130821e9c9702a4053821f004e0532724c6050c5d38960cc81ba9b9b033c6e64d678922359a653c0c5194d2f660c78bd89717063c5c546638092198a372c0cf0dc9370e1248dc28dfb0da437e4d4981aa35226c1c0491b0535a60678d6897bf03445ef4d07832a341a354c2470d51241621889049c1716c47124dbf8072382a4f7c3b313dd326e2658c9a9b5706446df4d9d898a36726c5c5fd1b5535fe01a8d7e920f10846c545678ace241a721c0e11ab135e612e8d7899db064c6764cc38192330a107c24f041d1d6606987588eaf03443ab475588321d523a8c04b0ea136062638e4295a7132c5694d5f833604b2697c0cd1b0134a61348d5e99d7131c6944c7f81ee33aa5c4c0db18fd1cf6061873c967716b46974b3584c22e224e6cb3b166a0eb44e64e4787b60f6422e83530901391629b86429c87051c25d4e41828e12e42fa830c9c7f16046f34e3d8cd600040068d6e82e3035c0b84e3b8a0616b42924e398bea0b52184c28906220c2271bc22317e533e621682650b3e174a321ccf90c8536e60e38db89c6b21a4486c84306da2142484c5730ada15dc497490587622d8a2b8c5650ae615c4486456b921215ac4824e338386094c0ef4e3188ba12e2717cb3f168238b61a88b909c57151c669445183921142714cce3067519ce18b86729c4f16bc28683d10b45335e0c48cd69c4b085411c4bd780c203ac0c68bd69b9f14dc6e74e238752280a238c45708e1388627786269c3f304c3588d8e9c3b13bc2274e1b88da17da70cc19516cf12240904b6396c60edc1dc8b7896c72d8c1dd8b669c2f032c6334e15830e32860658ca09c2717c42404dfd9332267c1d4899a816b02d40528dfc92fb0ea44be49ef875e27ba708c5b30b09383e15c8744994332846334e0d8c9e319a705c22900ed382628085229c0f1a0439084e29c0b17d42f784989c07071c5d44d4f849a353a325c24d0c951ade34e86b69c030cec4f24dff8d7609ca377c6ef077d37f6116827c95d32b9c1d88ae89bf732846104df997a21d1a4f7c3ab13dd37de2808524971b04542ff8b8c9887094c6214df5875a2d3a566c00d072d28ee51d8acd02ba290a51dc15f02b228ea6f9c677023d36260e18dd693070d3c1e24949831a36224a3c94712c2250c0ad895e928f251c4a4815d1305251e0af8159128d37c60ea851a802b005437483969bdf2d344ed448b89f6122a6efc2eb1bbd33e6009800519f1377618a8ddc969b0ec41db8b4c9bdb0ec41db8a8e9bd725a41d489669a17342c03a4de987620ebc5034b5387622d4a6f3c6050c3937962da862699f70d2c67d4de383ce19f40924de185da04626efc60b0c393776263814702f5376e1888626971b0c645c64d39898e189a623c6c5181d19ce2da8d39054d122e300867309151b9632a86e50762311c1c84dd98b3e16842ae4d05831234126ebc2471751190e32181e09bab087c10c828f1ba70c4c1844dd18386373e12a81e09b9b10f4643cc870e01372e05b83a08f831f6c3e282e10f81372605d80ab0379371e1a983d69b8b03a40ae813c9b870cf413b4dc1862a2e326dfc4af027d36f60c680eb024936ee1b085f69b7309340f34db7832604926dac37b0a5136ce216859b06c20f62425cd1d1b451c4e39d87128ff31fe43e98105109536c6026812d004202fa6d7c7df00e21f0a6d6c60d0c5536ae22d8da98c2e17da6d3c36b1b4b13f428b4da3899a13da6d0c463096e1c9c24c4d9f833a355a6cec3d308151bf62b484fb0a2e0fa437e872a870f13f41c3858c9b3700fc0464cb180da01ac6584d99936a2c3c1d68b109b2f2c2458985891635326e0368067004a005c64d84049b2b02c4051806d00ce16cc51e4ad380da01ac6378067004a005c2d78ad299b31c2c2384a37898228da569c38308151b0639486c085470a041514a3780da01a425d4a3380ce01ac034813700e228cc51b822314691dc60368069098636523b3c7630ece04143b8459189fa082c1e185908d8b1b143864ad180ce008400b806919b205da519c06700d601a45198ad1044a2b4a6cac45d0979333e0568cce999b14fc2fb47ad999a1eb26c9c7290a2d342620c8d089b23118c25f4a3d889e10220e8c15f02b228f20e7c1cf03a2) (q (ReplayFast.packedGroup 6 0x1ea43b884c50f3a1e9a3d7c069131e01b43d7479d8f4a3d9c3db420f8ac6181c30e806b1392019c175820f03ea275411b89ad04461d92107c52d00d627244dc864b0d462f9c4d6806b1392071c034898f00ce255c05780ad044e353c10782f11c011e663cd87b10f3215943ce47b18ad215b43d84f698f6615943de4f67804a005c3d2838507861dc43d447b786da27aa3d7c4bb1e7e1ea23cdc7af0f3615cc3db4d278b66349a7b2c72719b610227b1c02b00520a627b0c5b30a45384e26783771c2634ca743c60d1d0d3cde035806d18dd3c1e11f80d9010d3056275818b035d1cf660a873c915318d445447f18fe2201c08287c29a17055c68541e38386078a6c5c3f301b63cda1fec3fd1a19342e0648f1707c6342a5a5c0cf1e0d1fde095802703e51f363fb87cd020a211a55ccb1915720ae45a542d58bfa0b4416a81a31dae362c0964f5f839e08627aec5c90ab9326600d8c98811b00f40464f5b8b6a14927acc5c91919394e2b68e528d6f0114023804b12f5075e0668245038a00d411182730d6e075a7abc6210c4605f25e2cbc5184139e626084cd029d0c3673c830c9eab18fc220452b8b6614aa7a9c0f101ea12e27a8c2e719a12ff65fe864a9e9f167c10c4e4588423912565c0c300a92906132821e874b109c1d24a39947205740ac8a40947328e40af8aca94db287453b815b14d93d363d9878103aa1e227a5c02507013d2601880729e8f03ac0904f4581d604f27a1c1cf042d3d060d0830516f93cfe4fc84af13e93cf655083b115352a8e551848915353cee0e78bbc978b2f141394f3987da3cca79bc42508953cd631383fb01c2112a799c0a70176112a748c4251d213cc603887ee9823053400c8c10946b018c0308a348d5f071411186ae8d5b285450786ad142530460148380911b061c608811e910322042b9888c8afb14042be85249dc303dc7704f2f88560d641d34f2d8dce0e4c795c00d1e53004c5d44f158b5a3c522bfc5010afd3c9e21185c69a1f0f4c6874f25898212e2791c0ef025d3a7e0d181309a770414151443f882210fa188c2ed1d3e0a9c3118d3a855b0c441564d3b9a7618722bfc57f0a493c861ea84b69e3f189427b444d87e6113278ec1990299005604f8099012e0052619c04518653c6e2a68b969e3301ac13080be9e2f10641a78390992b065464a4f158a061692718c4c31c613c4e18f862e9e23033402a4f0f8bda34aa5f2c42103862f92602c59f07b12dd606581ab180a01525b6c3ad16d9190601a864116e93c362448d6e9e1709940e78dd48dcb104c3724d4984963522354c2b70d51397e2cf8e5e9cbb16d472e4d338b6634ca705c3131c1536fe0638dbe9b3b16bc6ce4dfb89821ce20a2c4c7028936962da8da485130c441444d5f81de357a5f4c04717d133fe0c48cfe880f032c6fd4405880e18842024f09856638ca6e1c2490cde1aec6e14be58a6e2f946e74f07876e00dc02a4f058d4e1954633800503c135be37283b117561d1c00880031add252603089489e07130427b4f0180822ee408a4eff8c0a18ac1358e489dfb0c5c1534efb8c1a17443164ef9820a303a77bc3170c4d3bd6020837e9173037c60648b1916222e21e6c3cd096d3bce033806d08153bc6034806d09793bbe20d84af13053bb62f685ef02013bae29585250a0a0dfa774c6850ca13b9e2ab85f69dbb09343214e5980820462595c19d02ed08ae105822a95eb184c72c4a4f96562bd41148a4e9ccb399410b4ec380da3b726a6c5ed1a9905160a28ec29dcb096412f85a49dc7096410b4449814e1122770c19f02590a2614482a89dbf06840aa4edd86a600b25b9c41b16e53b6e131821e965f0b5416881a30259270e59789c3075a2cc26d4c48912912d261438da8968f275c5a383ad16913b660a084b89daf0b5476ac0fb0bed2dfe5bd8de916fd3b4e1d783bb13b53b4630b8e589d9f0a2c146802c987f00fc61f4ecd857a17da5a1c495091e17da4c0c981091227ea572cb1713be2d0c55b874515c9043e08782ae970310dc5c04e3d809638f2765c4cd192d3b2607980f50bed3b1e2d886269d8b131c25b4b4f8c362d3a5c5c1c717153b0e23584b89d8316c418d8ebf899a189a75ec46907b13aee0108e9a9d730fc43134eb7905a18f44384979957e25e41d88abc9d6b16141004eb386a20e8a27ec4fd0b1907fe13e81fe923b15a4499445588ae115448e4eb18c6a3abe31c882a91bf115c22a88de9d5b0c7c6624e9b802e046474d4e538b7a394a66cc49f1d312e1622a836b0ad23362389c445088602fa28cc71317090a8628c82a08a17142c0f585609c3f1b6432d46c5848a387a360c6c508e9146636085189d070bb47414eab81421c7426e4da78ae6369a2c7c4fd0b1d3aa613287108477014411d446d805611b2753cce1074d3a961b68cd887d310dc1f44ea3807a0462224c0bb08910f6e21283da9d4316ec6464e9f8bde187274ec259060d3a3e1b38bba9a9b118c74744b188ae12c251ec01b00560dfa16fc5fb0a02353216ec2dd0fe21fcc16f880085c3019c03680a3016228f216ec2dd05c220b222dc42d19190a5e22d892a852b0a5414b802c9d3701a4033817e83a7141c0e94811893a18da170c2e105b6204274cce970c7e18ec41542dd85ba0b8440146cf8d9e102a74bc8650c7a209274ac6190c6d) (ReplayFast.packedGroup 6 0x287c6c28f17032a06442418a091a8e282a26cc971142a035401a80550cb21c0c32786df081e136429687a1144e10b45118a1f00ca3c5c241848914121fdc77082c9141628640c7878689b3103c06a8c3b143e10b451385d909b211024cacd6b128625c401a8976932300d4684498b826628224c3c41f1445261673f8a0892ef033c02a497381aa177422049718762250a274c22304e913661d884210e860e5427484d91445258e1a787550dea2ffc6a5895f8766250a4adc199141925665d28a1c92a7018c701494f9a8a282a4a5c18b14451ef6782869b18ca06ac50481570f7a0acc50c87dd00c601845098a0b01ee35f23eec7231752193c0028e168f7b07943508bdd000238323ddc0131b9d1ee606a8255076239123dbca1b0f670fb474847ad9b12283a39fc197144513a6006824b0bb20354209804b0ce21c0c22084e914451ad635a8d490bb2092c29784130f5a1cfc2e247ad8bb214bc1d787310c7215ea35ac52f0496176420986b50de217123d0c7a114291eae38f85c48f43092c06a83b10bb2104c507803500aa195c32c86bb0e063d5413b41798f4228340bc87a981ee1e9e50587a38322288a3d0c18518fe282a3cfcdcf14391e7600a85d50bae288450a825d0e991af635e8bb28a8b1514666479b863601f40c04797892212342fb4795819606aa3c9c793044e088c516479394520894554478f892e17da3c5c7e70f7e04143ee4789898e3b621f0c3e1153a0f9451043e187ce0f8450f4787849230ca21fc0cf190e10fa08dc041023510fe1f0843e8f070fcc734477f80220e423bcc5f7060216a23b7c3ad15d5191607e814c85f70ec41d489f2841b14941be41bb94060ecc5bb4015802a18e431a8792815f174c3154015802a19143d64015802a009401080170046372c2b186070c3a191400a80a3015e005c05680b1004a0e7c0de806700d205dc010849d1bc102be0588025002a0e7c24e85631bbe191405780ad014606ec30380b10ac6113c3c180170042045403380690ece083417d8a2114de2fb453c42fb87761dba106c06700d2257c4b0894312c625b40ad85dd0ef102be00b8021022a028c0588025002a0e7c30385f90c8a02bc056806d00ce01ac2b187830ece392419d8d67091a17dc17d844f04fa08fc7ad85b7070608343bf878512d635c44b6477f8efe1e3a3c2c3bb07722a4a3c1c2ed0c391dfe31e863f0f551df6113822514fd191600a80b1004a1ebc24f839e861716dc5c74015802a3a0c3bb42d78bde17cc2ae4015802a0b5c3ca80150f4e0b5e2b180af015a0b5c1858ad1062a377c3224763815e02b4322c33b1c910c2e2b18ddf015a028c0de830b1c9114562b183b316c50c2e26680af015a008419d831509423a6a16bc0ad014606d400b80210226019c034876306120ecc3b74015802a0b5c2b18ddf0f721ef42b6879e802b0b5c00a85630a0239d216bc0150ac60b5c18585011eb602bc051827c8617028c057830b04fa0b5a185c0151e6e02c405780ad00d601a42b18f5b0be617ac2e98bb1067618b2184ca3b14d90b5e184828105ae1df2184c28105ae18f43bf42d780ce01ac150c79d1ab6252c111894e8503019c0358236841f283c28a8a1a841b1e843d185730f2d07fe51987a8802b07fc00a820d1ed2158c6ef420d8ac6377c3dc41ff802a083c0ff85330f3507fe057802303e602b401081ff025625ca0ffc0af004607cc4df8069130e063403689bb069e10640128017091212bc272871b0e322ffc3798391078a0eac1ef8381136d01760ad81ac802b14b410785630c1a1e6400a81ff1c921ecc3dd87bd0ae60834140878b0f660a6c3ca830906160b6c02e428183e215842f982d0841b1e643dd87b30536183429680b1015e02b405182d90f2a0c24185805d03e215842f982d7198a36c202ec78d009601b4033805d00d601a43c58281199e0c844a989e7131625dc4e28419069e03ac10683930dc2191401d803905410c2e035806906150c263ca87bd015e028c13e87811e9a09c44d241ff8ac607fc6f382ed0f0a1e1c2b9878283ff1ecc3dd87890f7a15cc296879506120b9c0ff430980d20c243c6804b00da019c02e806b0f16333c190895313ce262c4bb89c508320d3c075820d07261b843228039135107fe14380af0146158c0f88efd03fd1ebe3ca87a78c7a1ef23b2c6cb176500562b180151bce1e9a00ac20f0f4e1ebc29680af015a00843b2801505d60cec178812b001e01a43db81c5130a26cc3d889708f6f01ac034898912ea273c3d8c75118b236aa3b2c76503ea02b403387b1129e34bc06a8bf712b51ec606380c9018a275c5fb89948ecb18343d8401580d61ebc3b2806913121edc033894d069e1064296804b015a00844e789a3007204ac4ba80eb091200545eb47b18ac61ec23dbc52d05620b044ba80eb1a0e273a3b2c5630c1a1d943d8c5610be602bc05680a300d601a4175833b176209f4100476580ce01ac0fa82370f62253c4d282270ec91ec60338765044a088c4a547af80da019c035895913961ebc3d889af03ea089c11b87648f6301ac03689cb00d22644296805d137609340e38cab13fd1ebe036806712b202b4064899d17ee27f23d3c7b30f7a15cc3cf479d929a268c11489c08f3318342848f5c841f01b403489f5131e1e6410787b30f5e188465887bb1e7e)))) (q (q (ReplayFast.packedGroup 6 0x285c1928a190492250c02c86570d7607e45128a230ca601140948a0f18c21a0c33b808f0a4e289c50681990642354c1398e19044628742308a12864b318433b81290306068c0d08b671412354c50e808f0242289c6798d288643060c0cd8199033a2f145048a0b1aa6286419283210242018409f84db1801256e4ad8343067a28340ce8a1892b730a435c865312b530a616c826d0252356c50e8a0f040e15345c18a13048a30a26adcc610cee2d9c50c824904e6088412482d904da318437881290172283c1038223142607245c182190a5a15242c38a231e4e289a5b3c183034606845048d5316ce288a630c64f12b701644a14277849609da02cc059144a07dc4ad8a1485cb03346104059941e00d41728e1700b228341d9819b143a28242ac808f144d256e06687868253250c0f882b1141e00d44ad8a1503ee2894172864f0cee2f2c09442e598ce016406783b90766288450d8b99143904a650c8a0f12b628540fb8a2503ea285c4a180350562060c33b8bc5141a032c19f85271c2e282432a81290d361b240d782e50eaf139c3ab4bc5833606645e2495b928600d41588183019a319c32786d10cee2f2c50c8329142e07e41618a251412309c293895b14152f2e0d181a1178b356c5044329819a0cf41248bc5065208841118a1305e22cd23abc6190951083e0fc8a10816712241ca408f811e06740598a0c811f28644a1820f00c20004004808f14160664506852718ce289432781f90cee33b450b420f928628641078a0d1956288c2118257008e060c05d80a717c6033c6128a20841f250c50c82570306032c2938a2503ee07e450a8a17141e0d0461082b5179502ce51184230342282c03081830176250c065820f049602cc63045278a4e28646a48757144e250c0658183141e00d4633864f0cee288c0918483091228746b3c5591ae5356e5f08a0a8a4f1d5c51389431432060c05c8a15049234bc15885269a5f250c50c83410492032c5078035178a08841118a13039211845c18219143a14b42cf8d09143d1d5e4a180cb143234bc50a85d70eae1ae46a7c6530f0d34be4a180b3143234bc6a4c2b50f5534be50c80cb03062fd436a8331067e1eae0fa8a168a4f032c1a087aa84ef175c13b420f9b5234bc50e40b38176029c05c80b30ac6250c048825104ae284c50c81c91b3e068c0d08a0d1412282c6a98a23141e00d46338c270c9e0ac433b81f30e8e38642418a1d0aa61d3c50d8527041e0ee441a4d2f80c2252462e8483006e1d3c50d4d1b84aa103c2e24cf39a3615646794d1b890600ac6678cf39cfe2872667c42f074d32c61288a27048a285453f8a2c930b0ecc04f809104860d3c658852d03e6009c507803500aa193c36f839109062614666c1a3026532c60488990995700d45074c53802a024412180e118961d342148425143a289c50f852f128626464c88a0e982b092412b8a15144e03842148c4a9817037460545db882600d41dd89770cb21c0c0678a230bb6314a52ec0cf18290cae134843103f207dc2a48943142e28545078035065a28741d889770c9e195c60486d10dbe1aec19580bb09b10cae4a18a5d142a09a42e985870422284c5c18cf90562287c78b8e7f14120b2450c833d04920cac13982f104422cd2196c0350a9210c42178b97065a286c2c383b712ee193c60486d90422284c67c8a1f07c210441a683c6990f17542ec8c61944a1a3e0fb8a14865b09a421785d282c7058c34786cb1a360cb262dc2b5141131661dc8c4f87420d4450d47ab97ea1b54198439b944e176420b80d50a5a090c05e848307362824023819303ce28441308a130f56363a0f3c193008e0ae45fc8c0118061a9400781e697f300240058de287370e6c5fc4c3780c6071c6eb4bed83ce19f46de4bd78bb230da5e7ca271763108c5114189830e06245c7ca0915530b2450c4a7f928607142ac8a1d0a92289429680c1015600d41d980551a12193c3288657143e302453f869d0d76285412282230422076413a8587041e17741a98a2107da0f6253fc0e1144229fc2098417143a15645134a7f81ba28340708a210182029c01a852d00c624e453f8a1d1ad2120c554824f04a2286451385510aae26145bbc2c902662d8e07c8ed4955301143ae8723141206140c48a0b14320b246a34a7f81ba2834060804500c61564513825112961c8a536c1c5049a078251dc0e10fee2882519cbcf00a928b60708a210fee03044a180e1144203745068a2d1422061c01a8063015602a449c8a3b143a28cc0f982b118ce1d74327824f0cee286409182c50596120c7534a3b81ba28344a180e11442030473f8d6e9467250c0708a2101ba28345168a110396073401580ab12721e5c1d34a2d80c609343fb875c945304ac5044a03848a088c62f8c129317120c244898a93ff06540c8818b1412282c6798a0c93fb1b7c33b89fd05620b240918a0893fb11845c18a1d0a5a15241ca83b31449279e2c3821e93af003c0f049cf85620bc41998a19067e0cb24e4cc610eb1271617889c182ae05324dfc18904921c8a4ddc3b3072626ce62d8c22935f018c1278c009353174c2c386ac934b2e9450f49a3848e093450a8c4f142526766b587f7882a288a3c3cc21141d13664b8804b142a035401a80550c9e1b7c5ee84d91422091c0e187b903be289c158842d1446) (q (ReplayFast.packedGroup 6 0x2660108243003e025c014801912720a5404c85d3051f1544773409980520bc404b824301ca009c07d846b01fe28241ee8a0b143e02642968559143a1ec4511409983e60ccc6ea828e812f024412180e50052006400f8021142209541298247049a289c50c8a1514262f4451080971af228344a1809905e20a541828a0b09ba283c2e98035144618a4275864708d60f7450f8c211dd236aa323c52d013e024449c85f70aaa151450e8a25076234246e68a1f07be36ca26eca23142209345098255144e167c50f858704a6286404c830514160bc41238a150042025c00f8d79141a2f44510809f0136039427584af1b561a3437c872107960f2426e834f1ae2120c3a78a1c813328441238a15001e008412180971286094c50c801f1af228345e88a21049a284c12a8a27013e024401480271272087c2ce833b05263b445e585c9144603ec6678a091e1a287204bca1104aa289c2168a1f085e28741a78a23049a284c1298a190132025c12180e5004e172c10f82f1060a283c50581c31b561a1c323803512852f4612a8a27001e10a44d14bcb8c5216742fb4bb78e3a13920e6c42d0b36361a0e5cbb71272072c0e68796976f00ac1d14b358a6209540f086ab0dae346a52ec52d14ba07ac5084a5d833e070412a8a0f128628b60f08bdd139f193c61049c1832a288a369c255091214dc5f64053941a061c15880c10146285400780e300a6285c15f8a19182a0d041988d4f0da5014e0c382b1001e0d0c5fa86d5139e014c2afc55f023d014e0c380e50006354c4e0805289c709a401a8a17033e003c0fb8a25002a0eec5db80551896193c32a80dd04f61b4436f86770e2e1a6c50684e31412061c5e28011175e28b45098b35139e2e0a271ca17141a138c50c833f14ba288a5bbc24f1425138e134800f12720b245118629082a062c27584e309062ddc0e6855103e52f165068a17001e061c676811f14320ac419d82dd8512379c16e41638326194c023819f135e284c035864f0dbe003c0048011000603ac39182530492284450a8943175e2e0c0fb81f5141e289450b8bb70562312c0b180dd14192ede21785db1439058e32a86c90c9e1b440c9833f19ae058c1714baf8a5a15643a18a1c934b07dc512495b9426018c50c86530dff360c5114325802a28920a4c25f181901660fb8a1080af018c1118bc6801f250c02b800f1442067c0a48a1d00b2284405d83b70776286c5128b970e9e14b42a384830926288c5138a09011e09540f38949143206845054057801e28843fb894300ae28340078a21033e060c51184eb1846195432c869b0e0627220cdc7030879015e0078a21033e066c02c8a11030606640ce894314162864030825300ad067e06789428337250c2968149143a060c05d819f07421c9c1a88a1f143601940cd419f80b2284412981dd14320c945e5419b806e30ca0a4c00f14420524504819b141a034c209819f141601840c18059142201240d18a1904a61c8c37f8a2309d6250c1d8843d07be028438e80bb09c212b42578a1f1866371c01b8a1a8ea70ea465741499cfe003c5108149141a034c2098d6f128505260078a21082601645088199033a250c5058a231432033c2448752801f003c4a1408f883e269450e400f80b228440248183001e28940478a19033a068c0d08a0d1412282c6a98a23019601844ad8a1d134a05245d58ca30e8e285c24181fb1c5a285450d824716cf00dc5f14149811e28640ce8a0d019605224d2c4230836289c4d28a1e92b7023c50c81a1033a28340658a23034628246a98e190abf2eac0a4c6550f0d023e0078a2500b228440c180bb014e094c0a48a09033e066c5058a23141a0184065808f142a256c5b386950abd2d9e02c8a110092060c6c28723143e108c20f8a27143a26961ac8e2a92b70cfc33fc1fb142d023e0a48a090336283406581830176029c1a0808f0abf06bc273844e811f0524504819b141a032c0cf8a0b00c2288c02c8a1104a601240c186950d361c8c782841f0a5a023c50e4527984a28320a4c05914220ae41298149178a283406584db99aa283a0a4c67f179a016450882b91c66283a007c00f019630d4506400f801e016450881830292287429983b31e5a094c50c8b67064b2f4461141498292287c511800f0f0e019402c8a11030602ec053864f0ca61c5c6c18a190342282c22784af09ce13820a4c35900b228442b180bb017224e43938ba5175e14b479c8a1b006e0ee402a864f17ba192c5098325176e361c2318149039f073c10f43258a12167c2af400f8176029c511841b143e003c1dc8a1b04ef0fb4225400f9762289c0498a23083e2874007864f0836287c1ac8055005e00dc50d8ba507da3504224400f97ba1a0c33b809f00b2284413b852d0c9607840f28a130382003c1928a09057228640ce8a0d14461d1c20d848313490c960c180bb0172067c5058a230836287c1ac859f0643087c1ee82f1196909de511808f88361c9c50f40598306318433b808f142a07d44a18325142e016450c8a230caa1a6c13b8a0d01960cfc0d78a5d09ce288405d80a7089d09de0cd8c5b1789023e0478129819a250a047cc61030602e44ad8a1703f2250c5128a0f008a016432b8a230d760c9450c82491b0a287c0478a09033628341a08e3717e609dc5098221144e07247a7408f92b6) (ReplayFast.packedGroup 6 0x333c1a78a1c836f166c30a418f812e28440d3818f1426103c0938a1901ee282c00781b7143a10ac2178a23143e289c0c88589191d06de16e8a21012e28440d3818f1426103c02480f71416018404881b7144e10b45118a1f032212bc050871d188906de20780f7141602440db42dd834e063c509840f0156049c50c8097142203dc50580910042109c60b8a1d144e06de51185370322254a0d3c00f033e28844a180cb17ee28320c7c0f714161e8c20780971422012407b8a0b00c20244050866f180219c43448bcd17fe1be40c78a27034e10ac2128a1d144214dc3dd87431285069e07b8a0b00c2024420780971422012405086890ce21be40c780e5004e287c0d3821f05e236ac51141a7943e103c0308091009219c437c85871676069c2578a22834f103c014801907960f241a683df0702286a0c7c40f01ca009c217842d143a288c50f84af1b560d3c16e4127812e284402480f71416018407c809101ca009c18f818f034e0b3c1c78689024e103c217842d0ce228745118a1f0df212bc6d5834f05ea06dc1e54127871e1a240d382cf01ee282c18f8097142203ec07c80271272125c2968555143a150c0938a128a87063c04880e50052071c17a89530c9604fc20c86a3095a287c5f383dd0b0e084a093c5c9024d125e0d382cf01ee282c0308091031e025c5088049005203e407d85430ce21be41c78689063e039401389391446154c50f84af1b560bd450981270b3a161c2fb83cb069e287424b8cce8aa7282c2a9861587ba0f6426284b88aa701242c3859f1716284a2a1c9391446107c20d8a1d143e073666781cd0f1d0e3e01480f901f6069c07b8a0b031e018404880971422012416780a1144624e420f8a1d0aaa334a167c01f0042003c060819f017e10a451041a781ee282c0c7831f012e284407c809101ca007c0108027001e289c16780c1033e02fc5108427084a28745118a1f0a6e12bc0d387410dee3c9c3aa81b78b0e049c50941a7833e28845118425143e12bc04986890e3a04f4270815709ce069c0db8a0c859f289c07b8a0b031e025c508804900c202441c78bb118022ffc16784830926287429b8f29072d0b3e07b8a0b00c202440c78097142201245d8866f0e3e00a451182cf0a6e0e8c50e42cf81223c9c2c382ce871f003c1c786130c2a04c2167c0f71416063c18f8097142203e40488027059d0e3e2968a2701ee282c0c7831f012e284407d80f90122009c49c85f70a120b3e0938a131762254a093c21f1ba6086204bc09703e2025c16482cf003e008400781270182067c05f8a21085218ca093c543143a03dc5058097059228640c780610122049c510841312e2283c4a180351865049e07b8a0b012e0ac41648a190586285c2a18a1d0aa6289c025818f024e0184048801f0042003c45c8a0d067e250c4148821071e0e3402d45538096063c0308091003e0084013800f084219bc05086d50d761c742a98a210c8e02fc6b580e1141a28545ef833f1a0a088463b82f1042e284a323ca210842063c0488425143e288c25783310c7e13822a9c42112861e841d881f70c9214bc5124543812e0b2407c80fb12720b3c2fb81270052154c6678632812f03ec07c8027127207cc04b8a1d0133154c2ad85f6812f24e407d80f9004e07cc1478a270a5a03dc50580910132250c04b842101ca009c0cf80cd1442285421281f7143e288c512834f095e0ecc1c989630dc2284c34286f31b560b761e5824f85e2279a04bc097128502664a18021003e003c05f80c101f603e401381f301ee282c048809792720a3c51384210a5a018400781310c2617dc2a18a2507661e8c3244091848602641278a27004e025c04885c903e50a564a183b31845024614982b1049e289c04c8097012224e416e8a15048a09245098a190b3a0a521c2ccab184d0b7600781f503ee283c4a18a2509c6314c510424f849e287404b809f0122092c50a82dd143e0d3c0fb8943144a14bc4dd42dd849628541278099012e090c01382dd03e607dc3cc42dd8132094450985a104ae286404b809112720ac4149829585920b2c2fb8a0901fe282c5078943006a309a127c099012e24e41278a1f05ba289c12b829514310b7601480271a5215642cd829307090a560108243003e003c1278a1f085602fc04b802704a2092c5098a15052a07cc2a681f504f6285c16e8216852b093c50f842b0132094450985a1012e24e414982cb1da207c4753424f812e026c04880e5052a0ac41278a190592282450789430aa300d4618811e849f0a4c04c8097005224e412b824f144e284c2ac859d070b3b4466742958782026404b82430052006400f8021004e003c49c81f31a521424680854d0ab6289c59d85ab0b5e16c451282570496085c50c8a15052a1e743a685f71442283c4a1845f077600d421f83851435026604b824301ca007c010800f0132289c12b8251049628645098a151c9a114418282f11416283c0fb827b144a02fc4a18c53006a28841dd85db12ee2874327842b0d06288c6d58a1e89bb191c0924099812e090c0728027013210a4217842d144228745118a1f09ba07cc15889710aa228242448c950c8f2eb478b4551804e025c12184dd03e624e407b80fb059e0b2450c8f0b16ed13762e78099812e090c00f8021004e003c05f8099043e284c2e98a7f141d))) (q (ReplayFast.packedGroup 6 0x28742108101142214dc04b8a09031a018404882b10d420b5e0498a1d012e2824072801f0042003c060819f017e28842128a231a0e287a080c093143a025c50480e5003e0084013800f02020b5c060819f0252288450a825b189605240f98425144e288c15881f7143e28942978d0685af0a5404b8a09031a01840498a1d01220e0451382d704ce286423382b5142e07e451289430a5e30aa16bc061012e28240c68091008e040414a80a11756024c50e80e5004e0b5a1c0c061012e28240c68091008e040414a80a11756024c50e80e5004e09a416bc1f305620e0214ac093130e2872080c13505ae099c0808097141206340308093143a011c0488295144e10844a185438e4610764e78a0e852b04d416b82670202025c504818d00c2024c50e80470122152451282950c9e261c39140b38166288a080c093012e04a41678a1503ee040216bc2d7144a1074094868e883b286416b8a250a92289c20e84978126287421084678126287404b8a0900c2063407280911cfe300a20ec09714120ad40fc8a1685af04d40498a1d012e282400f8021001e158c0808269059e0b5c2078413017e28846b5829501c228343278a150cee2f841588d2e85af025c04981350ac6040413482cf0a5a0b5a1c0cc9514450b5e04b8a09031a01840498a1d012230ac4a141019dda0b5c2ae85f1020104962eb85c4812704940498a110ab2156c3154099884e2882049c0971412270401080971412026415c8a1901220494296809306420ac40078381142a1d34510819f12a6284c6a28a0b00c22ea41c7c1c3141d0e0604881290126049429689531426025c50480990572286415887ad00c2253a190c25d04c62854509812912a5024e4a18093013a103c092852d012e282404880e500520e7c241812117563c145088559179d093e50c8d57142504960148125074104c60488b831426018c6194125812e282404880e5081e10ac2138a23143e28840ca8065033e1b8c01484830745026604b8a09012203940148099081e10ac2138a23143e28840ca8065033e300c24183a30132288c04b8a09081e06542138a21033e02442158a1f00ca011c337871f179a10bc513852d024a28942a681e5142104962ea85c48133250c0988a1500520e7c23384830742025c50480e5144606540928bab025214b404b8a09012224e47828a110132156407e8a271416108c4a44131849e288400f8021001e04c40708149179d093e511819f00520e84296839f08ce120c04b8a090122039449c8195082a300c0308bf91416284407e8098839b3c6c512418f9e2200140ef4131812e282407280290262096c12e825914222864509839f0742120c2968db7030f19f46dc4131812e282404880e50052007c010800f127202fc3a680c101ba28844a18a0d030e047c5f48bab00c2000432a8a0b00aa03f407f83bb0ec2289207dc0971a92282207bc6870d4a071c15c81de812f02440728029127203dc07c80fb1416018404b87a90262289c12f826b04ca09a450a8a191426284409482f50092093c0c78a1d1446073450f8dab08362f6a0c7c0970262289c1348a11031e0994509826b18a20ac40078cc685bb06f4506418f812e04c451382691422012407b8a0b04d628641328a1305ea071c12f8a1502521ea405e80610122039401486a30d4a2f9c3428c01042604fc20c8587031d093e04b8131144e09a450882651426071c12f8a15025209ac50c80bd01ee282c07d80f9012224e42968555143a150c34581e08263025c0988a1504b2096c5098a11049e1a8c16e852d0c950b7612786a3012e04c450a825b1422096450981c70f3e025c0988a1504ba16ec05e80291a2e0e9a127c0f71416025c0988a1504ba286412c8a1305ea096c50881c70f5202f404880e500522f9c3428213027e161c2c4818f895a0f7450f4131831e28740988a11012e02f401481ef09260e9a0c7c1311422250c02280f71416025c1338a1904c2284c17a812901520394007842117b2055c0c78341036a28320c7c1290d5e283a098c1291446108c3d4804901ee282c030809118022ffc3378bcd001e063c50e85371b9e1a8400982b1072e120c098418f812e02f40078ca8824f00dc627409781ee282c3d18021003e003c0c780bf049e28346b58127144e302c50a84170182025c50880f71416018416e87ac849f049c5138bb101ee282c0c282dd049e287c0938a270042007c007818f017e030404b8a110092018404880e50052009c050866f0d121c7c4a985c71426161c19042dd85ba28741278a1f0a5a124c79742dd849e287c0938a270042007c007818f017e030404b8a11009203dc505806101f60244014853708420e0450681850cde1c7c30a85870b8d093e0938a270042007c007818f017e030404b8a11009203dc505806101220394013841d05ba287429b8381141a0614050866f12a61a2438f8a23142636ac12785c6870303046b589711c8a250a16ec18f00520e7c0938a27083a008400f800f031e02fc06080971422012407b8a0b00c202442418a23032212bc5db80a0824f008400f800f031e02fc06081271432025c508804901ee282c03080fb01f202440728029004e24e431485f7144606440db8a1f083612bc05086710d121c7437c8dab09ca0bc424182dd043e284c4a9852d0ba50b762c385090796) (q (ReplayFast.packedGroup 6 0x526511819f1272283c01a8149085e10ac5138a1f03ee28941dd85d500aa10fc3278a1b0cee0d441d18483092612342488a09178206540f982b1024505260a181f70649050e0078c4b016b283c01a80dd141a038451080c103ee07d42718c67144a289c32c83bb190e1c0c3ac8a22811f0ac409540538a0614a2024ca25016a2854029804903f228444a18a0f006a091c0548149141a04a4214801f001e24e430d808f041e28740a181890a5a01542e985850c9e161c2818c09030e08445048a130eba096667c8065143d083e2a38b971c56174c2c2835d0b5a14a20c4c61b048e04a400f800f1272050c296838d0ba61614281818714121d7461080091bf1061e096812b091e125476641438386091c0948a2c811f023c511404980a628941078a25016a28540298943141e00d41238149141a04a4214801f089e139c511808f031601245048e0f0eba328450c806300c2055c5098d7d14150126214844f0896012400f800f12720134095812d030e0af42478a130a8a09940a1414981be10a46124053942e02d450a8a25085210c40a48d6b1286014c5088189048e04a415884da8313285450b8a0d128628440c48a09003e003c0954189856e1d120c3c063003e003c0958a230562023c0c58c0680a728545068343015204a42a485d3141e161c61086ad0c9e2e0c36882b10312014c1948b8e8293052450b414b86a238aa0a4c429089e112c50a8129001e13d45118a0d011e062c1a1814b142201240a4852d030e050c13582651432284c1598c19135d050e2e98143017d061e02689430d5228220a5ca150252003c02782690a923c644d44149868604a402482470f7a250a05aca250852003c49c80e1029214b42a485471286284450e80450896113c70e81fb142e13d45118a0d011e062c0658cfb14360fb479a8a1f016a019450487dd009a268a0a4ca250cfe003c512842901c207dc5088cf71272112c22785af09ea38845118a0d0316250c05a8a09009a024c0a1cf3715a612842c240b5801e032c63289a3049a02d45094131803e003c65640ff819628340cf8a21001e2fda07ec5b1048103ee0aa8a0a81ef0ecc6a5409783163612049c0e1029102466218a10808f09a41358a111c1e286200fc093143a261c51180f71416007c02382b1004e050c508826703e624e407f80fd051e36b2023c1431422007c1338097141206540498a1d091203dc50580ff01fa024407280271272325434086e9008e300c0318065001a284c50f8397060a14b472681f30b420b2c2fb40478126287409482cf05ae28540988a26803f050c5088093143a007c010800f143203ec02380c1033e04a45108a150292096c51382d7026314bc4d24047943204c40498a1d01ca025c50480fb192a1a043748bef028628440ca848901ee282c07e80470122009c60189af001a284c1cb82610a5a07cc30882d2826303ec0498a1d01ca025c5048c950d021ba40a18a11032a122404881f5029628541c88129001a300a07dc1431422025c5048195012628742448091056203ec15a8a15142e04a40a58943141e00d402a8659026230cc374852d1599052e0fc895f1449050e0a18a0d012628740a58a270a6e025c5048091030e032c4a14187832a12240804143852a28540498a1d0296289c29b8187012e2824007814305ea0b5c15882b9067628620c3c093143a025c50480e504b209745098a190572061c64a414381ee282c0a18295142a037400781b485eb024c50e814b144e14dc04b8a09032a1224048810082970a5450a825f05ea03dc5058029004e018c0328a130296287a17ac295142a097c1678097141206540498a1d0912024407286e2852b0a544a142ad8a6e040214ac129012e28240ca8093143a122407b8a0b012200a401381010a6e14cc5138a25052a018c0328a13143e09940a5c42d0b3e087c0a583dc852b025c5048091032a319450b8093143a122407b8a0b01fa03940078c0305620ae430d8a1905de09ac156833a82031b9c795839681ef03dc1908a27012e28240308093143a024400f8021001e097c1678101017e038451084131b52288a080c321144e025c504818d00c2024c50e80470122103c21684290ce2287c5118a210dd2040207bc321144e025c504818d00c2024c50e80470122285409482950ce21ba407b842d0852287c5118a2102030d3c2448971072103de50a8129012e28240c6809100c2011c14a86710e4219a45f3810114220bd415c8a19056203dc51183811426040450881c70126287404b8a09091206340488029001e139425684af143e0f742c38c8a8703024c50e809714120c845138a1514461224094818d0122018402382950ce21c8401484e5095a12bc50f859f07b90bd60498a1d130e2854094846681ef04a41908a270202284404b8a09031a024c50e809101ca00a405e826b04ca286450982b905ea03dc233813f083212b450f85cd07b90c860808a11012e28240c68093143a024429b84210702154c50a8129092e0ae41908a188aa70e040498a1d0202284404b8a0904b209745098a19038e0ae43698a228703024c50e8101142214dc04b8a0901ca007c010800f0702154c060819f05ae02fc51082b9084a28645118a1f18be1ec22a9c097141204045088093143a10840c6809100c2011c3378bcd0a6e374450743818126) (ReplayFast.packedGroup 6 0x28845f88a1f0166026450e40b380962884027800f084e02fc0128015144a153466d40999446012c51080591286007c00780990766012451380b3049604a44a180451a2a107204cc41900ca012c510804f00b204a44a180990092289c125820f195630ca059c189032a28a204cc34f00b204a44a1800f002a02fc2148a27136603da025c04f00b204a41368943008a003c0598a25002a17741dd80bf081e02640cb8a1d0d6a289c025842d03e6288c50f82b1031201940938a0905860b2450b8dc31431049e24484dd1e2e000c374865901fd02664a18a2500b204a400f800f024e28742ac842b073a289c5118a1f03e207ac0998099030d049e296840f12860eec02c85dd001e1ad4513842d1446287c61d8bff0e0225cc3ac84e705b902ce0598a1d00b209b44a187a10656289a076c24509d102ce02c8943003e003c2a68a23082a02cc51381cb049607cc15881890e4e287c032867b03b102ce02c8943065a283a04cc195141101660768a21142a016402880b30132289400781f7141e2844093864f17ba29b46e88a13144e10bc62641279286067c61040ed942a016402880b3013228944a1800f0092109c5138c4d089e284c12881f71422071c0f08a0f17ba00d43278e1709ea283202cc099144a016409380ed143a250c0988a1f04ee286c1d68a1d013203b40938131143e09dc50d834b009205245134131824e03b44a181310196149a0a4cbe5141d04c60328099024e01245138255143a108407680b3003e003c22784f5144628340c586a102020ac44c5412781da28744a1800f1442067c1d88131142601ac6258127142104c60988a1f143a288404c8a2500b202cc4a18bfd187504c650e8a210826250c1d8819f01da02cc007806d189628440938edd1425049e0598099144a250c0078c4d009a07ec5048a17141e0adc0d340ed943a02cc04c8a25128607dc5078a11006a03b45138dd10d562f74374864f01fe28842128a23143e1d446c68131141103fe1d8897681db250c01a801f001e01245108a23033e35a41d8898b0562069a059c099144a250c00f800f016628440fd8a17141e00d409380ff143a14dc29c8535144e012465f8a210442067c1d88413028625dc511864f0ca21b7c5ee86d90d3a3c246bf8a19053a05242168a1f00ca0d3c78b8641090a12244c5864d0bc20ac439d80ed18a2078a0a4c537144e097c296800f1272174c2c385b11922189c1168a1281ff049c04c8a250a5a03fc51084271c862e641d2844f0e4e102c24f8e1081ff250c04c8a25141e00d40fd8a1701662844296819f01fe103c215842f1446287c51382550292286c1a883a3092628240ca8c648387124c504414988620edc1f0843f069a25dc2de864f0db20f1a07fc943013228945078035016628440fd8a170a5a003c5cb8a1b076e25dc3278bdd1e12286412e80fe824f1894310894301322894507803503f6285c0598a11038602f420781271442067c13e8221047e08240a48a1d0a6e14e429a83b1144e25dc0a18a23085a193c3288a1f0dbe1b6434e8065069e3c5c6bf8641090a122414e864d0bc21cec07681e38b1e12bc1e541499442067c4a1842f1446289c12a8149052a319450441d98cce28220e1ce1d1442067c31286211286283c01a80b3142214b400781c3143a01445cb8c4d143608fc1db827d197e25dc12e8a27082e256a0e1ce1d144218943108943141e00d40598a110a5a003c29b83b1144e25dc5118cbf0c9e08fc36f8c4d19f2013450f8a0909123c5a0a4c18b141a13c46e44143838600d44bb81d90d3e195a07fc05101fe02fa093c52d001e01245138537143a109c3a680ff804a0e82059c9a50133250c0078015016614b407f8a11009e050c5078099143a14bc51380930651026612d89430292026207fc0b3002a003c2988533144e287412f823a8167250c093804d009e014450480ff142228741d98a0f038600d402a864f0dbe2f740f0809f0165069e0f180351465049e17a8a27002a003c0938a11064a313405f8a13034e0974031864b14321a945d886fe824f049c17a8a27002a250c0078c4b0702287450780ff06b90e06207825b002a007c007874d07320e745108381005e297405b43819286096c00a800f0e9a28841dd85d5033e25dc32b86590e661c0c2bd87570881049e00a8943001e049c508814304b6283c0d3835d143a1d340a48a2086bb250c01a8d09143e1094194c5db1441049e17a8a271286003c12a8325189a284c0d3864b17ba193c0938a1d08420c82093c94318b2250c0938054864b095400a8943001e02f420781a7064228743a68a210baa0e3c59a43218766190a17ac0151286003c049825f144202fc0cf842f085a28744c88a1e85e704b450442d785620b4e15c8a28859f007c007812c857b287414ac01f001e199a0edc4eb1445070650e8a0f04da02f400784d91285015e0c58a0c8097289c2168a1f144625c41a780650382012c0cf840f003e003c0ed81c9141e284c1228223041e015c3378c010d8a17743588bff04220e441c9858b1316121c24284890a7a28241798aa8841f06244ff4197942a1774094842f0856289c50f81970392283c6b28a12832f10ac50f8a23085e289c094801f03e606244a181878776061a0c4c195032e2e3a0c3c04500ca092c2078bd7186635c40178351016d))))) (q (q (q (ReplayFast.packedGroup 6 0x30400f800f068233a461081570c9e053436882f1065d004e0058a091432064c00280c112860ac400a8a11002600242af40138562002c5048193000a03044a180450e463004327869517de011c0098b4b1435011e0058a09032600140608943008a007c0078a211ad603845068a1517c20d0467f8a0b138a1e52009c00b1412064c4a18045000a0304391864f015610c400980e3141e00d44ca8c33143a0eec0e640138026001200ac00b141228640c980050182310c4a14013816a250a005c00b008e2842005c2cf0016005436f80050026037450680e114420b3c24180c112860ec420989071e2e0e545138a1f0a5a33e4509824d129638f2023c005128602d400940158c9e001400980e114420b3c0608943092628741d88c2280270b3c00580150096193c5ee86df142a011c5088247059e120c00f800f1446107c1c88013011e077a00ac04b0c9e28540238a11048e0b3c24189430762288402d80151445012e00f800f025628540238a11059e120c1588a23048e250c002841f0096062c5068d6b12e203fc0c7800719be1aaa025c0050182250c022810100b628841d8804a808f00140608943008e1072025c66b000203fa023ca150da2003c00f812b0586285c1648a19067a09241588a2303120cc200ac41f0dbe00140608943008a0e541cb83b1001a35ac02b8722800b001402680b28017124c50e4005802a28840238005143a014402c804b1422091c4a18129003e003c04c8a1301ee286c01b83b7169630cc327806500162f7450f81df08560ac46ab82d3143103de0028a1d06a20264509806b002a28840028a1d00a2016400780f70742355c05f839f143209941cd40f7808e001450e805900962844094842b143e019407b83a30a5a1eb207bc059009628441238129128601140238005143a10ac50f80650ce21b5c00a8a21085e289c2ec8bc7044202f404c8a131272170c2c3848d09223d7a04cc0151442011c0028a1d00b2012c5088247128604a4022806312a6363c600852d0e3e194c5a58a1b06a21c9c6698a1f144e16242ec85c2802b011c0028a1d00a201640258a11048e250c0948045001e109c04c8049002a02fc1328a1300c603dc60089530ca614b46818b99143503de04c8005143a0144213800f0092005405f826b01ed02660028a1d1286016409480fb0a5a2e6450d80370132310437a4099800a287421380fb0a5a0e841a48099143e289c0078051024e03dc6ab8a130b12011c62b83c681f7026450f8a27000a2874213800f00a2049c07b8d57142616240258a11038e011c02c8247003e192c3518be70de6084c178844b07be0f24256813901f5049e04c8a1f00ca001450e8427008e014402c804b1422091c094800f0262254c093824e826301640258a11048e04a404c8a1f00ca250c0228047000a28742968b9916ce286a093c04700b2012c50882470252007c00782d70d4103de39f8a188133001450e87270a5a012c0028a1d00b2026450c80471422091c0948ba50906079c0e14099800a28741ac8427008e014402c804b142204a40078d5714262e44393852d186e124c0594047809a28242078005143a014402c8943001e2ec45138a23082a106c5108a1f17e2011c293404d857a001600f800f009a0274002404d803e003c02682b11452270404c40ed884a09da026c04b14220134510805b1286016412381e517ba193c35586e9013204a400f800f18ce001c1cb8483025a02ce4e08a088133007c0078005800a32b404c405b8a6e016a04cc987009a288402c804b1422091c0948101055a016e2998049144d00160268a2100b2012c5088247128604a4002852d00b6289c02489870641016e02c804b142228241238129084239fc156400580b2012c5088247128604a4022805b144e14dc210879117521c8c0028e0c80b701345108059009628444a180490a661e443af8a22809b0e2402c804b1422091c4a18129001e1ee40e083b10826289c321852d0132284c0358265017e013450489c104b2016a04cc04b1422250c02c87b9144e0e240e08099143209ac05989c11412332c03487a68167012c50880630826250c1d88059048e04a402dc04500b502660258a11038e018c2098943076201641238129008a007c0078099180219ac352848303be0ae417940998826250c1d8805900962844123801f001e064c504809903be1aac5ee864f1e22001c096848319bd02660c98a09056205e2025c05904da250c0258269144e02cc51080990f42287204cc0b31442012c1338a1904c2284c12180bd00b2250c0768f1b143600dc1db809881db012c1348a2700b202cc51082671432098450982430252250c51283bb141e018c02280350446071402a864f0cae302435d8211182603b413983230b7e1c8a059c04b04c2284c1348a2700b204a44a180b3144a175c507870f01da161c2c486b9143e194c3d98d03143502ce02582611426099c50c8269144e01640598a1d0a9a1c9c07b8a1e8167012c1308a1300c6099c50c8269144e090c02c81291286011421080b3024e287c3d985870e7e19bc50786b10421049e0258267143209845098269144e016407bc12904da16240fc8a17067a1ab2059c04b04ce28641308a13048601644a18a1b006e0eb404cc129128607e402a8a17141e195c19e82231bfd012e027800f0096) (ReplayFast.packedGroup 6 0xbda167c49b093e23b446e82b9114211cc307862f026e1c1418f876485970c6c18982928573214c3ed810510010a4e31287390c1e18bc14982b885930dac02542938c2e118c312861f18361ce43178293066e12dc2168cf10b3634d42a785d28587160c7ad42bd8c5e0ae60d080fa855b07dc7268236853b219441581a90fb10a566d984b68527118c39c860f0c5e24ac0d0864484ef368413accf10e7109ce2f785e90bea073a07cc0f9199909860a984bc84b31bec375405d830a01720e2c0df0389095e1d782fa83e317c40f842558832260a0e6c5e50399094e2098752809316dc024425181c232fa127c4c1079909360188aca8477109422642238986348a10ec5ad1971084e02f8a34841f160c188420981b60ff20fcc2931dad07c62348d4c83d717fc5a441e7898e3902062cba51c5a102202ec0c500b9078e0c68f4683c308947a441df860a029c0548edf1cca03c43cd41db8bda38e20eccdef16a107362f585f30135072e0e18e5083932e9463441c78b6e347a0e2c429001d070e6c98708838313ec2b4853a834f063c5c1830682c304140b0419f8c222cba0cbc241046e0c4c520415588fe05520a4c1490f2628aa0c9c04108fe2ee408c418f84ce07ca0c4c2e919a1014e2d68052830f10441f183c882f734c45d941798c1a173c3154153896e054a0b1c3191d9505560208e67070505260378793154e08a4557413d80de08945274039806200e401d89aa827333841cf41338036009c08a4131804e00ac51e8d27070504a60208ca4824f16046ef41258faa213408287fa824700fc652411f881a13141ee84048203183431740fb990218ba059c3ad016503de20d8d60816b05f401e817a8167291478b40a581ea119204fc2ed1df90276078814e810f00f4043409b99c20e8a002c0051212026c2ba856f1259026e48489310a26242448e40998056085c10e82651c4d02562d88215062608fa048c36d0a2d023e18b8f5080b716dc11b82410c4a0c4c72f840880b300a400e8112809f01b402782691ced002e0058a5f1496088c52c40578bf63792028c5090a061612026c5b70895012e0828c4708ed012626280478bfe3bda00fc3d31979005606d8084802716d42bf400f84d635da006c41501920f8c257813d0d1a1a2437c8661078a001c03a400b80162cb41138afc801708a41128af88013068459540058ad6159c2b8890e80070ecc54c400180162824000800d142200540018a1904920ad43d58a1480070034508800b1412250c0048001000a0304054801f001e000c50780351962319c509864f039219dc00981f503ee354c5e24003802a0ac40068a1112860024000809f000a030450a80e3049609140018a27142628740248b83130a158c2968557143e33ec6ec87b6802b0034508800b1412250c0048001000a030400f800f002a2854071824b048a09240018a271426286450e804903920ecc61180130c9e31e45054015801a2844000800b1412001400a8a131962283a00ac01514320034508800b1412250c00480050182007c00781c900260e145054015800a0384510800b1412250c000809f0136030412b8cab144e319c32781631be5004e1828d7d1a860554263879a801b250c0048a0d0002026c00280a5003e2f44129824d14422864509800d141635f40ab8a0f03b6101a006c00b1412003450b82b7000a250c0608384801b000400280a517a228841238a1512860024506809b0182283c61086550cb21a6c38181fb144a0eec51184eb13910026000800501ba28541248a19048a284c1258a27048e284404f809b001628244a18003143a00243278e7f13f9002600280dd142a000c50e8995141d000e000824914320914509824b144e091c508809f0136001406080ab128624e42ac8461058a0b2c75384830f0e27f43274001800a00044ce8001001a287c5068987143a002c504894300122844001864f0cee2f745d28727090614b44eb8746801b106c5114003941a0024508800b1412250c00a800501c600044c38a1d0182319c009800314362e64716852d09063c145d587468013283c4a18015142a003400280c10152003c610864f0cae302435d8047142638dc0048a18808f195c35d864f0de2005450a800d0002261c50e800501822e0c230852d0a9a289c51285d704ea088422885870b8100560008a3b0009003600082b1001a28443fb800b141200144a18a211ad603845068745142900361588987143a02740058a09000a03044a18a0f1842193c33b812309062ec46b38a26800300540004009838a280a000c00d000200140608943008a150a000c00b1412001406080a91286003c0318061012a00040048a131416319c182864f0cee327408f4015801602ca006c00b1412001406089431432064c048800b1412250c002800d142a03745068a190182283c01a875d18ce0024327867719da1eaa006c9431956002c5048a190326250c0228005018200345f14013928600dc009400d801a283a009c0050182319c4a1400d80ca287c004800b141228640028015141a003450882b91c661a9c5ee8bab0c9e36dc4ca848312b100360028a19002600545068d6b00c6284c5c1852d12860034004800b1412064c00280c11842154432782b50dbe1bc450b8baf03f2289c0928a24802b250c0308a0b0002002c5048193000a)) (q (ReplayFast.packedGroup 6 0x281a31cc241047e09e410f4633897a0f6405d811d1c61173e2fa85cf1e490da61b58369107918762fb8c2f08f63bd2087c319021d0af622e82bd1e49186620182ae86bb0d7446a46159e06184e6ae862e8bd30c540c045e582f236b42e885388bc303c408c45dd998a1ed460d43218642068408e82a88bb70c6466e82af021a143a2eccdaf1009175e2ac8200852b13042f582948bab16dc17d45cf864218ba2e3c3750516100a28ac51513de27ac1da89f68b8b3b4c4ee83b316a1170e2fd85c18b662e1a2dfc557028203ea2dec041022915de2bb8619070915de2bb8eae892b33ac24a42958be20a5431545ab8636015a1b9c3731ec116862e583d68b333b2408a433d867a12da2c8c3b3075e25b22c5cbbf1d91162630883390c5d01c63e9884100e21fa22bdc39b0aeb304471844bd88ba130c13080f1097914662fe845d0bed102619b80be8807044428c41238806048c2044571884e04e22b7cbeb10551466085802c83f307e459744b381e2045217cc4cb098d0a16142820b05f1116672481a11c610f0e09b84590a310be61e18459026e0be425945198a32164202cc0591cdd15ae27b85679e6603ea2afc631033a38a22aec0ab017606d22adc43f0b55155e76f862e8aa73b7c662453b8c0a323477f853b01f5154607d80090c5d153e0d184988a9b3d8c09c45438a72138c05f80db19f914f611a82008a7702ec2e944db89b61f1a1c9c0a90895022e06c808a856b0ad41c9434f856a0d3a19ec2b50679071615a81c482630ad409840a5856a029229cc2b5109514de15a8bf081270ad4049400f856a003a29ac2b51a49149e15a8ec28a1f0ad47674509856a1c4a27fc2b51a4d13b615a8d5689d30ad46bc44e5856a344a271c2b51a3902fe15a80be805b0ad4016445f856a117a26ec7370e59136e08287f489b30db441744d79592186c55a44c78b6e011a262cf251d7a12ea258ce69097d09de3078276892f3484315449588c633143c48c1e891b0f4c25d4487954629a2160c2c11d3d12165be84ba890313042104263843e2904131862c88db20e431e881a82e318ec236403f807e05c223ac3c306da11c4384873b1d4213f2236c63d119911a6013846c88cf068c07d44658b963232228c4af15b5007e26283d3003e3d0425d444d856a0cf4790802c888313042f885eb096e166c31541e79b02079c2cc8dba835306a4419443f856a143a215c5cd0c591086253860f0e7231fc6d0441d8b9236b20dfc5b3037d10661828150882f0384625440781de04b21fecb6302590fa61d68b2087c313fc729434b86960dba1e6c5b10b490f2e2fe84c90c4d0e761d68aec83970dac27d81ca8737130c69b4397872e06d21ccc5f50901020e18d80830b6e09021cbc31b0b6a3b2a15ac7730c7a1da20e1c4fb03850ace15a82b315590bd617a8b1c872b10b4315425784ae28145b68b7884cb168c2d482651e8509ce131827284af241412b89fa85fb3a7c724415d9c9a114417e824082b305640ae815b14f105660008159148d0e4e0348e4e81ab0e4c53280d514b50e4e06380c916810e3e1c1837f0b6637da1c4c8eb11e6135c4714385870a233c31a88d0870b18e431e890e87030d0c446430786260c1a03bc41107c610f4332807680c7018c02f806514a90d7622c88d6869f17dc19ec46b08d200b208dc11b0a510cc62c18dde865f1004686432d86d20fa2195c0a7015238a43184329871a0c22192c981140d0856189821518710c8e2168c0486430684181864486232bdc524822515f50bee2fe8c8885ef2dc459b858916d10bd615b8aba85e71f6408287fe85bb1df400040338066385a167c317055d0b2e031824518010b2606580c31485070e1b68e73012105ee19b8efa80970c4417982c905ba05ec165831b0626012c45f88e510f623d44788609093a236422b8105038623bc2c18283850618720e1c4fb119a15a41b581c308e9012e165831b05e60b2416e82cf11da21e4474849d11ae012c47388cb09f604142b4836b1cf9012e16782cb06260c6c16e88ed093a235c30488bd10f20bcc72e858306ca187416c804a859f0b74167863b11fd0b3e31d82cf093a236a167c2f306360c4c31d887d0c76041423987050e1a1afc34988c1026e1c5427684b085930b240bd863685930bec17982f505920c44167810506410b3e17b82cf0643127440f42f78c260bda188c17b0c7e3a5a17dc17b06260c4431f82fa862322fc31d88c085f718f446342f785b23a2a179c3170fe60c5c0bd88ae85930bd4309817b05960c5c18985810026127430e82d905e60bdc164863f11890b2617d8311059218fc48043118c7e248a17dc63f12250bce18b8313117a229c46582f30592235a17bc63f11590bd618d817b0f8a18fc3e842f38026239a174c60f06a235b41d042dd82f63a5216bc19d19890b4e00b8f4a82c33be4348816085070b64167417b8506126c24f82cb062e0c4c16982d705ba041431c860f0c5e0c7c431881908e604dc0bd42dd8c72214a16bc63910010b4e141849f06360c5c169863910e90b4e18b849f06361f04141849b05960c4c169863911050b4e169863911090b4e169863910ed0b4e167863905710b3e623847285070b2c18d8317062608843e2849f050622a4455428389360b3c40f863511d6041423987050d96230414181371d5a) (q (ReplayFast.packedGroup 6 0x1c0c2ff84b10206008c3468ba3085601b430885f709f21ab46f3856300d61b4a051c4ef0ad501b601184b10d1a3ac438181030856159430284a50c260a9c312856a80d718f4434890d0a2e1cac3858476804712c43818eb10bfe042c088866100da18440f682d5004601ac05180ad016e06d43d7846d05a6156c250836d053a18f43b6406d8962044408585ff00da181423c85f70ec610fa036ceb109621ddc3308703054e042c088843f0e06161412d8623005601b45c1820280db01b42d085a88cc312c423f805289631c0c15544998c1e118c07d862f09320684258418f83e6063c330466d82b22b3a142c6bb126a244445d8921114a22444928285119118b6336821b0c591c7e19d862e8e2b067431747138bba331405d8c1e8e1f040c2b2c56510e10dd602983751e0102e605c8636812313ec048442b9dea014a0e1c1030385085e10b8bbd08551c3679d8e5f0c59070e0e185658c7a23e447e88d30aca2372382c01d003617342e5821707ae16a20a8c151034218ba381c2ed0d5b3ac475b44bf89361634346858507421ab221cc3d5087108e62d882390b52169400e85a0887318bc19084be880710d421c42e78bfe0a1c173873500a6140c308861c86eb0dd420142978bfe0dec14b46ff85ba29f2364cc2f1c35029602085031e6e28f45dc80a50d911be630785ff05560abc2fa829304ca16346e345a38bde14c636280fa88af189466843718bfe0444085837083f318440cf8bbf03f1075e0eb8897113a115c44f447b8a22396a04cc43f013200b2168c11102160b520f6c611066e07b4168445f887e00b41af85a30b52173410b43718c4a188c1b88511005a17dc23d8ef286e3188c1b8835f0a62005468842d58c2210fc2fb82d503d2117a1cec77107391936735858919c6130419b8d19090911362668a37028a176c015801d089902e600f84c90882117425c864d0b0a02e42bdc11d18e63ccc78140b9873615ec64c80b90d6207cc100401f888234b400f8bc88de316bc5c346eb9e7a25ba1cec43f0a310db66fe8ae9076e0e72048c36d1cc2024207ec31701f909f60708cc91d3a09f2373cac112fe0eb456246e39c420fc425b46e1899e31c226cc83109b220d236bcee504f9191642b838d10cd0dee1bd864487330e6415546d59d0a09f4070840c816f338405b8ea68da7209c40f882b103a159441446bf932e1afc57046d18ae615a443643db997e0f6c13481fc8d972144286c63d103d0f46286809981320f42299c23f02ea011a0ddc1bb077637a44fc43e983b214cc1f44437886e081a11ccf070471096e103825b04051b2602985ad0a4e099230cc7710d6a186223bce3508ee2142363c6b1040d1b1605c80a707b50e962c2820686c713dc1d283628d7f0eb457146bb8c7a20b20d4c1a910351ae605481f28d6b00a426183d504c11ac605c80a704f90f6e13e8e80878721bc3ed885b10c62064435884507861fba1b1c3db06c516363078cba89fb13f4497858c8a9f17bc2fa854e87a30f4465e41c3922224c449981c312311ab635886ac856f10d45908abf056e2d3a358cc7d08951abe2d782e1087d1ab61be86868d130eb458342e387d2076421d82b705c61a22355c86906d62142074c47f1e0100364b78a0512ba264c4a38a0101d20032354caf107622bba1d4c6a907520eb41db8b608d532d7c4f183b116b91a9e60d84290bb90c461848947075a28e4000831102b629aa352c72719a62cea34fcded15260eb454c469d883e10544fb4695876e0ec45a246939bd625b2188ca75075a29da0ebc2a106220edc1d88b451666075c581431185422d1c4e681d7062115260148382865b1fa43f6832d0fc910e641c882f087220ca1d4c9e5075227a221bc54903f910d621a8865086e20fa338c693136914ce15b843b92f219c44be897a886b10d421d88428a63133c205452f8a5e14c42998b568a5f2c442978b1a8ab7112c21485370162156a349cb1107622c522d3c9f11c4627e2036c5a50b4e01b421f459980821662348c04107051a2615b868885c731ec17186c90caa327c52883b714ad1a3e1f78e6e8cff2cfc59e83ad13a10fa61f4867e8d1b00a400e81148d1732cc157468985c631ec363897518f22622343c25708d91a064d689b1075226aa33fc9bd136e0ea44dc43e987d20edc1d88b1e87d30fa4591451593a60ea44ea41af819606ba12bc51504ad19c61db83ad158517162e2867e83b307643388df513b90bee2d982fa8cff27845ad83b116a919f66b98c8c8cf73a7c31744c589821312339c929123e0e344814671969a0ea44ec466f96a62d62335c25f0ba519a63398643055d15962b281c28ccf181c1768e8a88af226c44c84571d4919962c48611098239b43158485085a0f64262802902991986134862c8caf01ac033823e84e717bc52082730c591936306864b883217da1aec8df06b919262da80468c8f209c31e88688c8b0dd428745cf9cae207a2c5c58b02290bce179885084b7096c0f944ff946e1792174c2e91d65078606181e08263008c09841b78be206da1b0c36109fd10662f785ce86e7068420c43618a0a0dca139c30104e503e616380f8816700dc059413d84da04f2098c01b0261034606889be801b064400641b786c206da1f0c60107c1190e0208cb286cf0d9c7478471123519065b78b7b075a) (ReplayFast.packedGroup 6 0xf40fe86b9010901b6664863080471c0c5d3806d00460c643818089011e3bf416785ef051609cc0c781fd0a6608d413c862f0676242c0d08f568113008c18c8f510111022e77f85d28113022401183190e06038c15340898112083c01183190bfe01b42dc862709a23afc25240898c6e008c18c8f510e06008c26683190bfe0abc153810d021217bc145818f0b7e184c044406d80da183c04680230e06022c0478efd059e043c14581030122083c6f380fd088e11b40c7837d005a028c48688650c7e0adc45940a38c7a1b4a045c02306323d4403680910046022c08484950aa61c0c2c6808d021a183c18c85ff054e17d42f9828b031e0294044862101460992044c627011205f2052c2d7037a03740fe408b8e06022c01140a387ae0d643078e490a9e03ea048c08d0c6d01b6046806d0949023601183191ea2008c38184cd089a17fc18c8ebf0116042408682a70bde0a2c2ab818f0112184c0be4089811207f2045c319055d01b60118703021d008e3818ba70045014630285f6808f182c10782870bfe04cc10b40238e06008c028808f062e3bf4023841900da04bc31b406d8bea183c2c6862f01f610e41d0854e808f014404780230e2601442d8808f062e1c0c77e85f304722e0c01182cf00da022c02381fd04f612fc31b4047893e1354023408b8e060242036c0b7093a01b2028c0230c1e1c0c2ff829b00a2022c052820f1bce1274236837d0ac6111c31680b9050e115c13b8107011a04cc346851103d61e5c5a181db014607dc0eb41078e061cd405cc0a500461c0c24e8107026602e2097c60f0932119c724410780461c0c15580e3851602e63078530814b014431b408b8e06022c01180510c6e12742c680a50e69022e01180b90b1a022c052c68d0742040c3818023014a038c36940fd97aa3922071c703004602941be846d00a2111c051c1b901460db2045c02300a21c0c31b808b0526392460f83210552153c3938d9081171c0c15786230046183c02880b90e0602940a881b906fa11b422385ff055617d42f9828b051a0994362818f173a04ac04540a58c1e17fc28185ad00a6029437c40b980a2204401140b78a06014c79b829680a3008c38180510e261774353855d1e3e3342028ceb10e06008c24f805105ce126c143800503860aaa028c023198a307c0d08dfb0c1e184c381849f1836126c2b586210c4a1b1c02887050d15028e1a281d8805b00b431e863f124d01ae31d88d911c2072c478402d91de18ec47b40238bfe008c016806b050e184433280a3094a18cc1af84bc814704bc035c02d00461c0c03580b70c0a028c2528633097a00ac22d818f017207f205bc0b70c6d02e6335862a816f01ac01684a70af638c2035c02d00d6083c30280a3094a0e6c22c85748147130405c406b8c6e1c0c0168419055500b601187030bfe00b40dc806b011e0a1c05b808d01fa083c6f3867d03f2111c0fb846d094a11fc0ec836d01c60a7421a80a305a903f60168636816f1c0c39a806b805a1294035802d03721c0c31b867d088e11b423f836d03b20a741a282d481470d0c19f8b4719920ea2035c703005a12a4302839d0c0a0b3c155828b031e07f46648e48805b008c38185ff005a03f4083860500d60a1c0fc81e9042e0aaa035c1070c0a0544381802d08da03f41be80230cfa17fc14d82fd0c26028c03581330b16063c131803d03b20db41a282e280d71c0c083860500d5022e0fe808b016d041e07e802d00461c0c2ff8107050e18440fc81e903fe085e346847a83ff041c097c7030e69041e75880fd005a1c3c75880230e060b3c14240fd8e06128401680fd00da3bf207ec023005a128475883c281230c5c334402d805a083c253402d89921924381802d1ea20a1c39a86110c46042c0cf81110216083c75885ff08f211fc2fb8b9b0a6a07dc3bd878d0f0207fc3d2402d8992083c01187031d6200b408581110eee14d404885f50bde171c287861306c50246758820f0eee04440858535054e188c23f8528805b132410787031d620aac1cc877706f5008e01182870e060244145828d005a045412d803d042e03f40fb827b0ac61a3421585ff0be617bc2cc812f01f602ec1d3846d0896041a10bc0230e060a1c14585a2820f0fa44038809101a072c4054091805a129401182870bde1c0c035c2af0c4a02e2016c023051a0a1c14585f30bde17d4381829b08de01ac20c861909861ad43b881b90c460c5c152839904c200b40c783651b360dec10183c1005e11b422385630d8a07f421a814d04da3b8c36b82d30b4a03042dd85df0e921d2c10b86fb0dda0cb41df8c670ca219d40488001044e2a22048c10703a219b2035c023050e0a2c2f787030bfe02440c7806b054a11f431385b1073a0f6c0fe8cc90e210e7605380fa86eb18f416ac63b10490b4e0dc829d0cda1f6210bc7490e961c94376851b0c8a0ef205bc31107d21f0a048c06b1d62008c3bb828b06ea1c0c036c2870516161412d406b80460a2c2f985ef0bea1c0c16782170bfe0abc311862504ca16941cc85cb1b8d008e38185ff004601ac03684b1020602dc6f386050ac6129414a85f708a61b4c31e885110d2210c048886c8173184c2b540b780d61c0c03684b11d621c3a036c0531e020aaa035c0230e063bf42ff87710cc212c40858111073a0b5430280b88047)))) (q (q (ReplayFast.packedGroup 6 0xe3a063c9b5008a017c6cc824f08fe03440638b0d16122bcc6df8c6307be055c0ad8bb91afa2b5204bc1ab1626025c58b41ab8182038406d8a4d01be2b740d38b1b0372057c54081bd06b238ac102409781be2b740dc80c101c22c2c06d8a4d136a057c54086550d36193c02280a7012e09241228b0d161207440d5815702b62b540788d7a83a3038458580df068e2b720afc6550d36057c60e41bd9622069c58d89b5008a036c52680e11616029c127864f0dbe194c0638b09037a120c58b82d5080e2aaa0dec391195e3c5c1a48b0f16260fb419141b983162c5a0d3c0e11616092c4da80db149a00c402f80df15ba030458b8423031631720b8c9b5162a19c41db8b97161d056616881bc8287136c418408d802602346d28e3b1eb617ac0a1831302b20cc414b818f04f208020acc2750659050e2fd85b5011a14ac7ad85f304ea38ec6d281d10026088428986270b860fe4200823f0c72050c19884aa8287008c08b81b9034e096c177815905e60a745388a7914e6258453d83bb0285056631e81170372392417483050c7605c40ac887a811b160c15e831301190af62c183390a06147401185fb05f617042da85050026132c19685070bd60ccc0c782ef057a1b3c11981fc86670ce4281851d0bf617042da801309963bcc283806b066606fa17dc58305f6012c25442fb8b060bec25543339cd608cc2c48333066e3b6c7148c6b0ba610b42148d10867334cc2c185fb0c6e1704196c04b094d074618d81d08653126c42d41ff83fe23f211ec3ed088e12841be41df803e16dc26585e70c3e178c25c862b0c5e068413581df0a1202047258f0301ba08f2190c7ff05b620aa07bc34d07ca03dc70f8074862f11fc72c43098c362b1a17acd3f0bc20602120c2410dfd0ade15b82f507660ebc4cf42f595da0eec4cd42b395720acc17a430385b2379a0bdc1790b1205ec05f42ed85760bba173c94d14a60ec452b42b78d522682115c2b707560ee44cd420b841608ac359858e85c715341cf42e18152029c19d42cb8a8e35ca063c0c705950b761d9857885af0c0c6a842d58cee1b7c244841f0efe3862169c3ef1d710b460ce8e48854b0a943f642cf9e3a3c92166c57109ed02960ac80a4856f2b9c1d98998855f0d7c73742a980321522153c0a9196d097612e8710854b18f43f042658146099214bc605052e1c7a0acc94702b20ec418442978176022a149ca6312a20eb4530429194c625441d88a64851b2a344b283ad15150a2e6b9862a850f19bc4ef413382662bfa142c429191909fe122884e84eb0ddc295424f9622107c58b402d804600b20e8c5fb049d022e0458c8c82b30564567815903a229ba139cb6b0b4e0ec41db8b6484db17e4185410b852a10641a7402d821600b2132c7d9062220e2016c02d06623ada131c06b1e0500b6016864684c318f441341bb83762dfa0e6c1cd1d66148a127c4d318d9090600082dd04522a1211cc48f0599089e34f869283830ff45df812c805b043c66c802c80ff02a42d7801f00fe0f4c048402d85b2043c3058de708da160401681c1044e18f40c48820844f18f441441c186d621b40e08858805b043c016837509421432016c10f10a220ac250802c842f0dac1c3410f821e21c408786ba841f0dac0e041ff8c7a24ca0e0c38d0c022eec384872f038218aa062cba5018a102a0fccb03160a0ec434041ed858a07f20e0c5bb038101ae2c4861100d507a600b802507063bca0efc4cb1de2093c05f41db804e0a440f48b2e83230644552819515b106460c68191156d050626983d3028212ea0ebc5fd08ba0a5432541cb86d213620e1c5c9183506de21681b6831315cc0e5415183be0dca0a6c5d30c5e10b42f68ec48267269c1d68b00825f3d8c1af41118a4e0cf2064c62b19ea368a03bc0c900ed043e011810a821b185c26082750211042e31a856e821313046d041079e660532081c09303f903f608286c11a75038e39e8c9e81731894120409f80fa398a047c5450aaa1a1a044c469178101ee19c840880d7142419b862e808f17342e580be8047008c33386ac80471ab466c8022805b18fc43240238d5a0bb45d386ad005a0c640c48023005a134c18c86ad0bfe31c429d402d805a01ac03d8089008e1292044c6ad0c160a1c04782ed041e008c0858b2f03d20dc40c4407b8d5a01ec03540478d5a0bb403584a1005a1934023873480d71ab429d802d80d6129403586ad05da00b414380230b5e17fc26782e105a21ab4016807b85da1cd2035c6ad041e11b433e82ed005a0a1c0f6860b011e0ac401185af0bfe139c26584a10b122b4c284812308b602fc0608735025204cc20386d5081a10ec0ec8049178601ec1b6845f01ca0e02024cb470d2a1452016c0230d5a0bb41078de70ac611b40448317013e175402482f904fe00b405c835d00d6238c1c4848b11f502e664685bb0c7a18fc49488b7122a19cc27d860308aa3152044c0230bfe022437886e10949022601183d10d5a0bb430285af0bfe02242fa85f3051609941e9870d1aaa173472486c5067502de3e988670652215a044c6250d5a181401185ff01121294258810b022211e435785f6811318943568605004616bc176820f0bfe128400f84b1025204cc5d180890bee102c2cd8c8c814b1f64051c63d0f8902462848ba0811b170c31b40899d0a) (q (ReplayFast.packedGroup 6 0xee27180358c5609ac317403187fe013469f402781ce12247038e18802310941ac8e690f06361c34783f10189001e01d8007127a009c01a8011161e010423f83510b7a30f477a80f3099616cc0628f650a022bd2008c045000e26d401a8a4d0062030c2738011162a13d456e8b170316012c589841b069a0f9402a8ad500c206bc032805d0de90196589803b078a12b404e81a1161a0d043588b0a80c31a6402ec653193d01560ad80f68097001c013803b174a126c0a54011936a057c008404580aa2c4c0228b15004e001c01d89b5174a012c24d8b17082a00443218b0e80ab011458a8221000e00ec4da8035149a00c401384e7082201dc00883bb161e2c64020847f0b7a03d461e40458442025c003803b136a00d45268031004e139c49e84f509de109c56e8b17009a062c6538e211a3e056c0258ad5174a2e44078835b02a500d604b8007007626d449e8e89010e16dc5798035008a2c5427a83f31c422b7458b8b13046608bc065818b083601945858b09048a3172022c007012e00ec04384cb1d12009c2188045093611fc0e44045800e025c01d808709963a242638116804f001c4da84e71622011458a86710826033c0088b0f08fe01541ef843d004e1c0202ac011161e033c01d800709ce025c6868ef5149a0d4c1268b130cb20f8c0cd4045808a2c3c01d8209149a11fc0208007162e13d456e84ef01d212cc08a83ed15aa3d4c589815b095e1f3a022c00709ea2b7458b89b50196093c58883ad006e015432786df05aa32bc555848301de3c8c2c4812c802300ec00384e700222d2c616875a807700ec526816f15ba05ac56a818502e600f40ab8007008a26d4273893d019606b434c865315e60b945858b891c41011601d8a4d02de368c003403b800e01146d1805d15aa05b40228add136a030c01d8b0f000e055c2738097127a11fc7108b1707f6062c6ac837d035a2c4428985210d32112c58c85770e6210a429782dc80bb011456e89b50062030c01d8b0f00de001c266815709ce04d402e817d0d2e0c6432e807507be064a022c9b5006200ec587804102ae001c0b281b115aa01145558c751abe13d458a8171018e01841ef8d40818f124c338404589ea03ac0c689b50186011402f8b1501a219dc06681210826104424180c71621034658a89b50062030c32d864f1ac601d41268b1307be19c41a98d41174903360c686770d061c8c5f0813b04860c9c15882f106762c3201dc03b018626d201dc03b06ca001c0ab84e7012e2c5c4da8cc3162a13d456e818b035a1a6434b86530cba093403a8d9907be3562030c24d01863302013cc491369004604b83df07ce021c52640078022025c0038b0f136a018456e84a50906009c58a8b4b0c9e1b7c33b82531622124c55581e303562b52013c0270022018456e84a50906001c5878097136a00dc5ca8b11019a193c36f824f195d0186013806103521f1a030c9b5000e2c3c0ab80e5162a01846618a4c80c303440ab817302d605d456a8061030a20e40698097127a26d4022803716962dd432786550d3606b42198723048609bc6728b0a81cb025c4da80cb02362b54072813f0c9e1b64223844f04762c5c2138b1316220f7c777413f800e2c3c4da8037004e0152072c007161e26d401b815701c9046e0038b0f136a00dc0ab816b01cb293407280750cbe194c013824c81cb025c1ef83e508920a9c29b8b12804f001c587809701a236645ca8b14800f00442528007088e069a003c0e5002226d40038b1507f601045c68e58800f009c58883b1000e2b7458b84eb1065001e0138b1109061b945d580cf0762104c07280410022001c08a86e902de19641268a4c800f0f7c0138b110082004404b8f1707222c4c0038d3d00aa293432881ab0cba2b5403a81e302ae230c55540e581ca004415484ab127a18240f58ec881cb004425240278082004449e8c3d06a20dfc1ef811b15aa06e42de802701ca03cc0778aab027e140457a8ec90c0e128a09fc18d06a21c9c1d183a1190a1a945898483017a103c58b81e3095e19e434286f3027e0f24178821f1b2d03d607a80f306a224f428e8541037a3b220dcc01100820d441bf8c3d09a636540dc8011008230f40e881eb8a3a080a0e8c041187a0d441bf85b3127a3b24292854b037b12441d141b9802201041a885db0231046e0088041187a01a4078853506a20dfc2d9811b09a605ac2bf8f648237010461e835106fe16cc011811a83570594712401180222c5423f8b0f01a211b20d3c4031629004622383df08de11fc4da8b0f006e00440d38b111b320d2c36e8659019b093402a8a4d019a13cc58541a7884e2f4a008cb0f136a025c56e8011172a3662008c0cb006e015432786510cee1b6c1a5836f16220d240088427073e120c2498747155505c64da80310082120c218835506ae0d4c1a881eb16262c443388d0b1769057e20a8b168297008c08b40c7974a2c4a04bc46d012e2c540638b19077626d2063c0c7012e02ac0a5854702e1052e06380ab02962c3c5cb854b0c55052e04b8b1501a30edc4da40c78ce2025e06d8a4d136a327c0d38b1b136a037c56e80db149a038458580c1015602a432786510ca61b6432e80970372057c5408b17018e034458783b91632151c71587270ba60d24589858707ca106c1e340d188fe2e641a8814b0082) (ReplayFast.packedGroup 6 0x16142e9842118de3ac4029849b1b1607fc11b882d10b621c441d87ef071a09c4717406580460bbc0238005007a3c0c51b84c1020601460538421044603b41cd40478c62338c31585ed1e4a3234023802305de28dc01e8f03003e06841018417040d011e0238c8d0b09011e6468ce30c6218ac2f68f251a8a130425b803d1e06007c0028f1501ca108200fc4c1084a10a424b4005807a3c0c2608f53000a011c00f80510296041c7184051800a014422e814a80a3011c2208005083201942fc805080cb13040368047096e16540328005007a3c0c00f8a371cf6024c2e68e6d08823d4c0668113003636d40f98eb480db011c2208005083200f47818c8d19c618ac31880230bda3c946a281a11e2a16941e6811d0c4609f405e4047800a00f478184c1008e110c01f85ed0bc63c94371806d0c62068417f811c80db00f478180470886022c0118a3700d6001467b80d104d20bbc0fe4047800a00f478180470c5610a401f40479e0613042f684b70046016201fc035015d001601e8f03098200142f685e31e1e12dc792842502da1b8c72a8047007e00f478184c10bda12dc212862907260532023cf03084a165401fc32b0895001601e8f03098228dc01a862b007e12dc792878902da1424064872707aa165475f8c97079617ec00285851dea11b449b8941075a24fa01fc03d1e0618ac21480350c5e055c2608a370bce17c42fa845d08c6026c01f816d034205ac0a38d390a12024c05f80fb01921874060802d0b0e165c61c846d094e008c17a802f05d619fc1498133027a01cc32d8c090422270a01fc5f508c6179c04d845d0be200f4781862b006a18bc0ab84c11ea6139c25d80c919f2079c1e985951d7e0c6418d817304a200fc05382e10c3a00b41fe8119094e00bc23682eb03221afc33f8293027a329a01fc035007a3c0c26084bb0a6e18ac01e8f03085200d40648141089500f651b84c1007e00f40b28f25097617b41ca803a807b130401e85ed096e183c797803f008e018c0118f5309ea043c177831703b20e1201ec03f004613047a980350c56157408b831703ae00f42e940638942052a023c03f0b1239b408e8e31029500fe51b803f0c2239b402380630076106408684a708ba075c28c82cf003e384c5df4063807e011c671842d0186012667384a6808f00fc308803509ea39ac6718e6d0b1228dc26084a1093e19f402484410b96011c03f803b09d2139420c848519f2165464b8063041a1a1a031c61b0556013e11b831c8093130424f803f0c2200d427a8e6b19c639b432685d3028a10b425d84b702d2059c2fa8049173e0bac6ef82ad165d01266ef84c1192e338c30880350ba610b425b85f50b12127c736864d028a04b4207867d005a158c30d8b2f01aa393411b8049066216e2024c4c1096e17d40ab84a10bf2139c25683df0b8610142368ca5050e0a4401780750cb61b6438b84e1032a135c12a8ab2807f00fc02480631c9218c431785ed1e4a066451b80471d62130425b804f198a351c1e085bb004611b4002858500da0bbc159406d83fe22c445d88b507c2137427e40638092331431785ed098212dc7978e49004600fc06f810f05de11b42c285c4809300fc03684c109ce067403b80ab018206cc06f80d705c21064738812b01b217e430284a1093e323433e808b08da1adc2c3801f088208541be85f704ae012421d82730c360a2403183050b3e12ea031c195095a018c25a821301ce028434e84150d3e299c4e682250f15028610984e10e321c7434280a1048a2b5c1738dc5150d039e0ca841f09121384755871b048a2ffc4e682530762271a031c06316e6138438d87190e3a194c37980a1048a0b9c4e6818700722ce407f89ca81b3008c05ec2ef074901de0ce8a37017a003c135842d00ee0cea05ec19d007e01b405e8267191a008c1778585040902f631585ed1e4a28dc05e80be80db28dc06e806d1216067427480d90c563c3c0da40d9833a10b403bcd81036901b606e84c10c5e18c42f6825f096e10b406c403f898200fc06e806d00ae0c4c485863104be16ac2ae80d880db32fc036403f898200fc25d84b7033217b431780fb006a18ac6a2814718de15742e9403f807e18c431585ed1e4a351478a80bd00ee0396749839a817b02f42ae81470abd01de01f8c8d090100fe1e08a37085a33e401f84e30ba6140c2ca80d901ae01dc2c1852480ef3ac4260801f046e108401182ef07360d94103856300ed036651b82b5001e2f24792403f99f210b426080350b9a09ac2f685ef1e4a00fc2d583071e3a00a404683d8807f10b401a85ed1e4a3bfc2e685eb0bde09a467c84c1007e391c240403f804613042e185b302d20c74738803f01b21ecc294403f807e14a206cca37098206fc1bc81d3022101de0ff8077108a0ca4438883b170209641f540d38faa0c4441b40d1803e174a067c76f15dd033678184c11cce129c21081c31cdd031e5778aeb075a2682061c42d044500f66ce845d073600f4687404180821fca05ac143024a0e343e6409d953e2a741dd896a810f18bc07c85f680ef211479887da80df036410040658bfe376a025c04b0ff5018642a885f109221840c4885c80bb0ed44b3404b805a012a018c17d016a036c01840558606043a025c80d05b620a2022c321101d00f601e80f102d6044a020c63d0ffd))) (q (ReplayFast.packedGroup 6 0x2a5a001ca37000a36b40bc8101083a17440118011006a106401d80030bfa1174718822307363a1c0d083f707ea35d405f82ff063a007c0cb40039d6200ec01a80110006008c0028dad0b76174420e810102f228dc01e8f25026a068405f8509003e3c0c0d284e5021e0ae400c804f063a086c2e180490482225444981611145013e0018a37000a36b408085d100763c940d08509021e130425b8035083200440118e6d05fe0bbc49d8d75011d006601a8003004600ec15c810f0022130400c8e6d038e0bbc49d40198076130401e84b7079e001420e8dad0ba228dc0808f25034214240bc8f0309ca16dc08f80350832183416780fb03be006416f8ca4809321dc43f889110ea223c445887304e20754105403d8006118c253403b8076339c00280350c1a075c00184a6807700140bc841d098a040430680350cca068407d82ff1d6235140eb8295083200440018023061a043c15c8c83127500d60088003000a36b42e8841d020205e43068a370982051427f803b1bba00d42fa84b71e4a1e243d985bf0a120e6c1638e691c0a129a01ac011000a183451b81790076377427f8035007a01ac1f98550807b00d400284ff002236b42e8841d020205e43068a37098a0abc0d0861f0a8500d60018223009100462608f53004600146d68011062e00f40278419022e17f422e8035011d013e01e80110006001424a84ff006a1174253403d802213047a98023000a183411184bb022e051c2df4035804600146d685d1083a04043068a371e4a068407d85091a560162008c0051b5a174451b85891cda004428480350006008c002841d1cce129c7378ce6806b001420e8dad0ba2162451b8e6d00221424332815708da0a540bd80db09ea007c060802d0562000c01181010c1a14b42fe845d0936088c23f8519010e073c5d282ed058a1afc04b867f05262b94123805f0316079435086a3083e19744ed81e11661004601180051e0613fc6398e31022d000e00181270009000e0028179146e127c30685f9006a00ec20c81391b5a174400880bf09ca04040e2801f094210740318e3f0c36008c01e8295098a17dc6a284b5046e013c3c580010fc61bac04e87e507c6000c4b6403d800a13046d6841d094228dc0bc85d1002202fc00f80350c1a00ec08081c509ca106424f85f90272018c30a8e3f0c36008c2858e71038e0d8410c846d04020a3c229803d0017002c12087f90ae60bca01ec7e90fd61f9c6d387ec806b00142c0800502f210746d685d1002228dc7818509098a0a54260849f0bf204043068de7006a05140a385bf05760afc1668560806b001400885f9146e130424f860d1b5a17447818509052a05e420e84c5017e036c00f84a10202106433285f7059a3514011814b08a6142c085823700860d9401a803d009f01c4120403f8c7a173a01ec05500821f7c07e87e6806b08dc3df824101460bca00fc0dd01c23c0a008c005094217e46d681010c1a28dc26080a705a23c0c0d08f331e4a12ec2f885f51b1603b4169801104a20c2c17c822d061e045c03f4011800a029c1688f03098204040d084bb01da3ccc1f8846d0bf20b4c6c583c11e4a11ac1ef841d0022068c73d8183094236b42dd84e7095a007c01a815704da058c10d8119005e10dc30d803d045600fc3738149009e01e451783b31289013e32f865b0ca61c5c26f84e107162af44bd8d03156100fe70a82a1007e01e432d86831e8a011e4c683ab131d00fe4aa83ab12ad00f6005803d0e321a1432e8079147e3d14518403d8c82137c27083250716033c70a8308806b0014080841d1b5a16ec25084c11cf6068479284bb05a23c0c0088f3307e20f046c580a701da17e4169814b003f382423681a105a20024188801f0ac61f4c3e582170fad007e0f8802302ba013a002c0351c9200f426086051e06007c045806500da01dc00282ff05d603ea002c035007a01dc30d84c11e0600142508a37093e007c045803f1c9201940238eff0a1202fc036807508da036c06085f90c0a0ff433e8c970a863b1c2ca802300a201c6179863d0b9e1fca028c37d00020144368807080ef00d4250803d1dfe3c0c51b84c11c92007c04580650a12001424f8047017e01b403a837d08da036c2fc867d0046010403b8c970a863b1c2ca84851cda026c050828d00020b6c2ec40a18c7a0bca04dc5cf0da501de01e803509823c0c00284a1146e127c00f808b007e39240328eff0a1202fc036807506fa036c2fc860505fe03ec0ed807700ff010c1a74077807a3c0c51b801f006a1304724808b00ca011c049806d0c0a0bfc0f680fa80eb181472485ad192e0bfc19880fa80db011c01a803d1e06007c04584c1097616540028a371dfe392403280bf01b6142401f849f0cfa12840368583078205dc33e8431047a11b405b80d306221bf43e4406d841a01b4236407380e6220444340738ad215b4444406d862205dc132406583421234799405192de2a5c2438a9b01662a7a01fc03d1e06007c2f58441007d00d60118047007a3c0c51b80510b121844735826301260a5401a84a70a320bb40f64035807a3c0c2c48a370c2200d413182951cd639b400f8005098209dc08485430c3e08e2028c023008e001401e8f03146e1304177806500a2024c103406580ca011c1348b8300460bbc087803d1e06007c21884c103ee) (q (ReplayFast.packedGroup 6 0x27c1b388408027181400884ef09ea02e400981808013008c2508605191a10a400881570c5e0c7c77f84f508da127c000800300ee139c222800900ce30fc6c583ff00d6142460b80750306023c02480e7002a008401a801706d6098435540219c12014c04540179bce158c0118041000601dc01a84710e121ca46f88646802b0f7c011804105b2186c00a803b002e032c0d6869b0caa1bdc6338033006e2a4435e8a8f1dde2a5200bc017064a27cc42b836b108d005e00b8021095e011a010c09313f1005e4f683ab13e900562d98e09043a022a004c177001201a42844013862a1542008c0110942008c0208013007e0bca009c0230082015400982a300ca39b4401863d101d004e00184a100ee1b0c38584730d950046646800104a2128430d8605093e16040018011005a03ba008c605191a008c00084a10c36127c16580110b0211b4001867f051a1d9c3c5801303fa010c044806b0171004e00a8293045204ca008c6050c5e12840008003172600440018b93000230fc3028c8d08523bfc31784a10046160c2c0837d0706022c1fd801701be024419a831c80233234214860500560094014801d06aa0d5c2c1858106fa022c1fd80cf0131003e0018605011e39e400f85e9029d00363fc803d05e61ff42b9838708a22dba000c01304f6004c0008c8d0006128424f84cb099a13c427786050c5e003c217846508b605e420780bb001a160c028400d8c0a18bc01184cd022e132c310846d1bce377c15b82570376025c16081f51a1a0df45dc818b05e604943f88eeb1cf215b401380b5005e00340ee82c900d9003e6468023022e1884312865708da013c30280bf00f60cd40738011047e01fc2ce82c306fa089c007805e802311b419780d4801f020c0314001801e000411a8233016d003e05880bb00f2003c27b831b0ab90006250800100220094250801706fe127c1cf802300420464056812d08da39742258687044e16043b380e9007100462db808d0139000624f804f0c0a02fc030858909ee023c317800f08620134225833506360314046822100ae0d9407580230942045c1ef846d000601dc2b18035002211cc000870901c61bba02bc0230942045c24f82fd08da0884001860519de0c4404d8f5900b6036c30d801100ad016e039846c80af0a3402087c505b61f0a007cc8d0c0a18bc05b85b701c2015c02d800f009a13da02dcc8d0c0a127c05d8179085210bc028c0e5007312841be846d093e021c34382d9005a07dc1f480351162202c4068b851011004e001805d0146127c0098c8d08da128401c8429085e13dc02d80a106fa03ca01cc28100ba181411b849f0026128477f862f000601f403d833500fe3d640448c9303f900d625086ca80271284055805d093e08dc0018013007200d41be844500b6323201cc6050cfa03b40698581024e0c0410084610e2100d602e80a3093e1284009846d046e000c03b86050046139c07984f5088a18bc0a88035022e0c4401c85810f321f5c3e987cb08ea1f2201cc023022e0c4464680ab014e02a411086050116014404a80d7067600b417582930d7e064401c8ca680fb02fc2768ea880bb11b402e8c8d09de127c26584c90006004c1be80f30cfa151c2eb405d8502000c302849f094211b4040801306fa02e402e805901e601f418d867d016e16040bc80af0a79017604084a1093e004c1be846d000602e402e80f302f219f2009c0030c0a160c19880130112080202ec023022e11b41be80f30cfa2e9407685811c1602cc10082311ace03d4002c0050f0a01744b64005800a25ba07ac7f905e600f43fe857305ed03ce302808704ae0b64016858101df02240fe40ed8c0a008c33e812701cd03560438063044e020e14f804081030a0411080d50106020404680ed05a206d2076c4a1093e000c30280eb0c3616040fe808900d613da075c4a1000601dc30280230082012400882830d95036e01184a1022e000c03b8605008201240088283090e211a008c04109421fe400882f28173036c142844a8147188405c409b8146026a044c0a3011103a60518ec080ff028c03f40e781460b8a072c0a3038103860518ec681bf028c37840dd81461b2206cc0a30245035e05183fc81ab028c0e340d3814604e2068c0a30251033e0518778819b028c79d40c981463b22063c0a31c41030e0518ce0817b028c2fb40b78146189a059c0a31a3d02be0f780be814717e435640a185a20e5c0ac40978dd6164404b409f8a1a245a04ec4cb03d10226044818e810f021c12b409b804604bc1ee4097953225a41dd8a9a81270ecc1d589f080db01b462e408f83423922043c61b03b101fe0e78469043d01e60498c8c80ef218431e882280eb0c54765402796522ab456f8b2515062c9c0ca84eb004d01b63b5863d0ee901960208c0f0091018e0fc8681076e1a22030c4e90c5d017e12b81fb03b1016638a84f680a316742e9404f84be0972025c63d10050126409863d102d0046152849f0bf2132c0e3846d0ae60a6c302826d00221604250812702f2045c33d82e30c7a20842e78486802317e426581c708da127c13680030c0a144c2508061002218f4024882080230a6c40a804b109a00443ea4049841e207a01ec1cb0ff100ee11580c6806b0c6c04f401f8006155a00cc1a105ad004608281371e261af2002caa1076e) (ReplayFast.packedGroup 5 0x1ab474c800b0b06000402a849f1dfe3234003846d0942008c0438e8d085e0094733853900e20012000c00b093e001c23684a10002008c001862109961334278857d1772064c6cd800f0cfa0292001c00b0b06181424f8009191a18bc77f800708da12840008003004613dc02c8b9f0c2600345dc81930402359c044809702f214042bf84e501ba188c00c817f00e1003623680231b8216cc08b8df7039a01c404b400b8026002477f8c8d0c0a18bc003846d093e12840008003004600340aa837d0996326c27b8059173e08046b380890262025c0bc8f590bca08643c584e500150036009805500121814003846d093e1284011800d099a368c30983151d76179433e8086801b004c02a8c8d000e11b424f80010c0a0034043828b1d1a156400e806f010900362508023022e004c0048c8d0b761814317800708da127c0018077002a0a2c5d28e8d00223d642028029066a053c0068004802b004c00386868027127c00482fd191a001c23684a100061814011861b05961604044801309ee132c1be80148027000c30d84a10c0a002424f8581011218bc0008012802b021c1f4804b0089004621780e680130bac64680151bce14fc2f9849f0c0a18bc004800708da1284001833103b600440fb80f306ae0df428884cb0b26166c06c4011802a17cc24f84a1033e0aa40084015893e1814317800709420004001801105d60cc41be82a90996037427b82c500272e7c0fe4011805a001c236849f0c0a18bc6468087001318141658e8d1bce0aec061400788da127c250800100061814011862f191a094400481171cce055c5c88ba30026033400882b1005a005406480bd1cb23a8c08c82bb058a00bc149867f1386198c00340158026004409380090942008c7338c8d0852000c24f8ba30026004400a8691005a18143178001019a2e4408b815704a213bc236808b0b0e164c2cd80c702e6102c22580c105d60a4c099867f04fe270a00ac5f305be140c04540138006002424f84a10046399c5d18117191a10a477f86050c5e13bc27a8001066a0c5403a8ad10062142400c80bd0b26022c28085b88023000c004849f0942008c7338ba3191a10a4302862f0002033400885f3002603445c9851f0afa31bc04540138046045c214862f09de13d400980f1036e00543118030802b13bc063817305c2102c22540138046045c00f8ea31eae06dc20585668023032405e811900360a62004c00900020a92004c011191a10a4302862f063e13bc27a846d093e1284001802300820024009802d1cda012405c818102ee188c09a801f17662fec36681d50e0e00545dc8020802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23599 : (runProg 6 (evenMask 217) (s23599,get4 s23599 0) p23599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h82 h84 h96 h100 h108 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4797 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),(R Z6872 u68 68),(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,Z1968,(R u57 Z3032 57)⟩,⟨⟨Z289,(R Z4997 u100 100),Z289,Z289⟩,⟨(R u57 Z1239 57),Z7097,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2187,Z3430⟩,⟨⟨Z436,(R Z5680 u100 100),Z436,Z436⟩,⟨Z1484,(R Z7524 u82 82),Z1484,Z1484⟩,(R u121 Z2535 121),Z3691⟩,⟨⟨Z704,(R Z6762 u68 68),Z704,Z704⟩,(R Z1761 u100 100),(R u84 Z2701 84),Z4248⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z6896,Z1076,Z1076⟩,(R u7 Z1996 7),(R u126 Z3207 126)⟩,⟨⟨(R u7 Z317 7),(R Z5245 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7165,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u108 Z2280 108),Z3498⟩,⟨⟨(R Z515 u12 12),(R Z5814 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,Z7607,Z1554,Z1554⟩,Z2598,Z3757⟩,⟨⟨(R u71 Z745 71),(R Z6791 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1814 u100 100),Z2764,Z4532⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4853 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u82 82),Z6938,(R Z1128 u82 82),(R Z1128 u82 82)⟩,Z2055,Z3317⟩,⟨⟨Z334,(R (R Z5518 u96 96) u120 120),Z334,Z334⟩,⟨Z1373,(R Z7269 u111 111),Z1373,Z1373⟩,(R u126 Z2377 126),Z3568⟩,⟨⟨Z629,Z6646,Z629,Z629⟩,⟨Z1614,Z7692,Z1614,Z1614⟩,Z2642,Z3822⟩,⟨⟨Z811,(R Z6818 u68 68),Z811,Z811⟩,Z1871,(R Z2847 u63 63),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6993,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2119 121),Z3376⟩,⟨⟨(R u71 Z370 71),(R Z5618 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1407,Z7445,Z1407,Z1407⟩,(R Z2425 u63 63),Z3644⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6733 u68 68),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z7777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,Z3881⟩,⟨⟨(R Z940 u20 20),(R Z6846 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1925,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4771 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4804 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z6884,Z1023,Z1023⟩,Z1974,(R u121 Z3047 121)⟩,⟨⟨Z296,(R Z5044 u120 120),Z296,Z296⟩,⟨(R u121 Z1268 121),Z7113,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2207,Z3446⟩,⟨⟨Z472,(R Z5696 u100 100),Z472,Z472⟩,⟨(R Z1496 u125 125),Z7568,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2544 121),Z3712⟩,⟨⟨(R u7 Z713 7),(R Z6767 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1765,Z2735,Z4308⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z6903 u82 82),Z1088,Z1088⟩,(R u71 Z2013 71),(R u127 Z3255 127)⟩,⟨⟨(R u71 Z321 71),(R (R Z5349 u96 96) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1337,(R Z7204 u82 82),Z1337,Z1337⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3505⟩,⟨⟨Z538,(R Z5844 u120 120),Z538,Z538⟩,⟨Z1574,(R Z7630 u111 111),Z1574,Z1574⟩,(R Z2611 u82 82),Z3780⟩,⟨⟨Z774,(R (R Z6797 u68 68) u82 82),Z774,Z774⟩,Z1819,(R Z2770 u125 125),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4860 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6954 u82 82),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2078 u100 100),Z3322⟩,⟨⟨(R u7 Z338 7),(R Z5584 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z7281,Z1384,Z1384⟩,(R u126 Z2386 126),Z3585⟩,⟨⟨Z641,(R Z6716 u68 68),Z641,Z641⟩,⟨Z1659,Z7713,Z1659,Z1659⟩,Z2646,Z3827⟩,⟨⟨(R u65 Z849 65),(R Z6822 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1895,(R u127 Z2862 127),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z7051,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2126 121),Z3384⟩,⟨⟨(R u1 Z392 1),(R Z5627 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1424,Z7463,Z1424,Z1424⟩,(R u64 Z2462 64),Z3651⟩,⟨⟨Z681,(R Z6741 u68 68),Z681,Z681⟩,⟨Z1724,Z7806,Z1724,Z1724⟩,Z2669,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨(R u84 Z945 84),(R Z6851 u68 68),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2953 121),(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4811 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,Z6888,Z1046,Z1046⟩,(R u7 Z1981 7),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z305 7),(R Z5054 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z7146,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2223 108),Z3454⟩,⟨⟨Z486,(R Z5750 u120 120),Z486,Z486⟩,⟨(R u126 Z1533 126),Z7590,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2556,Z3733⟩,⟨⟨(R u7 Z720 7),(R Z6773 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1787,(R (R Z2744 u54 54) u61 61),(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z6915,Z1112,Z1112⟩,Z2030,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z5439 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z7241,Z1341,Z1341⟩,(R (R Z2318 u46 46) u61 61),Z3524⟩,⟨⟨(R Z544 u76 76),(R Z5860 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1578 u63 63),Z7645,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2620,Z3795⟩,⟨⟨Z788,(R (R Z6801 u68 68) u82 82),Z788,Z788⟩,Z1825,(R u126 Z2807 126),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z6974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2082 u100 100) u120 120),Z3352⟩,⟨⟨(R u7 Z342 7),(R (R Z5596 u96 96) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,(R Z7308 u82 82),Z1389,Z1389⟩,(R u126 Z2393 126),Z3606⟩,⟨⟨Z649,(R Z6721 u68 68),Z649,Z649⟩,⟨(R u65 Z1689 65),Z7749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2652,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z6829 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1903,(R u127 Z2869 127),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4901 u12 12) u76 76) u120 120),Z267,Z267⟩,⟨Z1197,(R Z7068 u82 82),Z1197,Z1197⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3390⟩,⟨⟨(R u65 Z418 65),(R Z5633 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z7481,Z1447,Z1447⟩,(R u108 Z2493 108),Z3661⟩,⟨⟨Z692,(R (R Z6750 u68 68) u82 82),Z692,Z692⟩,⟨Z1743,Z7817,Z1743,Z1743⟩,Z2677,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u84 Z952 84),(R (R Z6860 u68 68) u111 111),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1953,(R u121 Z2961 121),(R (R Z4784 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4824 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,Z6892,Z1072,Z1072⟩,(R u7 Z1990 7),Z3071⟩,⟨⟨(R u7 Z312 7),(R Z5237 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1282,Z7153,Z1282,Z1282⟩,(R Z2241 u111 111),Z3471⟩,⟨⟨(R Z490 u76 76),(R Z5786 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1545 126),Z7595,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2585 u54 54) u58 58),Z3752⟩,⟨⟨(R u71 Z733 71),(R Z6785 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1803,Z2755,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u82 82),Z6924,(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2044,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z330 71),(R Z5503 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z7255,Z1358,Z1358⟩,(R (R Z2344 u111 111) u125 125),Z3547⟩,⟨⟨Z615,Z6030,Z615,Z615⟩,⟨(R u127 Z1598 127),Z7667,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2633,Z3805⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z6811 u68 68),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1834,(R Z2821 u120 120),Z4704⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4873 u12 12) u76 76) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),Z6980,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2095 57),Z3359⟩,⟨⟨(R u71 Z363 71),(R Z5610 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1394,(R Z7359 u111 111),Z1394,Z1394⟩,Z2408,Z3620⟩,⟨⟨Z653,(R Z6725 u68 68),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z7760 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3861⟩,⟨⟨(R Z887 u20 20),(R Z6840 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1920,Z2888,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z272,(R Z4983 u96 96),Z272,Z272⟩,⟨(R u84 Z1209 84),Z7077,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u108 Z2166 108),Z3424⟩,⟨⟨(R u65 Z427 65),(R Z5641 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7510 u82 82),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2507,Z3670⟩,⟨⟨Z700,(R Z6756 u68 68),Z700,Z700⟩,⟨Z1757,Z7825,Z1757,Z1757⟩,(R Z2690 u20 20),(R Z4112 u120 120)⟩,⟨⟨(R u84 Z1005 84),(R (R Z6866 u68 68) u111 111),(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z1961,(R u126 (R u121 Z2992 121) 126),(R (R Z4793 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z6875 u68 68) u111 111),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,Z1971,(R u57 Z3033 57)⟩,⟨⟨Z293,Z5019,Z293,Z293⟩,⟨(R u57 Z1242 57),Z7105,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2189,Z3441⟩,⟨⟨Z440,(R (R Z5690 u100 100) u120 120),Z440,Z440⟩,⟨Z1485,(R Z7539 u82 82),Z1485,Z1485⟩,(R u121 Z2538 121),Z3696⟩,⟨⟨Z705,(R Z6764 u68 68),Z705,Z705⟩,(R Z1762 u100 100),(R u84 Z2707 84),(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z6898 u111 111),Z1077,Z1077⟩,(R u7 Z1997 7),(R u126 Z3208 126)⟩,⟨⟨(R u71 Z318 71),Z5275,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7170 u111 111),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u108 (R Z2289 u100 100) 108),Z3500⟩,⟨⟨(R Z518 u12 12),Z5817,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1556,Z7613,Z1556,Z1556⟩,Z2607,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R Z6794 u68 68) u82 82),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1815 u100 100),(R Z2766 u125 125),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1129,Z6939,Z1129,Z1129⟩,Z2058,Z3318⟩,⟨⟨(R u7 Z335 7),(R Z5519 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z7273,Z1375,Z1375⟩,(R u126 Z2380 126),Z3569⟩,⟨⟨Z631,(R Z6713 u68 68),Z631,Z631⟩,⟨Z1623,(R Z7694 u111 111),Z1623,Z1623⟩,Z2643,Z3823⟩,⟨⟨(R u1 Z814 1),(R Z6819 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1879,(R Z2849 u63 63),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4881 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z6994,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2121 121),Z3378⟩,⟨⟨(R Z386 u68 68),(R (R Z5622 u96 96) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1415 u12 12) u20 20),Z7446,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R Z2426 u63 63),Z3645⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6737 u68 68),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,Z7798,Z1706,Z1706⟩,Z2666,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z6848 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1928,(R u121 Z2949 121),(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4807 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z6885,Z1032,Z1032⟩,Z1975,(R u121 Z3048 121)⟩,⟨⟨Z297,Z5045,Z297,Z297⟩,⟨(R u121 Z1270 121),Z7129,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2210 u44 44),Z3447⟩,⟨⟨Z476,(R (R Z5699 u100 100) u120 120),Z476,Z476⟩,⟨(R Z1497 u125 125),Z7578,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨(R u7 Z714 7),(R Z6770 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1770,Z2738,Z4364⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4835 u12 12) u76 76) u96 96) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6905,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u71 Z2016 71),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z5350 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1338 u82 82),Z7217,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3506⟩,⟨⟨(R Z540 u76 76),(R Z5850 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1575 u63 63),Z7633,(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R Z2612 u82 82),Z3782⟩,⟨⟨(R Z779 u12 12),(R (R Z6798 u68 68) u82 82),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1821,(R Z2771 u125 125),(R Z4664 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4862 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6957 u82 82),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2079 u100 100) u120 120),Z3326⟩,⟨⟨(R u7 Z339 7),(R (R Z5590 u96 96) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z7299,Z1385,Z1385⟩,(R u126 Z2388 126),Z3589⟩,⟨⟨Z644,(R (R Z6717 u68 68) u82 82),Z644,Z644⟩,⟨(R u1 Z1663 1),Z7739,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2647,Z3828⟩,⟨⟨(R u65 Z851 65),(R Z6823 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1897,(R u127 Z2865 127),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4892 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z7060,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2128 121),Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z5629 u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1429 84),Z7466,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2463,Z3653⟩,⟨⟨Z683,(R Z6742 u68 68),Z683,Z683⟩,⟨Z1726,(R Z7809 u111 111),Z1726,Z1726⟩,Z2671,(R (R (R Z3999 u12 12) u76 76) u96 96)⟩,⟨⟨(R u84 Z947 84),(R Z6856 u68 68),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2955 121),(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,Z6889,Z1049,Z1049⟩,(R u7 Z1984 7),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z306 7),Z5206,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z7147,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2224 108),Z3458⟩,⟨⟨(R Z487 u76 76),Z5761,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1535 126),Z7591,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2560,Z3738⟩,⟨⟨(R u7 Z722 7),(R Z6777 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1788,Z2746,(R (R Z4460 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,(R Z6918 u82 82),Z1116,Z1116⟩,Z2038,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z5440 u96 96) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1346,Z7250,Z1346,Z1346⟩,(R (R Z2320 u46 46) u61 61),Z3527⟩,⟨⟨Z545,(R Z5866 u120 120),Z545,Z545⟩,⟨(R u127 Z1592 127),Z7660,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2623,Z3799⟩,⟨⟨Z799,(R (R (R Z6803 u68 68) u82 82) u111 111),Z799,Z799⟩,Z1828,(R u126 Z2815 126),Z4688⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4866 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1146 7),Z6975,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3353⟩,⟨⟨(R u7 Z343 7),(R Z5606 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,(R Z7309 u82 82),Z1390,Z1390⟩,(R u126 Z2394 126),Z3609⟩,⟨⟨Z650,(R Z6722 u68 68),Z650,Z650⟩,⟨(R u65 Z1692 65),(R Z7751 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2655,Z3840⟩,⟨⟨(R Z859 u82 82),(R Z6831 u68 68),(R Z859 u82 82),(R Z859 u82 82)⟩,Z1905,(R Z2874 u120 120),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z4935,Z268,Z268⟩,⟨(R Z1203 u20 20),Z7069,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3410⟩,⟨⟨(R u65 Z421 65),(R (R Z5635 u96 96) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R Z7491 u82 82),Z1458,Z1458⟩,Z2495,Z3663⟩,⟨⟨Z695,(R Z6751 u68 68),Z695,Z695⟩,⟨Z1744,Z7818,Z1744,Z1744⟩,Z2678,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨Z969,(R Z6861 u68 68),Z969,Z969⟩,Z1954,(R u121 Z2962 121),(R (R (R Z4786 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,Z6893,Z1073,Z1073⟩,(R u7 Z1992 7),(R u108 Z3117 108)⟩,⟨⟨(R u7 Z314 7),(R Z5239 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,Z7156,Z1288,Z1288⟩,(R u108 Z2269 108),Z3472⟩,⟨⟨Z491,Z5790,Z491,Z491⟩,⟨(R u126 Z1546 126),Z7596,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2586 u54 54) u58 58),Z3753⟩,⟨⟨(R u71 Z736 71),(R Z6786 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1805,Z2757,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1125 u82 82),Z6925,(R Z1125 u82 82),(R Z1125 u82 82)⟩,Z2047,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z331 71),(R Z5506 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z7263,Z1368,Z1368⟩,(R (R Z2345 u111 111) u125 125),Z3550⟩,⟨⟨Z620,Z6130,Z620,Z620⟩,⟨(R Z1600 u96 96),Z7668,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2634,Z3806⟩,⟨⟨(R Z808 u96 96),(R Z6812 u68 68),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1837,Z2825,Z4716⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4874 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),Z6982,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2112 121),Z3372⟩,⟨⟨(R u71 Z364 71),(R (R Z5614 u96 96) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1395,Z7375,Z1395,Z1395⟩,Z2412,Z3633⟩,⟨⟨Z654,(R Z6726 u68 68),Z654,Z654⟩,⟨(R u65 Z1700 65),Z7761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3866⟩,⟨⟨Z917,(R Z6841 u68 68),Z917,Z917⟩,Z1921,(R u64 Z2895 64),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z286,(R Z4984 u96 96),Z286,Z286⟩,⟨(R u84 Z1220 84),Z7080,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2171,Z3425⟩,⟨⟨(R u65 Z428 65),(R (R Z5644 u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,(R Z7517 u82 82),Z1474,Z1474⟩,(R u57 Z2509 57),Z3672⟩,⟨⟨Z701,(R Z6757 u68 68),Z701,Z701⟩,⟨Z1758,(R Z7830 u111 111),Z1758,Z1758⟩,(R Z2691 u20 20),Z4116⟩,⟨⟨(R u84 Z1014 84),(R Z6867 u68 68),(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z1962,(R u126 (R u121 Z2996 121) 126),(R (R Z4794 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4802 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z6876 u68 68),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,Z1972,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z294,Z5034,Z294,Z294⟩,⟨(R u57 Z1248 57),Z7107,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2200,Z3443⟩,⟨⟨Z459,(R Z5693 u100 100),Z459,Z459⟩,⟨Z1487,(R Z7541 u82 82),Z1487,Z1487⟩,(R u121 Z2541 121),Z3707⟩,⟨⟨(R u7 Z707 7),(R (R Z6765 u68 68) u82 82),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1763,(R (R Z2713 u100 100) u120 120),Z4292⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6899,Z1079,Z1079⟩,(R u71 Z2007 71),(R u126 Z3209 126)⟩,⟨⟨(R u71 Z319 71),(R Z5310 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1320,Z7178,Z1320,Z1320⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3501⟩,⟨⟨Z519,(R Z5835 u120 120),Z519,Z519⟩,⟨Z1558,Z7616,Z1558,Z1558⟩,(R Z2608 u82 82),Z3776⟩,⟨⟨Z758,(R (R Z6795 u68 68) u82 82),Z758,Z758⟩,(R Z1816 u100 100),(R Z2767 u125 125),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4857 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z6940,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2071,Z3319⟩,⟨⟨(R u7 Z336 7),Z5559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R Z7275 u111 111),Z1378,Z1378⟩,(R u126 Z2382 126),Z3570⟩,⟨⟨Z632,(R Z6714 u68 68),Z632,Z632⟩,⟨(R u64 Z1625 64),Z7705,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2644,Z3824⟩,⟨⟨(R u1 Z817 1),(R Z6820 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1893,(R Z2850 u63 63),(R (R (R Z4738 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z6996,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2123 121),Z3380⟩,⟨⟨Z387,(R Z5625 u96 96),Z387,Z387⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z7450 u111 111),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,(R Z2427 u63 63),Z3647⟩,⟨⟨Z679,(R Z6738 u68 68),Z679,Z679⟩,⟨Z1712,(R Z7800 u111 111),Z1712,Z1712⟩,Z2667,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z942 u20 20),(R Z6849 u68 68),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1931,(R u121 Z2951 121),(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4808 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1041,Z6886,Z1041,Z1041⟩,Z1976,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z298,(R Z5048 u120 120),Z298,Z298⟩,⟨(R u121 Z1271 121),Z7130,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2217 108),Z3449⟩,⟨⟨Z483,(R Z5700 u100 100),Z483,Z483⟩,⟨(R Z1498 u125 125),Z7588,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2550 121),Z3715⟩,⟨⟨(R u7 Z716 7),(R Z6771 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1773,(R (R Z2740 u54 54) u61 61),Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,Z6906,Z1104,Z1104⟩,(R u71 Z2019 71),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z324 71),Z5390,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1339 u82 82),Z7225,(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2295,Z3517⟩,⟨⟨(R Z541 u76 76),(R Z5854 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1576 u63 63),Z7641,(R Z1576 u63 63),(R Z1576 u63 63)⟩,Z2613,Z3786⟩,⟨⟨(R Z780 u12 12),(R (R Z6799 u68 68) u82 82),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1822,(R u126 Z2803 126),Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4863 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z6961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2080 u120 120),Z3327⟩,⟨⟨(R u7 Z340 7),(R (R Z5591 u96 96) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z7300,Z1386,Z1386⟩,(R u126 Z2390 126),Z3593⟩,⟨⟨Z646,(R Z6719 u68 68),Z646,Z646⟩,⟨(R u1 Z1666 1),Z7741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2649,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z6824 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1899,(R u127 Z2866 127),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z7061,Z1182,Z1182⟩,Z2131,Z3386⟩,⟨⟨Z410,(R Z5630 u96 96),Z410,Z410⟩,⟨(R u84 Z1435 84),Z7469,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u64 Z2464 64),Z3654⟩,⟨⟨Z684,(R Z6743 u68 68),Z684,Z684⟩,⟨Z1729,Z7810,Z1729,Z1729⟩,Z2672,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩,⟨⟨(R u84 Z948 84),(R Z6857 u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1951,(R u121 Z2956 121),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4821 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z6890,Z1058,Z1058⟩,(R u7 Z1986 7),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z308 7),Z5233,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R Z7149 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2225 108),Z3469⟩,⟨⟨(R Z488 u76 76),(R Z5771 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1536 126),Z7592,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2576,Z3739⟩,⟨⟨(R u7 Z723 7),(R Z6782 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1790,Z2748,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z6920,Z1118,Z1118⟩,Z2041,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z328 71),Z5479,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1347,Z7251,Z1347,Z1347⟩,Z2339,Z3545⟩,⟨⟨Z599,(R Z5869 u120 120),Z599,Z599⟩,⟨(R u127 Z1595 127),Z7662,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2629,Z3801⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6808 u68 68),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1830,(R u126 Z2816 126),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4868 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),Z6976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3355⟩,⟨⟨(R u7 Z344 7),(R Z5608 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z7322,Z1391,Z1391⟩,Z2396,Z3611⟩,⟨⟨Z651,(R Z6723 u68 68),Z651,Z651⟩,⟨(R u65 Z1694 65),Z7752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2656,Z3841⟩,⟨⟨Z882,(R Z6832 u68 68),Z882,Z882⟩,Z1914,Z2884,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,Z4950,Z269,Z269⟩,⟨(R Z1205 u20 20),Z7074,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2161 u46 46) u58 58),Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5636 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z7502 u82 82),Z1461,Z1461⟩,(R u108 Z2498 108),Z3665⟩,⟨⟨Z696,(R Z6752 u68 68),Z696,Z696⟩,⟨Z1746,(R Z7820 u111 111),Z1746,Z1746⟩,Z2680,(R (R (R Z4039 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z6863 u68 68),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1956,(R u121 Z2963 121),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z6894,Z1074,Z1074⟩,(R u7 Z1993 7),(R Z3119 u128 128)⟩,⟨⟨(R u7 Z315 7),(R Z5241 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1290,Z7158,Z1290,Z1290⟩,(R u108 Z2271 108),Z3489⟩,⟨⟨(R Z492 u76 76),(R Z5793 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1547 u96 96),Z7603,(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2589,Z3754⟩,⟨⟨(R u71 Z739 71),(R Z6787 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1808,Z2758,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4849 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,Z6927,Z1126,Z1126⟩,Z2052,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z332 71),(R Z5513 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,Z7265,Z1370,Z1370⟩,(R Z2346 u125 125),Z3563⟩,⟨⟨Z621,Z6410,Z621,Z621⟩,⟨Z1611,Z7689,Z1611,Z1611⟩,Z2635,Z3818⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z6813 u68 68),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R Z1839 u44 44),Z2826,(R Z4724 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4877 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1163 71),Z6987,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2115 121),Z3373⟩,⟨⟨(R u71 Z368 71),(R Z5615 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1398,Z7413,Z1398,Z1398⟩,Z2423,Z3641⟩,⟨⟨Z657,(R Z6729 u68 68),Z657,Z657⟩,⟨(R u65 Z1701 65),Z7769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z3868⟩,⟨⟨Z935,(R Z6843 u68 68),Z935,Z935⟩,Z1923,Z2897,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z4988 u96 96) u120 120),Z287,Z287⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7083 u82 82),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u108 Z2175 108),Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5645 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,(R Z7520 u82 82),Z1475,Z1475⟩,(R u57 Z2512 57),Z3677⟩,⟨⟨Z702,(R Z6759 u68 68),Z702,Z702⟩,⟨(R Z1759 u100 100),(R Z7834 u111 111),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2694,(R Z4204 u96 96)⟩,⟨⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),(R Z6869 u68 68),(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,Z1963,(R u126 (R u121 Z2997 121) 126),(R (R Z4795 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4803 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),(R (R Z6881 u68 68) u111 111),(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,Z1973,(R u121 Z3046 121)⟩,⟨⟨Z295,Z5042,Z295,Z295⟩,⟨(R u121 Z1265 121),Z7111,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2206,Z3445⟩,⟨⟨(R Z466 u12 12),(R (R Z5695 u100 100) u120 120),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1495 u125 125),(R Z7547 u82 82),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2542 121),Z3710⟩,⟨⟨(R u7 Z710 7),(R Z6766 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1764 u100 100),Z2719,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z6900,Z1082,Z1082⟩,(R u71 Z2010 71),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z5344 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1336 u82 82),(R Z7203 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3503⟩,⟨⟨Z535,(R Z5840 u120 120),Z535,Z535⟩,⟨Z1564,Z7625,Z1564,Z1564⟩,(R Z2610 u82 82),Z3778⟩,⟨⟨Z773,(R (R Z6796 u68 68) u82 82),Z773,Z773⟩,Z1817,(R Z2769 u125 125),Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4859 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z6941,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2077 u100 100) u120 120),Z3321⟩,⟨⟨(R u7 Z337 7),(R Z5569 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z7276,Z1379,Z1379⟩,(R u126 Z2384 126),Z3581⟩,⟨⟨Z635,(R Z6715 u68 68),Z635,Z635⟩,⟨(R u64 Z1626 64),Z7707,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2645,Z3825⟩,⟨⟨(R u1 Z823 1),(R Z6821 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1894,(R Z2851 u63 63),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4889 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z7017,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2125 121),Z3382⟩,⟨⟨(R u1 Z389 1),(R Z5626 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1422 84),Z7461,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2454,Z3649⟩,⟨⟨Z680,(R Z6740 u68 68),Z680,Z680⟩,⟨Z1723,Z7801,Z1723,Z1723⟩,Z2668,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z943,(R Z6850 u68 68),Z943,Z943⟩,Z1937,(R u121 Z2952 121),(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R Z6887 u82 82),Z1044,Z1044⟩,Z1977,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z302 7),Z5052,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1274 121),Z7145,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2219 108),Z3451⟩,⟨⟨Z485,(R (R Z5705 u100 100) u120 120),Z485,Z485⟩,⟨(R Z1499 u125 125),Z7589,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2551 121),Z3722⟩,⟨⟨(R u7 Z719 7),(R Z6772 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1782,(R (R Z2741 u54 54) u61 61),(R (R Z4424 u96 96) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4838 u12 12) u76 76) u100 100),Z35,Z35⟩,⟨Z1110,Z6910,Z1110,Z1110⟩,(R u71 Z2022 71),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z5400 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1340 u82 82),Z7227,(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2310,Z3519⟩,⟨⟨(R Z543 u76 76),Z5855,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1577 u63 63),Z7644,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2619,Z3789⟩,⟨⟨(R Z783 u12 12),(R (R Z6800 u68 68) u82 82),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1824,(R u126 Z2806 126),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4864 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z6972,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2081 u100 100) u120 120),Z3351⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5595 u96 96) u100 100) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,Z7302,Z1387,Z1387⟩,(R u126 Z2391 126),Z3595⟩,⟨⟨Z647,(R Z6720 u68 68),Z647,Z647⟩,⟨(R u1 Z1672 1),Z7743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2651,Z3835⟩,⟨⟨(R u65 Z854 65),(R (R Z6826 u68 68) u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1902,(R u127 Z2868 127),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4899 u12 12) u76 76),Z247,Z247⟩,⟨Z1191,Z7063,Z1191,Z1191⟩,Z2136,Z3388⟩,⟨⟨(R u65 Z415 65),(R Z5632 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z7472,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u108 Z2491 108),Z3656⟩,⟨⟨Z689,(R Z6746 u68 68),Z689,Z689⟩,⟨Z1734,(R Z7815 u111 111),Z1734,Z1734⟩,Z2674,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u84 Z950 84),(R Z6858 u68 68),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1952,(R u121 Z2957 121),(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z6891,Z1070,Z1070⟩,(R u7 Z1987 7),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z309 7),(R Z5236 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),Z7150,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2235,Z3470⟩,⟨⟨(R Z489 u76 76),(R Z5776 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1544 126),(R Z7594 u111 111),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2581 u54 54) u58 58),Z3750⟩,⟨⟨(R u7 Z725 7),(R Z6783 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1791,Z2749,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u82 82),Z6921,(R Z1123 u82 82),(R Z1123 u82 82)⟩,Z2042,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z329 71),(R Z5491 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1349,(R Z7254 u111 111),Z1349,Z1349⟩,(R (R Z2342 u111 111) u125 125),Z3546⟩,⟨⟨Z609,(R Z6022 u68 68),Z609,Z609⟩,⟨(R u127 Z1597 127),Z7665,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2632,Z3803⟩,⟨⟨(R Z806 u76 76),(R Z6810 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1831,(R u126 Z2818 126),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4870 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),Z6977,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3357⟩,⟨⟨(R u71 Z362 71),(R Z5609 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,Z7336,Z1393,Z1393⟩,Z2402,Z3613⟩,⟨⟨Z652,(R Z6724 u68 68),Z652,Z652⟩,⟨(R u65 Z1695 65),Z7753,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2657,Z3854⟩,⟨⟨(R Z885 u20 20),(R Z6834 u68 68),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1919,Z2885,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,Z4977,Z270,Z270⟩,⟨(R Z1207 u20 20),Z7075,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3422⟩,⟨⟨(R u65 Z424 65),(R (R Z5640 u96 96) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7507 u82 82),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2504 u111 111) u128 128),Z3666⟩,⟨⟨Z699,(R Z6755 u68 68),Z699,Z699⟩,⟨Z1755,(R Z7824 u111 111),Z1755,Z1755⟩,Z2683,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u84 Z1003 84),(R Z6864 u68 68),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1957,(R (R u121 Z2964 121) u125 125),(R (R Z4790 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z6895,Z1075,Z1075⟩,(R u7 Z1995 7),(R u126 Z3206 126)⟩,⟨⟨(R u7 Z316 7),(R Z5243 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1302,Z7161,Z1302,Z1302⟩,(R u108 Z2274 108),Z3495⟩,⟨⟨(R Z514 u12 12),(R Z5799 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z7605,Z1553,Z1553⟩,Z2592,Z3756⟩,⟨⟨(R u71 Z742 71),(R Z6788 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1813 u100 100),Z2761,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4852 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u82 82),Z6930,(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2053,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z333 71),(R Z5514 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z7267,Z1372,Z1372⟩,(R (R Z2347 u111 111) u125 125),Z3566⟩,⟨⟨Z625,Z6622,Z625,Z625⟩,⟨Z1612,Z7690,Z1612,Z1612⟩,Z2640,Z3821⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6815 u68 68) u111 111),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R Z1844 u44 44),Z2828,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4878 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z6990,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2117 121),Z3375⟩,⟨⟨(R u71 Z369 71),(R Z5617 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1401,Z7421,Z1401,Z1401⟩,(R Z2424 u63 63),Z3642⟩,⟨⟨Z663,(R Z6732 u68 68),Z663,Z663⟩,⟨(R u65 Z1703 65),Z7771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3875⟩,⟨⟨(R Z938 u20 20),(R (R Z6845 u68 68) u111 111),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1924,(R Z2901 u54 54),(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4989 u96 96),Z288,Z288⟩,⟨Z1235,(R Z7084 u82 82),Z1235,Z1235⟩,(R u108 Z2177 108),Z3428⟩,⟨⟨(R u65 Z431 65),(R (R Z5650 u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,(R Z7523 u82 82),Z1476,Z1476⟩,(R u57 Z2518 57),Z3689⟩,⟨⟨Z703,(R (R Z6761 u68 68) u111 111),Z703,Z703⟩,⟨(R Z1760 u100 100),(R Z7846 u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u84 Z2696 84),(R Z4244 u120 120)⟩,⟨⟨(R u84 (R Z1018 u82 82) 84),(R (R Z6871 u68 68) u111 111),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,Z1966,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23599 ok23599)
