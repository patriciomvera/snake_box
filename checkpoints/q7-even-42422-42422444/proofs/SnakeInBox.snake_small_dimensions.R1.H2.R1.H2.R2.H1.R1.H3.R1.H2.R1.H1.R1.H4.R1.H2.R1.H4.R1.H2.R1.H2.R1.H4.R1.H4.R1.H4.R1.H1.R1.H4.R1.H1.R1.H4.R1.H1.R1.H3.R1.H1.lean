import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41810 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 882782497342128140) (lf 90117)) (node (lf 8412526040113556504708) (lf 1117004867103031372) (lf 855785090176237624) (lf 8412526040113556504708)) (node (lf 12819316918) (lf 9150620987438333214772) (lf 12819316918) (lf 12819316918)) (node (lf 69825364418639) (lf 1130496974085505032) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1663115) (lf 3178821) (lf 936833390257324052) (lf 1663115)) (node (lf 1351106279510409228) (lf 7896017195049270280216) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1477229061658452036) (lf 981886979388473402) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16712081637) (lf 1130517865746268182) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 3260783) (lf 7453340372176197894166) (lf 10403111059)) (node (lf 3557187603) (lf 7379508363183486566428) (lf 3557187603) (lf 3557187603)) (node (lf 7449731147) (lf 1026940568519524416) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 1130514568956166192) (lf 7584210993) (lf 7584210993))) (node (node (lf 102814874558611) (lf 98960341893131) (lf 7674755351953225105444) (lf 102814874558611)) (node (lf 66524279136281) (lf 9150485875051465343020) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430134423) (lf 9150611993433217990732) (lf 14430134423) (lf 14430134423)) (node (lf 2007261) (lf 909801896485748744) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1335435) (lf 3309861) (lf 7453178237092054122508) (lf 1335435)) (node (lf 12416508069) (lf 1080983764853276683) (lf 8191264203610218119236) (lf 12416508069)) (node (lf 14161584323) (lf 837769594705231926) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 134699569807372) (lf 15101321437) (lf 15101321437))) (node (node (lf 112710479093893) (lf 3490125) (lf 855785088431357972) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 8043618169236979400728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979623499) (lf 954865384040333370) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 137999044771866) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1237015) (lf 3473785) (lf 6272640667264605274138) (lf 1237015)) (node (lf 31339638579221) (lf 1035913683047809052) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 1053968763756265536) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 1130534360702631992) (lf 679987) (lf 679987))) (node (node (lf 12684861595) (lf 900819990360948790) (lf 828753596807315494) (lf 12684861595)) (node (lf 16711622837) (lf 6863008549512073887796) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 1035944470984310868) (lf 66526963769429) (lf 66526963769429)) (node (lf 991297) (lf 6125012661583527231496) (lf 991297) (lf 991297)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 828739303156154380) (lf 4630814725)) (node (lf 1515697) (lf 126452293746699) (lf 1515697) (lf 1515697)) (node (lf 55531042086981) (lf 9150485880549023481910) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1103503963892465676) (lf 1876069) (lf 1876069))) (node (node (lf 253959) (lf 3359067) (lf 130849266401300) (lf 253959)) (node (lf 11879702695) (lf 7527172385566955733016) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 954873077803057216) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1103503965503078436) (lf 15906726061) (lf 15906726061))) (node (node (lf 117659959230615) (lf 1116976279800709144) (lf 7010555466210603302938) (lf 117659959230615)) (node (lf 31339772698647) (lf 1008892086894460956) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151171) (lf 8412670170690432434248) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 1103496271471706186) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10470228112) (lf 102263037575179) (lf 7453277332776530870314) (lf 10470228112)) (node (lf 105015911276715) (lf 918833285130879028) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 9150639022727563657306) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 7453232278088559411208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3178809) (lf 765694402843820052) (lf 9740205143286557491204)) (node (lf 102816082649251) (lf 7379400274593406222360) (lf 102816082649251) (lf 102816082649251)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023655) (lf 138002265882644) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 3424613) (lf 7453232285785140805654) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 9150548914451132366872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 963886874261880896) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324303) (lf 1130500274902138922) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12416393367) (lf 94562295316491) (lf 909811793030365210) (lf 12416393367)) (node (lf 105015642742935) (lf 7379535393577343860780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522516036) (lf 8634085142770878251080) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 5682227753418909384712) (lf 16712130743) (lf 16712130743))) (node (node (lf 15235080355) (lf 131948912050183) (lf 828759094365454384) (lf 15235080355)) (node (lf 851282596235411612) (lf 9150485879449511854132) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853197) (lf 1080990362862747750) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8191237149027105013768) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3244315) (lf 999876089398591500) (lf 548871)) (node (lf 10846928735012479320070) (lf 1008922871206674443) (lf 999900278654959672) (lf 10846928735012479320070)) (node (lf 35738356228145) (lf 1080962875072053300) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658228184424395685918) (lf 1130504670667014152) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 42334217674757) (lf 3293509) (lf 90165859352596) (lf 42334217674757)) (node (lf 130304007577771) (lf 9150395792063801491480) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646789) (lf 1053944574500143162) (lf 1646789) (lf 1646789)) (node (lf 1876169) (lf 1130534358420930582) (lf 1876169) (lf 1876169))) (node (node (lf 14161240211) (lf 3482023) (lf 8781532967083465801750) (lf 14161240211)) (node (lf 12282405043) (lf 9150404801462079504412) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1117012562409111616) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194321) (lf 138000521166896) (lf 16175194321) (lf 16175194321))) (node (node (lf 837755303000948874) (lf 954862086377865268) (lf 6789167522324991524902) (lf 837755303000948874)) (node (lf 66524816023577) (lf 8855392013067104190508) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568553951382) (lf 8265105231896812109908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1810621) (lf 5682272789415183171592) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597603) (lf 3260711) (lf 6789149493632830849036) (lf 1597603)) (node (lf 11879637129) (lf 119855223881739) (lf 936859779073704010) (lf 11879637129)) (node (lf 1859779) (lf 963870381587300406) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 1130493675819008012) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3375445) (lf 909831583300042772) (lf 7526974222789667537028)) (node (lf 1433647) (lf 900803493190172696) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 8486484160886587736122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900137643) (lf 1130494776941264932) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 7231871359099246788634) (lf 84022336846697872777953286)) (node (lf 1387139475112869908) (lf 7822320292945868685340) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 132506252353737) (lf 1080992560946430016) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 1130517868430622782) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873420) (lf 102258876825607) (lf 7453340380972290916390) (lf 990895282651873420)) (node (lf 1531963) (lf 8043600170231632674868) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 9150666041026793046100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 7231817306008113594376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 7453367388276404027404) (lf 11074117765)) (node (lf 1400875) (lf 1117021359777448042) (lf 1400875) (lf 1400875)) (node (lf 97926681115943860034904068) (lf 8265096208204882935862) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 195719848296484) (lf 137999044263956) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81605370723245044590002182) (lf 3490139) (lf 7010456384819777716246) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8855337958876459368472) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 1026930672914726976) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1130500274633703462) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759301653) (lf 819740903416971292) (lf 792718202718519322) (lf 31337759301653)) (node (lf 65424633159703) (lf 1053928083168247836) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 954873080621727816) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 1130525565817438282) (lf 2007221) (lf 2007221))) (node (node (lf 15033630864) (lf 116557561364544) (lf 7453313361573549899818) (lf 15033630864)) (node (lf 7010609527555859234970) (lf 1008905279020466228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610379350219) (lf 1117012562812010586) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 765686709349597192) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13490004101) (lf 3440955) (lf 882787994900283412) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 7379472332187444281368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909065) (lf 9150620988537844842550) (lf 15503909065) (lf 15503909065)) (node (lf 16577847527) (lf 138004682096660) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187977) (lf 3359079) (lf 6494019608349008805910) (lf 1187977)) (node (lf 11216124835161333678096) (lf 9150593950447406153752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306155323533) (lf 1053958868151468096) (lf 130306155323533) (lf 130306155323533)) (node (lf 110621361578709332299202606) (lf 1103492970789290026) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437673631771) (lf 954857688331354156) (lf 999883785980543002) (lf 32437673631771)) (node (lf 7010591510958326464662) (lf 837764097147093036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 9150620998433449492552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028512710705334) (lf 7453115184498247565320) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1351717) (lf 136348770959424) (lf 7453367408067613327408) (lf 1351717)) (node (lf 35738356244511) (lf 9150539922645040398388) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 1117024657439916144) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8781559980984648679432) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3375389) (lf 6493929530858903093260) (lf 548883)) (node (lf 12282290339) (lf 116556688949259) (lf 7674755366246876266558) (lf 12282290339)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1103492968507588616) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 91265370996756) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 7822239225953552613400) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646729) (lf 900822188511789114) (lf 1646729) (lf 1646729)) (node (lf 2040009) (lf 1130500273828397082) (lf 2040009) (lf 2040009))) (node (node (lf 46731190542357) (lf 3473779) (lf 999881586957287446) (lf 46731190542357)) (node (lf 12550856883) (lf 8043618171436002656284) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 1053965465221333056) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177905) (lf 1130507972423172152) (lf 16175177905) (lf 16175177905))) (node (node (lf 981886983751221386) (lf 1053941275965161483) (lf 7453277330577507614758) (lf 981886983751221386)) (node (lf 11511308769138242387992) (lf 9150566939844758159404) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 48934106603545) (lf 981901275455766612) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523604031) (lf 6493929528659879837704) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 7453250294686092181516) (lf 1409359877)) (node (lf 1368201) (lf 1080987063388209163) (lf 1368201) (lf 1368201)) (node (lf 42336097181763) (lf 1035927976698970166) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913024067) (lf 1103483073171226636) (lf 6913024067) (lf 6913024067))) (node (node (lf 139275) (lf 3490133) (lf 107758045659156) (lf 139275)) (node (lf 7449485359) (lf 981868287690801176) (lf 7449485359) (lf 7449485359)) (node (lf 129206375243971) (lf 9150593969139103825978) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498250) (lf 1103483074781839396) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 84023517546408279781031942) (lf 702645114081869848) (lf 8781397861293667696666) (lf 84023517546408279781031942)) (node (lf 1098981675520925874) (lf 8265096193911231774748) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1080978823225868432) (lf 131949851967552) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 1130534361105285182) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 981886982677020730) (lf 8781532975879558823974) (lf 4228112407)) (node (lf 1414164371814629402) (lf 9150404814656219037748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426767385) (lf 9150621006130030886998) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 8781343808202534502408) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3424565) (lf 909804096448970764) (lf 73735)) (node (lf 90068884478223274941366282) (lf 131949851967495) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 138000118136852) (lf 1892455) (lf 1892455))) (node (node (lf 11678122122) (lf 3244383) (lf 8191048005539336503318) (lf 11678122122)) (node (lf 16040583343) (lf 8855355973274968883224) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 954875276826345536) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846103) (lf 954848892238331932) (lf 7231979445490303877146) (lf 48932092846103)) (node (lf 101717107957911) (lf 8633886968994110799916) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 8855401035659521736776) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1130534362313244752) (lf 8121147447) (lf 8121147447))) (node (node (lf 2886000675) (lf 123151745286155) (lf 7453367404769078444074) (lf 2886000675)) (node (lf 9224218816401005428890) (lf 1080962874132135988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 9150666047623862812768) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8781442887394336833544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3162431) (lf 1071939182068416532) (lf 1138699)) (node (lf 1417261) (lf 9150359763266782461976) (lf 1417261) (lf 1417261)) (node (lf 126458200129730) (lf 1053942376819408950) (lf 126458200129730) (lf 126458200129730)) (node (lf 16711999717) (lf 1130494776001740822) (lf 16711999717) (lf 16711999717))) (node (node (lf 1712273) (lf 3359083) (lf 765694405930991638) (lf 1712273)) (node (lf 11879686289) (lf 1035911485635477528) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 981902372551442496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411994799) (lf 1130525563669954602) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673615379) (lf 1053936877918584843) (lf 7453250307880231714852) (lf 32437673615379)) (node (lf 9076653869361651826838) (lf 981879282807078956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134155184283844) (lf 1117002667207360584) (lf 134155184283844) (lf 134155184283844)) (node (lf 136905708437688) (lf 675614712372822024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10773348923200854310916) (lf 1026930672914726923) (lf 7674755358550294872112) (lf 10773348923200854310916)) (node (lf 69823216705591) (lf 9150548929844295155764) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 137997836255240) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 675616911396077580) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 6125012663782550487052) (lf 1204357)) (node (lf 15503646887) (lf 1008926169741606923) (lf 936853182003937342) (lf 15503646887)) (node (lf 6644392003) (lf 8486340043499488362550) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 134699301928968) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3293515) (lf 1071950177184858132) (lf 112709673787525)) (node (lf 103915460010125) (lf 9150404799263056248856) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 8043735281518988918842) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1103492969715548186) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 3375481) (lf 7453223280784909303834) (lf 46732801187861)) (node (lf 12550824083) (lf 954848888547180572) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 1035953265466703936) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 1103496270263746616) (lf 974931) (lf 974931))) (node (node (lf 156132597514252) (lf 98965375664180) (lf 7010591501604692099110) (lf 156132597514252)) (node (lf 12416639129) (lf 9150638997438796218412) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882121) (lf 1008922873220038740) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040481) (lf 7674521149379438624776) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 7674638245168773726220) (lf 2483134469)) (node (lf 12416491657) (lf 1080989262411497483) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 100064014368822) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130514566540247052) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3178841) (lf 1071967769371164692) (lf 647185)) (node (lf 4228243495) (lf 1053925882802470936) (lf 4228243495) (lf 4228243495)) (node (lf 1053954476615417994) (lf 8855491099955487916090) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444022773874507946) (lf 1103492970386636836) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 118209782145171) (lf 83567178874891) (lf 7231889373497756303386) (lf 118209782145171)) (node (lf 1499191) (lf 963856090620674076) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 8855355999663247949896) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 1103503967650562116) (lf 2056371) (lf 2056371))) (node (node (lf 10537345169) (lf 1053944576715079738) (lf 8781559997477323096102) (lf 10537345169)) (node (lf 105016045559979) (lf 8633913994989921583156) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297449857048) (lf 9150612001129799385178) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293443) (lf 738665111585325064) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852209157) (lf 3359031) (lf 1071933684510818316) (lf 40133852209157)) (node (lf 129204361732267) (lf 6346382606463792283672) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111747289221) (lf 8634058111277509328950) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353544697692198) (lf 138001057775636) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 5435957261) (lf 3342687) (lf 738672808166719510) (lf 5435957261)) (node (lf 35737416605713) (lf 8634031073187070640152) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793849541) (lf 1035940071326974016) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856897103) (lf 134701315194918) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48932092846089) (lf 1116978478823964700) (lf 8191210137324945391642) (lf 48932092846089)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 8634058121173113978952) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 138004682096728) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 126450682822667) (lf 8781559999676346351658) (lf 12013838499)) (node (lf 12685107357) (lf 7896107282434980642868) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1035953267077333092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 7453340364479616499720) (lf 3293453) (lf 3293453)))) (node (node (node (lf 614411) (lf 3309887) (lf 792718200033984532) (lf 614411)) (node (lf 26941055082509) (lf 810731500105793560) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 900822184887844922) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974503) (lf 1130504671606538262) (lf 1974503) (lf 1974503))) (node (node (lf 1812111379) (lf 3506539) (lf 7674638250666331865110) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1116976278928293912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5436465227) (lf 1080981565829988416) (lf 5436465227) (lf 5436465227)) (node (lf 131957436268718) (lf 1130507971886301232) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 7453340379872779288612) (lf 85232590831888008332066826)) (node (lf 31339772813337) (lf 1080958476085624876) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557713788950) (lf 9150566957436944203852) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056429) (lf 792708304429285384) (lf 2056429) (lf 2056429))) (node (node (lf 12148121765) (lf 1026932871938015243) (lf 936845485422542896) (lf 12148121765)) (node (lf 96114251527134608588390430) (lf 8855446060660679245876) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909938767) (lf 1103472077786349576) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 765688905285664780) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 909804095509004300) (lf 155653)) (node (lf 1368103) (lf 112158642372619) (lf 882806687940509752) (lf 1368103)) (node (lf 12819316910) (lf 1035926878798266420) (lf 12819316910) (lf 12819316910)) (node (lf 69825364418591) (lf 1103478674856214536) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1155085) (lf 3195205) (lf 84668301131796) (lf 1155085)) (node (lf 97318390292645) (lf 8043591147639215128600) (lf 97318390292645) (lf 97318390292645)) (node (lf 1477229061188648968) (lf 1008908577555349562) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175112393) (lf 134700241453078) (lf 16175112393) (lf 16175112393))) (node (node (lf 12013723795) (lf 3285391) (lf 855766398478565398) (lf 12013723795)) (node (lf 3959873587) (lf 9150395794262824747036) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 1035947767908483136) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 1103496269726875696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407060603027) (lf 918833285130780683) (lf 909817290588504100) (lf 120407060603027)) (node (lf 35737953542169) (lf 8043699245025388494892) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577716439) (lf 9150639015030982262860) (lf 16577716439) (lf 16577716439)) (node (lf 2007229) (lf 936823494652624904) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1597579) (lf 3162407) (lf 693631314334793740) (lf 1597579)) (node (lf 11208532105) (lf 1117012562409111563) (lf 8191291225207982391364) (lf 11208532105)) (node (lf 15235326147) (lf 900819985864589366) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 137998104690700) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552835717) (lf 3178833) (lf 909828284765110292) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 8633913979596758794264) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829979639883) (lf 8043744288718243676218) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130525562596212762) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 30238650343447) (lf 3506553) (lf 6494001596149522546714) (lf 30238650343447)) (node (lf 29140480991253) (lf 1080949679992602652) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 1080990361923141696) (lf 132506252353741) (lf 132506252353741)) (node (lf 1666396739890462770) (lf 1130511271360757822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914386186381) (lf 954863185889493046) (lf 8191183122324250886182) (lf 103914386186381)) (node (lf 136901614280857) (lf 819754092523339828) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287332377) (lf 8855491114249139077204) (lf 53332287332377) (lf 53332287332377)) (node (lf 925793) (lf 6272586614173472079880) (lf 925793) (lf 925793)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 7231979437793722482700) (lf 9463472261)) (node (lf 1450121) (lf 1080992560946429959) (lf 1450121) (lf 1450121)) (node (lf 97926090784102505085681668) (lf 7822338321638029361206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 1130525561656688652) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385055) (lf 3391835) (lf 6125012669280108625942) (lf 385055)) (node (lf 12819243183) (lf 7822320290746845429784) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 963880277192015936) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 1130525563267301412) (lf 16175177957) (lf 16175177957))) (node (node (lf 117659959222418) (lf 774704900767711243) (lf 7231916395095520575514) (lf 117659959222418)) (node (lf 65424767508519) (lf 9150611967044938924060) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151123) (lf 8634031099575349706824) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 1130517869235929162) (lf 2040053) (lf 2040053))) (node (node (lf 123155772539024) (lf 102263910547514) (lf 7674638261661448142890) (lf 123155772539024)) (node (lf 105015911276699) (lf 954862082686713908) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 1053962168028708954) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 6494019600652427411464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3277113) (lf 792716001010696212) (lf 9740205143287027277830)) (node (lf 129205167055019) (lf 7822122132363240767512) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670170696942895236) (lf 8855464076158700388406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892519) (lf 138002668584980) (lf 1892519) (lf 1892519))) (node (node (lf 1187981) (lf 3457381) (lf 7674593214670058078230) (lf 1187981)) (node (lf 11216124835161333678124) (lf 963853891597418520) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323589) (lf 981901273039798336) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 1130507971483648042) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416393353) (lf 900814488306286603) (lf 8191264180520473935898) (lf 12416393353)) (node (lf 135802505322663) (lf 7527109346167288709164) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531272257522515988) (lf 9150593976835685220424) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 131948912050187) (lf 7231979457584931782704) (lf 12013887651)) (node (lf 1564735) (lf 9150503893848021368884) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1117019159881777254) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 7674755336560062316552) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 1071933684510261260) (lf 155659)) (node (lf 10847144907794593103878) (lf 1026937269984591883) (lf 7453367415764194721854) (lf 10847144907794593103878)) (node (lf 4362592313) (lf 1116991672091082804) (lf 4362592313) (lf 4362592313)) (node (lf 105785658223678075989245982) (lf 1103486371437723656) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 42334217805837) (lf 3342661) (lf 1071946878649925652) (lf 42334217805837)) (node (lf 103915460059301) (lf 810731504266543128) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 1080966172667019322) (lf 13490495625) (lf 13490495625)) (node (lf 16712081609) (lf 1130493676758532122) (lf 16712081609) (lf 16712081609))) (node (node (lf 945853788618670227) (lf 3359091) (lf 7674755344256643710998) (lf 945853788618670227)) (node (lf 12550840499) (lf 819740902544556060) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 119855223881792) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 1103503966308384816) (lf 16175194289) (lf 16175194289))) (node (node (lf 981870491076804746) (lf 981883680853491723) (lf 7453250308979743342630) (lf 981870491076804746)) (node (lf 11511056563710617616408) (lf 9150539918246993887276) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287348821) (lf 8634040113371674230868) (lf 53332287348821) (lf 53332287348821)) (node (lf 1126034063100707004) (lf 6051207670890045292552) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 873787397950750852) (lf 3309863) (lf 7453232280287582666764) (lf 873787397950750852)) (node (lf 1450151) (lf 119856096591962) (lf 999910174259609674) (lf 1450151)) (node (lf 14161633475) (lf 981884780365217846) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 104459510726676) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 918817891968090136) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385855918090) (lf 8634058113476532584506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 1130496975964553252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 7453232287984164061210) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 9150485866255372320796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085524113) (lf 1117021358502264896) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007251) (lf 134702925807678) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 102258876825611) (lf 855775194571587622) (lf 2080595991)) (node (lf 34638576050203) (lf 8264961099116549947444) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1080980467258097748) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7453178234893030866952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 882782498684698636) (lf 13221601413)) (node (lf 32438747504683) (lf 128651317035019) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747289283) (lf 8855392018564662329398) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 134701180551188) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3539291) (lf 7231817313704694988822) (lf 1187979)) (node (lf 16040452267) (lf 9150485864056349065240) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 1080973869248479296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676909) (lf 1103483074916057126) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346069) (lf 837755301926486044) (lf 7010591495007622332442) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 1080949680932519964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698586323) (lf 8043744296414825070664) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 117653516058635) (lf 7231979454286396899370) (lf 1335331)) (node (lf 9224227824150620029098) (lf 1026919677798383668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 9150612004428334268512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 8781415865796572561416) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10268844169) (lf 3473723) (lf 909809593067159572) (lf 10268844169)) (node (lf 8633913991695816810634) (lf 7822194189957278826520) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15503909059) (lf 1035927978309894198) (lf 15503909059) (lf 15503909059)) (node (lf 16040911015) (lf 1130488178931875862) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456905) (lf 3408231) (lf 7231889371298733047830) (lf 11879456905)) (node (lf 11879702701) (lf 8855464059666025971736) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1080980466318344256) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361574202983892762670) (lf 1130514568553513002) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 50029859676187) (lf 963864887586111532) (lf 1071941381092212762) (lf 50029859676187)) (node (lf 9076653869361651925158) (lf 900814488306450476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155184283858) (lf 9150639012831959007304) (lf 134155184283858) (lf 134155184283858)) (node (lf 2039929) (lf 7674476113383164837896) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 8456241163) (lf 7674728336952530599984) (lf 55528894275619)) (node (lf 69823350956091) (lf 954862085505450036) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1103458883646619656) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 8781587002582412951560) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3440925) (lf 7453160222693544607756) (lf 548899)) (node (lf 15503515811) (lf 116557561708628) (lf 909831584239665214) (lf 15503515811)) (node (lf 5033730115) (lf 7896044233139708969014) (lf 5033730115) (lf 5033730115)) (node (lf 15034212570) (lf 1130514566271811592) (lf 15034212570) (lf 15034212570))) (node (node (lf 81000834017453136398098442) (lf 3195211) (lf 828755793682972692) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 8412535036313332006936) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 7822338323837052616762) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122824) (lf 1130504671874973722) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 29138736029701) (lf 3506547) (lf 1071939182068957206) (lf 29138736029701)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 1080987063388209216) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 1103489673193881656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 1080962874132037643) (lf 7674638259462424887334) (lf 1286173)) (node (lf 12416639157) (lf 981879285223211052) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 8412724220483030745172) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 6789077433839769534472) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 765688908372852748) (lf 2483101701)) (node (lf 12416589989) (lf 1117015862219309152) (lf 12416589989) (lf 12416589989)) (node (lf 55530236715075) (lf 1053942375476887606) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772459235) (lf 1130504670935449612) (lf 15772459235) (lf 15772459235))) (node (node (lf 139271) (lf 3539285) (lf 936859778536783892) (lf 139271)) (node (lf 3154468903) (lf 1008889885857677336) (lf 3154468903) (lf 3154468903)) (node (lf 129207314784459) (lf 1008908579568877626) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234498218) (lf 1130504672546062372) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 100615582834835) (lf 774702701744422923) (lf 6494019610548032061466) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 9150539909450900865052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1080987069898653840) (lf 136347898544192) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023635) (lf 1130514570298343492) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 1008908580441292858) (lf 7674755353052736733222) (lf 6375596055)) (node (lf 1414164371814563866) (lf 819754096684089396) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103971162662587912732344344) (lf 1035945570495938646) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 7231862342004387381256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 3473717) (lf 8191264172823892541452) (lf 188423)) (node (lf 90068884532267570048622602) (lf 131949851967499) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713432342661) (lf 8486466144289054965814) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 134701985955860) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187857) (lf 3277151) (lf 8781343815899115896854) (lf 1187857)) (node (lf 8781505959783715651750) (lf 9150503878454858579992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301387) (lf 963882476215304256) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856929895) (lf 1103492970520854566) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 31337759285257) (lf 1026906483658555403) (lf 7453340374375221149722) (lf 31337759285257)) (node (lf 105015777091751) (lf 9150395803058917769260) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 9150548940839411433544) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 134705073340504) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422871587) (lf 125351036977159) (lf 7674755355251759988778) (lf 3422871587)) (node (lf 9224227823600260169882) (lf 1116991671687970868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1080987064327864416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 7453313342881852227592) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3211583) (lf 738675003700232212) (lf 106507)) (node (lf 26941055131685) (lf 774702707247513624) (lf 26941055131685) (lf 26941055131685)) (node (lf 15436792008) (lf 9150666024534118629430) (lf 15436792008) (lf 15436792008)) (node (lf 1892581) (lf 1130496975025029142) (lf 1892581) (lf 1892581))) (node (node (lf 14027202705) (lf 3391851) (lf 8781415873493153955862) (lf 14027202705)) (node (lf 16174686381) (lf 8855491081263790243864) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 1008923970718318656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268774) (lf 1130534359763107882) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 50031738740763) (lf 1053936880133685292) (lf 7453277329477995986980) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 1008900880973955116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8855392030659290234956) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 693629111150739464) (lf 2056427) (lf 2056427))) (node (node (lf 10773348927598900822020) (lf 1053952271081603083) (lf 909823887658270768) (lf 10773348927598900822020)) (node (lf 69823216705567) (lf 8634058110177997701172) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034775) (lf 1103464381204840456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 693631310173995020) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 6272586616372495335436) (lf 1335429)) (node (lf 127005875364007) (lf 1053962166686400519) (lf 999903577189843006) (lf 127005875364007)) (node (lf 11880144581317376901187) (lf 8633913996089433210934) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 53332690018385) (lf 137997836812296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112710479126669) (lf 3342667) (lf 909823886718533652) (lf 112710479126669)) (node (lf 130303739076749) (lf 819738703521300504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 8412670162993851039802) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 7674584209669826576410) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 981870486714056732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1080989262411497536) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 1130517868027969592) (lf 974899) (lf 974899))) (node (node (lf 1279038238836817932) (lf 837769590141796359) (lf 7231952430489609371686) (lf 1279038238836817932)) (node (lf 16711622839) (lf 1053936879261270060) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 8855464092651374805076) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040449) (lf 675614716802023432) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 792710506137124876) (lf 4630618117)) (node (lf 1515685) (lf 1117018061242564708) (lf 1515685) (lf 1515685)) (node (lf 55530505183301) (lf 7822320307239519846454) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 1130517865075179532) (lf 15772442819) (lf 15772442819))) (node (node (lf 253963) (lf 3227993) (lf 114355115524116) (lf 253963)) (node (lf 7449468967) (lf 1080947480969347096) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173263995018) (lf 1053944575842664506) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175177963) (lf 1130514568150859812) (lf 16175177963) (lf 16175177963))) (node (node (lf 100065759912082) (lf 954846693215076376) (lf 7453250302382673575962) (lf 100065759912082)) (node (lf 31339772796967) (lf 9150566931048665137180) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 9150503904843137646664) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 15100780697) (lf 1080966172666970119) (lf 999890383050309670) (lf 15100780697)) (node (lf 105016045559963) (lf 9150422829054728552500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 8634112174264247173210) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8781388844198808289288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3408183) (lf 693636807732150292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 6641530511643681980440) (lf 102815948431523) (lf 102815948431523)) (node (lf 125907840311429) (lf 8855419040162426601526) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 138001460477972) (lf 1892579) (lf 1892579))) (node (node (lf 3288473609) (lf 3514795) (lf 6272640665065582018582) (lf 3288473609)) (node (lf 62126769446957) (lf 8855392002071987912728) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1080976068271767616) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 137999850078246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10330573028832560988180) (lf 85770362912779) (lf 7453367395972985421850) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 8633895976193365557292) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 1130534363252768862) (lf 7986798647) (lf 7986798647))) (node (node (lf 15235063971) (lf 128649974513671) (lf 936842186887659562) (lf 15235063971)) (node (lf 12685058221) (lf 8043681235024925491252) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 9150666049822886068324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 855758701897170952) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155211) (lf 3350935) (lf 855768595756695572) (lf 1155211)) (node (lf 1351106279510458404) (lf 7379508360984463310872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535120437257) (lf 918836583665762362) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999689) (lf 1130507970141470742) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812127763) (lf 3539307) (lf 792716003695263766) (lf 1812127763)) (node (lf 1466419) (lf 774704906270769180) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 1117010363385823296) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 1103489672657010736) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 85232590957989897477251082) (lf 94566456066059) (lf 7453367401470543560740) (lf 85232590957989897477251082)) (node (lf 66524279136309) (lf 1116987273641459756) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856315822102) (lf 981896877409255500) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056413) (lf 828737101985120264) (lf 2056413) (lf 2056413))) (node (node (lf 11611185285) (lf 1053954470104891403) (lf 999895880608448560) (lf 11611185285)) (node (lf 96114251522628260181950494) (lf 9150593965840568942644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 1130493675550572552) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 792710503452540940) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 936825693675880460) (lf 286725)) (node (lf 56628540137507) (lf 112159515197516) (lf 7674755362948341383224) (lf 56628540137507)) (node (lf 12819284142) (lf 1053941277307781172) (lf 12819284142) (lf 12819284142)) (node (lf 105784551419033653416149022) (lf 1130500272620437512) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 24740152582149) (lf 3227973) (lf 1071941381091704852) (lf 24740152582149)) (node (lf 103915728511147) (lf 8633886957998994522136) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101460473106039078920) (lf 1026922976333267002) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974501) (lf 137998776336406) (lf 1974501) (lf 1974501))) (node (node (lf 14161207443) (lf 3309935) (lf 8191210135125922136086) (lf 14161207443)) (node (lf 3959840803) (lf 810733703289798684) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 1053962166686400576) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 1130517867491098672) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073885339) (lf 918833289358835764) (lf 8781559996377811468324) (lf 120409073885339)) (node (lf 66524816023605) (lf 9150503889449974857772) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038103) (lf 9150666036628746534988) (lf 14967038103) (lf 14967038103)) (node (lf 1941725) (lf 74772696432648) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8781343810401557757964) (lf 1335443)) (node (lf 1368229) (lf 1117012563684425818) (lf 999906875724726340) (lf 1368229)) (node (lf 1663171) (lf 918834384642506806) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 1130485979237498892) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 3244369) (lf 101160975794196) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 9150422813661565763608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 58829979607107) (lf 8855401027962940342330) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164155175485482) (lf 1130534358689366042) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 47832447000599) (lf 3539321) (lf 6789149501329412243482) (lf 47832447000599)) (node (lf 31339638464533) (lf 1116978477548437532) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1117019159478976576) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 1103492972131467326) (lf 2023669) (lf 2023669))) (node (node (lf 12684861581) (lf 1080963973643681803) (lf 8781478932684030279718) (lf 12684861581)) (node (lf 16711622809) (lf 7822239241346715402292) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865737) (lf 9150639019429028773972) (lf 66526426865737) (lf 66526426865737)) (node (lf 925761) (lf 6493947543058389352456) (lf 925761) (lf 925761)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 7453340366678639755276) (lf 11074084997)) (node (lf 1515657) (lf 1080992560946429963) (lf 1515657) (lf 1515657)) (node (lf 97926681079912863791333380) (lf 8043699250522946633782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 1130534357749841932) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647199) (lf 3440987) (lf 6272586621870053474326) (lf 647199)) (node (lf 16040468655) (lf 8265042148516679974936) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 981894675969933376) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 810733698323546123) (lf 7453277323980437848090) (lf 1253401)) (node (lf 30239992635415) (lf 1026906485403975708) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 8855392028460266979400) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 134703731114058) (lf 2007269) (lf 2007269))) (node (node (lf 15033663640) (lf 112155286831115) (lf 792726998811541546) (lf 15033663640)) (node (lf 105015911211163) (lf 963869282075672628) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 9150666044325327929434) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10268778629) (lf 3359035) (lf 828744798566531092) (lf 10268778629)) (node (lf 129205167022243) (lf 9150287705672744402968) (lf 129205167022243) (lf 129205167022243)) (node (lf 8412670172895966150788) (lf 9150611981338590085174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 16442392596) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456909) (lf 3506533) (lf 747680007421476886) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 9150566928849641881624) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 1008922871206674496) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 1103489672254357546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101165338640520) (lf 918828887084204043) (lf 8781559990880253329434) (lf 101165338640520)) (node (lf 135802505322647) (lf 8043618180232095678508) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531270608053633044) (lf 1008916276150272072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235113123) (lf 131950724382784) (lf 7453340386469849055280) (lf 15235113123)) (node (lf 35738356244535) (lf 7896161325630509187124) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1080992561886003306) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 909801897425715208) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3293467) (lf 6124994649384040972300) (lf 286731)) (node (lf 10847144912193109417990) (lf 1053958868151468043) (lf 7674728344649111994430) (lf 10847144912193109417990)) (node (lf 4362592305) (lf 837769590544482358) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 1130507969201946632) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 80999653353768227677749252) (lf 3457353) (lf 828753594659684372) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 6863008534118911098904) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712329) (lf 1116994970222854202) (lf 1712329) (lf 1712329)) (node (lf 2040049) (lf 1130494776270176282) (lf 2040049) (lf 2040049))) (node (node (lf 29138736029715) (lf 3391859) (lf 909809594007109654) (lf 29138736029715)) (node (lf 12148170915) (lf 837755296893321244) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 1026943867054456896) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 1130525564072607792) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983818403978) (lf 981883684142137396) (lf 6789194543922755797030) (lf 981886983818403978)) (node (lf 11511308765289750364184) (lf 963864886713696300) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 48934106603593) (lf 9150548947436481200212) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735135) (lf 6124994647185017716744) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1089541) (lf 3326247) (lf 7674593209172499939340) (lf 1089541)) (node (lf 12416508041) (lf 1026943867054456843) (lf 1071967769371279434) (lf 12416508041)) (node (lf 15235375299) (lf 1008906378532094006) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 1130496974353940492) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980976582794) (lf 3424597) (lf 909834881834975252) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 954846689523925016) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385788735498) (lf 8855419042361449857082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 1103478676735262756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 7674593216869081333786) (lf 84023517546404981246148614)) (node (lf 1387139475112755220) (lf 900805695837372444) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 132506252353681) (lf 128651317035072) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 138001460691006) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 102263910039610) (lf 7453367402570055188518) (lf 4228112411)) (node (lf 32439015923739) (lf 8633895980591412068404) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287234073) (lf 1117009264277127252) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7674539163777948139528) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 8191237151226128269324) (lf 13221798021)) (node (lf 58827831877675) (lf 128652189614186) (lf 58827831877675) (lf 58827831877675)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 134701314785300) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 3162463) (lf 7453178242589612261398) (lf 1433745)) (node (lf 12819226791) (lf 900803496814116888) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 1117002666804314176) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906480301) (lf 1130504672680280102) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759301641) (lf 85766202163211) (lf 7453313352777456877594) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 1116978477951549468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916739) (lf 8265105225299742343240) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 134704133767248) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 119852807749643) (lf 7453340383171314171946) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 1035926877187342388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 8855491120846208843872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7453277314084833198088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13490135177) (lf 3506491) (lf 936831191234035732) (lf 13490135177)) (node (lf 8633913990596238000266) (lf 8043555118842196099096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14362935490) (lf 8855491097756464660534) (lf 14362935490) (lf 14362935490)) (node (lf 16577781927) (lf 1103472078725873686) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940553) (lf 3424615) (lf 7453250300183650320406) (lf 14026940553)) (node (lf 132503030849709) (lf 9150611964845915668504) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 1117009263874179136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090855) (lf 1130517867088445482) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50029725442067) (lf 1008900880973791243) (lf 6789149506826970382372) (lf 50029725442067)) (node (lf 9076653869361651925142) (lf 918828887084367916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134154714497220) (lf 9150666034429723279432) (lf 134154714497220) (lf 134154714497220)) (node (lf 8120901689) (lf 630578720528236552) (lf 8120901689) (lf 8120901689))) (node (node (lf 55528894341157) (lf 9329164352) (lf 882802289893998640) (lf 55528894341157)) (node (lf 69823350956087) (lf 8043744285419708792884) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 999873890375893000) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 675616915825278988) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 1053959967663112203) (lf 8191264200311683235902) (lf 12282355879)) (node (lf 5570601027) (lf 8043618185729653817398) (lf 5570601027) (lf 5570601027)) (node (lf 15034212566) (lf 1103496267042521096) (lf 15034212566) (lf 15034212566))) (node (node (lf 81000834017453136196747268) (lf 3244363) (lf 909820588183601172) (lf 81000834017453136196747268)) (node (lf 103915728511117) (lf 8633895965198249279512) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 8043699252721969889338) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1130507970409906202) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3539315) (lf 6125057707475405668378) (lf 46732801155093)) (node (lf 12282388627) (lf 837755301054070812) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 1117015860944044096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174948529) (lf 1103492971728814136) (lf 16174948529) (lf 16174948529))) (node (node (lf 15944730714125) (lf 1116991672963498036) (lf 792724799788285990) (lf 15944730714125)) (node (lf 101717107974297) (lf 9150593961442522431532) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769431) (lf 8634085149367948017748) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040505) (lf 7231799291609604079624) (lf 1040505) (lf 1040505)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 8191120057635816423436) (lf 4630585349)) (node (lf 11879620745) (lf 123153758814219) (lf 11879620745) (lf 11879620745)) (node (lf 46734412128323) (lf 1080963973643763766) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 1130507969470382092) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 3359063) (lf 111056580591636) (lf 253969)) (node (lf 4228243499) (lf 1026904284635594776) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 1026922978078392378) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234301610) (lf 1130507971080994852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 810731505138958360) (lf 6789167515727921758234) (lf 118207768879251)) (node (lf 1098981675319574692) (lf 954848891365916700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080987069898621072) (lf 7822338331533634011208) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023603) (lf 1103496271069052996) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1053944574500093959) (lf 909818390100131878) (lf 6375858207)) (node (lf 1414162721943142426) (lf 837768491032854580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048106303450790821912) (lf 1117010363788755030) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 7453223270889304653832) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3506485) (lf 8781559983183671934988) (lf 319495)) (node (lf 90068884532267569981440010) (lf 136347898544139) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 9150548930943806783542) (lf 117111478853765) (lf 117111478853765)) (node (lf 1612353545167495266) (lf 138000520839188) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 1140957193) (lf 3293535) (lf 6125057705276382412822) (lf 1140957193)) (node (lf 1450033) (lf 8265096191712208519192) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 981896874993221696) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574827) (lf 1130514568285077542) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48929945329673) (lf 1053928084040663068) (lf 7674701303260138422298) (lf 48929945329673)) (node (lf 105015777091735) (lf 6863008545114027376684) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 963880279876485192) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 138003608223832) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 125351036977163) (lf 909820589123387434) (lf 11208532131)) (node (lf 12685107381) (lf 98964502741044) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 1117015861346893920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 828737104132898824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 221195) (lf 3244351) (lf 747682203089190932) (lf 221195)) (node (lf 26941055131661) (lf 6715425574329711493144) (lf 26941055131661) (lf 26941055131661)) (node (lf 15436792002) (lf 1080963974583681078) (lf 15436792002) (lf 15436792002)) (node (lf 16712081639) (lf 1130500273559961622) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 3441003) (lf 7231916392896497319958) (lf 1204243)) (node (lf 132503030833297) (lf 9150638986443679940632) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854107422429315212) (lf 1026938369496236096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 1103483075587145776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50031738707987) (lf 1080958476085461003) (lf 7453313358275015016484) (lf 50031738707987)) (node (lf 1515577) (lf 1035922479140831276) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 9150539935839179931724) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 747672307484491784) (lf 2056411) (lf 2056411))) (node (node (lf 11611185315) (lf 954875276826345483) (lf 8191264192615101841456) (lf 11611185315)) (node (lf 96111964126363120197550110) (lf 9150566944242804670516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 1130485978969063432) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 738667307118788620) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 6493947545257412608012) (lf 1597573)) (node (lf 1035927981531652258) (lf 1053962166686400523) (lf 7674755369545411149892) (lf 1035927981531652258)) (node (lf 1614019) (lf 8855274924974350483510) (lf 1614019) (lf 1614019)) (node (lf 6510338129) (lf 1130525561388253192) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552868493) (lf 3375437) (lf 936845484885409812) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 837753097870065688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033081294923) (lf 8634031091878768312378) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 1130517866014703642) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 738675007189975066) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1008892084880932892) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1117018059967332416) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 134702523154488) (lf 811091) (lf 811091))) (node (node (lf 156132597465100) (lf 837769595577647158) (lf 7453313359374526644262) (lf 156132597465100)) (node (lf 136901614297241) (lf 1080958477025542188) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882073) (lf 9150611997831264501844) (lf 66526426882073) (lf 66526426882073)) (node (lf 991345) (lf 8781325793804024987656) (lf 991345) (lf 991345)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 7010591487311040937996) (lf 2483200005)) (node (lf 1351817) (lf 125352782102539) (lf 1351817) (lf 1351817)) (node (lf 55531042054213) (lf 7896107283534492270646) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 134699570364428) (lf 15772442787) (lf 15772442787))) (node (node (lf 385035) (lf 3277145) (lf 1071971067906097172) (lf 385035)) (node (lf 7449600047) (lf 1116976278525181976) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 1080966173606936634) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726117) (lf 1103496268921569316) (lf 15906726117) (lf 15906726117))) (node (node (lf 117657945956498) (lf 1026904284635267083) (lf 7674611231267590848538) (lf 117657945956498)) (node (lf 34638441930791) (lf 981870489130188828) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933443) (lf 7896161336625625464904) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763))) (node (node (lf 15100780689) (lf 1080966172666970123) (lf 1071947978161979430) (lf 15100780689)) (node (lf 103916399648939) (lf 837768495193604148) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909840411) (lf 8855473103149164445786) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 6494001586253917896712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 738672804676943892) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 6862891440528599253016) (lf 129204227498147) (lf 129204227498147)) (node (lf 8412670172896167502018) (lf 9150566945342316298294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958119) (lf 134703328296980) (lf 1958119) (lf 1958119))) (node (node (lf 5435957257) (lf 3375461) (lf 6494001593950499291158) (lf 5435957257)) (node (lf 62125695672337) (lf 9150539907251877609496) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849485) (lf 1117004865827602496) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833871) (lf 1130525563401519142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10330573028832560988168) (lf 85771236130844) (lf 8781532969282489057306) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 819749698637578284) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369429) (lf 981894678385999944) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 630578715964833800) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 128649974513675) (lf 999892582073565226) (lf 11476983971)) (node (lf 12685058205) (lf 8265042163909842763828) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 1080989263351119972) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1269899) (lf 3547567) (lf 882790193923571732) (lf 1269899)) (node (lf 1351106279510458380) (lf 7527082313574408159256) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933166948361) (lf 954865381221597242) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040039) (lf 1103492969447112726) (lf 2040039) (lf 2040039))) (node (node (lf 3422773267) (lf 3162479) (lf 7453313350578433622038) (lf 3422773267)) (node (lf 3691421747) (lf 6715425576528734748700) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 117656200593472) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 1130511270421233712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85232590957988797898440714) (lf 94567329153068) (lf 882795692824231972) (lf 85232590957988797898440714)) (node (lf 35737953558553) (lf 94566456229932) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038163) (lf 9150593979034708475980) (lf 14967038163) (lf 14967038163)) (node (lf 2056381) (lf 855758700151996424) (lf 2056381) (lf 2056381))) (node (node (lf 12148056197) (lf 1080976068271767563) (lf 7231979461982978293816) (lf 12148056197)) (node (lf 105015911309487) (lf 1008905281033994292) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 1103473177297993736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 828739301008375820) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 76971719688204) (lf 548869)) (node (lf 56628540203047) (lf 981901276328181844) (lf 909828285704781880) (lf 56628540203047)) (node (lf 105015844192430) (lf 9150666023434607001652) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658228184424664121374) (lf 1103483072902791176) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 42334217707533) (lf 3260741) (lf 909817289648668692) (lf 42334217707533)) (node (lf 97318390292621) (lf 8855247886883911794712) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1035930175722225722) (lf 14027399365) (lf 14027399365)) (node (lf 2040037) (lf 1130525562327777302) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 3342703) (lf 7453367393773962166294) (lf 12013756563)) (node (lf 3959840787) (lf 819740898383806492) (lf 3959840787) (lf 3959840787)) (node (lf 44535523156041) (lf 1080983764853276736) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194349) (lf 134701986283568) (lf 16175194349) (lf 16175194349))) (node (node (lf 120409073868947) (lf 954862082686615563) (lf 999889283538681892) (lf 120409073868947)) (node (lf 66524279119897) (lf 8412670155297269645356) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577650839) (lf 1117004866230616140) (lf 16577650839) (lf 16577650839)) (node (lf 1941693) (lf 1071931485487005704) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7453223273088327909388) (lf 1597587)) (node (lf 12416589991) (lf 119855223881735) (lf 1071964470836396100) (lf 12416589991)) (node (lf 1728707) (lf 954863182198341686) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 1130488178260787212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6346382602072256233604) (lf 3342673) (lf 882809985133166612) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 837753102030815256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99739700883462732043010058) (lf 963872583295090746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 1103473179177041956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 30238650327059) (lf 3187075) (lf 7010510430214329516058) (lf 30238650327059)) (node (lf 1387139475112869924) (lf 85770363207708) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 132505178579089) (lf 126452293746752) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 14832345229) (lf 100064887291958) (lf 7231979452087373643814) (lf 14832345229)) (node (lf 1116994424628740248) (lf 7896026217641687826484) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 48933972287513) (lf 1053958869493825620) (lf 48933972287513) (lf 48933972287513)) (node (lf 794689) (lf 7010456377123196321800) (lf 794689) (lf 794689)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 855760900920426508) (lf 13221568645)) (node (lf 828759099600830600) (lf 1117021358502264843) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 918834387998048310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1603336999258325028) (lf 137998775795732) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 3473755) (lf 6493947550754970746902) (lf 647215)) (node (lf 11745452199) (lf 8633977029991542095896) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1008916274136809536) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 810733704162213916) (lf 7674638252865355120666) (lf 13745439023113)) (node (lf 34638307581975) (lf 1035913684658733084) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 9150539933640156676168) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 138002265997386) (lf 2007253) (lf 2007253))) (node (node (lf 15033663632) (lf 116553870213131) (lf 7231952432688632627242) (lf 15033663632)) (node (lf 102816351084699) (lf 981883680853590068) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 1080983765792981082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 7674611221371986198536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3391803) (lf 855766396733407252) (lf 110511187370117)) (node (lf 6862972516324592599178) (lf 702645113209454616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412670172896167501956) (lf 1026920779055136822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 138003608223764) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 3539301) (lf 8781397859094644441110) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 981868290106933272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510062301325) (lf 1026937269984591936) (lf 121510062301325) (lf 121510062301325)) (node (lf 110621361578709332567638062) (lf 1130511270018580522) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 954857684640038923) (lf 8781587012478017601562) (lf 1269787)) (node (lf 135801968320663) (lf 8633913990591875072044) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522401300) (lf 9150611991234194735176) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 8338730055520019054755) (lf 136347495432203) (lf 855780692129726512) (lf 8338730055520019054755)) (node (lf 35738356244527) (lf 8265096207105371308084) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1117021358905032810) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 8191264170624869285896) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 6272568601973985820684) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1080980466318344203) (lf 882809986475393086) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 7527109351664846848054) (lf 4362543153) (lf 4362543153)) (node (lf 123160269373654) (lf 1103489669972656136) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 81000833945388945089052676) (lf 3490121) (lf 909818389160312852) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 819738699360550936) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 102263037624378) (lf 14027399305) (lf 14027399305)) (node (lf 1974473) (lf 1130496975293464602) (lf 1974473) (lf 1974473))) (node (node (lf 29139004497941) (lf 3424627) (lf 8781559988681230073878) (lf 29139004497941)) (node (lf 12148170899) (lf 7822257242551085383708) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1035951066443415616) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177937) (lf 1130534360165761072) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618171440365453450) (lf 1026919677798285323) (lf 7231916401692590342182) (lf 8043618171440365453450)) (node (lf 11511308769138242404376) (lf 8634058105779951190060) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 66526426882133) (lf 963886876946251860) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523735103) (lf 6272568599774962565128) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 872488965) (lf 3162411) (lf 747674509863337996) (lf 872488965)) (node (lf 1515687) (lf 1053965465221333003) (lf 1071978764487606360) (lf 1515687)) (node (lf 1613893) (lf 1026920777310011446) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1130500272888872972) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 3473749) (lf 936856480001851412) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 963853888912883736) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 981886981804605498) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 1130500274499485732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279848181766) (lf 9328656391) (lf 747682206444732442) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 9150503880653881835548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 1117024657037197376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 1130525565012131902) (lf 2056439) (lf 2056439))) (node (node (lf 6375596059) (lf 954865381221548043) (lf 8191237165519779430438) (lf 6375596059)) (node (lf 1414164371814629418) (lf 8855256909476329340980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769369) (lf 9150593984532266614870) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 693629115311538184) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882795696314450053) (lf 3391797) (lf 7674755338759085572108) (lf 882795696314450053)) (node (lf 90067113590792198824411146) (lf 1117024658312331376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 954863185017077814) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 137999849668628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433739) (lf 3211615) (lf 693636811892932630) (lf 1433739)) (node (lf 16040452263) (lf 7822338305145354944536) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 109959619084352) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855504637150434525356) (lf 1130507971215212582) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48929945346057) (lf 85771235622940) (lf 828746999737548826) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 6715425585324827770924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 8634040106774604464200) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 1130525566220091472) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885984291) (lf 119856096297024) (lf 855777393594843178) (lf 2885984291)) (node (lf 9224227824150619963546) (lf 1053941275965259828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 9150639026026098540640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 792708307113869320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900803498022609028) (lf 3522875) (lf 82469277843476) (lf 900803498022609028)) (node (lf 8633913991695749628042) (lf 8633850929201975492632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15436677314) (lf 9150639002936354357302) (lf 15436677314) (lf 15436677314)) (node (lf 16175128805) (lf 1130493676490096662) (lf 16175128805) (lf 16175128805))) (node (node (lf 1450129) (lf 3457383) (lf 7674611229068567592982) (lf 1450129)) (node (lf 16174686383) (lf 9150620972045170425880) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 116556688949312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 138000118513706) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738724379) (lf 1026915282369413164) (lf 7453232293481722200100) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 963864884029161516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 1080973870188331080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264353848) (lf 8781280757807751200776) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10773132750418740527108) (lf 918844280247222283) (lf 8191237171017337569328) (lf 10773132750418740527108)) (node (lf 34638576148511) (lf 8855401024664405458996) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832738461) (lf 134699301371912) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 1071931485487562760) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8781325796003048243212) (lf 1138821)) (node (lf 15503581351) (lf 117656200593419) (lf 8781560010671462629438) (lf 15503581351)) (node (lf 5570650179) (lf 8412553067204515938358) (lf 5570650179) (lf 5570650179)) (node (lf 14967062742) (lf 1130517864806744072) (lf 14967062742) (lf 14967062742))) (node (node (lf 95117487743109) (lf 3260747) (lf 93464394285076) (lf 95117487743109)) (node (lf 130304007577741) (lf 8855256894083166552088) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 8633995063081749282874) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 1130511268944838682) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 46731190509573) (lf 3252619) (lf 6272631660065350516762) (lf 46731190509573)) (node (lf 12550824099) (lf 900805692213428252) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 123153758814272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 1130514569493037112) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 156132597514260) (lf 98964502642699) (lf 8781442903887011250214) (lf 156132597514260)) (node (lf 136901614297269) (lf 1008900882987483180) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040497) (lf 7453160220494521352200) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 7453277316283856453644) (lf 1409392645)) (node (lf 1450149) (lf 1053967664244621323) (lf 1450149) (lf 1450149)) (node (lf 55531042021443) (lf 1116992771199598646) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1103489670241091596) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3490135) (lf 999910174259494932) (lf 385041)) (node (lf 7449468971) (lf 1035911484024553496) (lf 7449468971) (lf 7449468971)) (node (lf 981896882577490058) (lf 1035930177333149754) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224435015574619766954) (lf 1103489671851704356) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 118209782161559) (lf 837753097467133963) (lf 7010528444612839030810) (lf 118209782161559)) (node (lf 1098981675520925860) (lf 9150548916650155622428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 134703328460868) (lf 2056403) (lf 2056403))) (node (node (lf 10551960982613777399830) (lf 1053944574500093963) (lf 8191264187117543702566) (lf 10551960982613777399830)) (node (lf 105016045559987) (lf 7822257255745224917044) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584074776) (lf 9150593986731289870426) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3285391) (lf 7674584199774221926408) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3522869) (lf 999876089399148556) (lf 1122313)) (node (lf 102816082665643) (lf 136348771008632) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 963870384271835190) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 134702522892308) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288473613) (lf 3318163) (lf 7453223278585886048278) (lf 3288473613)) (node (lf 35737416622125) (lf 8412670144302153367576) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 1008918473160097856) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 1130517866820010022) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48932092846101) (lf 1080949679992307723) (lf 855768597501820954) (lf 48932092846101)) (node (lf 101717107859607) (lf 819749694476828716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 134706147213400) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 125353654517824) (lf 8191264189316566958122) (lf 11476967587)) (node (lf 12685107373) (lf 7822320306140008218676) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 9150621013826612281444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 7231979435594699227144) (lf 3244301) (lf 3244301)))) (node (node (node (lf 352267) (lf 3277119) (lf 765696601867108372) (lf 352267)) (node (lf 24741897609229) (lf 6862999526919656341528) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1116992771602710582) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 1103483073842315286) (lf 16175128777) (lf 16175128777))) (node (node (lf 1543675923) (lf 3457387) (lf 7453277321781414592534) (lf 1543675923)) (node (lf 16174686353) (lf 1080947481909264408) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 1053959967663112256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796782) (lf 1130504673351368752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295883) (lf 7231979450987862016036) (lf 85231410240267290920763402)) (node (lf 35737953558581) (lf 1053936877918748716) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856315822162) (lf 954875279644983372) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056379) (lf 765686706262409224) (lf 2056379) (lf 2056379))) (node (node (lf 12148056227) (lf 981896874993221643) (lf 8781560002974881234992) (lf 12148056227)) (node (lf 96114251527134608856825886) (lf 981883683269722164) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 1130488177992351752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 747674506507747340) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 7010456379322219577356) (lf 1204363)) (node (lf 11879637157) (lf 1053962168901124186) (lf 909834882774548548) (lf 11879637157)) (node (lf 13624713411) (lf 9150422830154240180278) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1130534357481406472) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 95118293049477) (lf 3457357) (lf 96762929217556) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 7822257240352062128152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 50032947060803) (lf 9150539925943575281722) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 134700509888538) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 8781388854094412939290) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 1026906483658850332) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 125352782102592) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 1130525564609478712) (lf 811059) (lf 811059))) (node (node (lf 10537361549) (lf 100064886784054) (lf 7674674288259443916838) (lf 10537361549)) (node (lf 12416622745) (lf 1116987274044571692) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 9150621005030519259220) (lf 53332287332425) (lf 53332287332425)) (node (lf 991329) (lf 6051225685288554807304) (lf 991329) (lf 991329)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 7453313345080875483148) (lf 4630683653)) (node (lf 12416589961) (lf 1053968763756265479) (lf 12416589961) (lf 12416589961)) (node (lf 55530236715013) (lf 8265042165009354391606) (lf 55530236715013) (lf 55530236715013)) (node (lf 8634112179769926238370) (lf 137998105247756) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647179) (lf 3342681) (lf 122052099637268) (lf 647179)) (node (lf 11879702699) (lf 83571339952152) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173196812426) (lf 1116994970625966138) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726093) (lf 134701180977188) (lf 15906726093) (lf 15906726093))) (node (node (lf 963870386017198226) (lf 1080947480969019403) (lf 765696604954247194) (lf 963870386017198226)) (node (lf 34638441930775) (lf 9150593952646429409308) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691))) (node (node (lf 15100747921) (lf 1116994971498381370) (lf 6789194546121779052586) (lf 15100747921)) (node (lf 103916399583387) (lf 900818886352961588) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224275530) (lf 8855491117547673960538) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 6789149491433807593480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 747680004065902612) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 702645109048705048) (lf 129205167038635) (lf 129205167038635)) (node (lf 7822338331541218279556) (lf 981884782781349942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 134703730999316) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219409) (lf 3391845) (lf 6789149499130388987926) (lf 5436219409)) (node (lf 62126769446929) (lf 954846692342661144) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 112158642372672) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 1130534359494672422) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268893321) (lf 837764092583575559) (lf 7674755346455666966554) (lf 10268893321)) (node (lf 100617327796375) (lf 837764092986343468) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 8412724213885960978504) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 5534653800828964536328) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013854883) (lf 128652189450304) (lf 7453313364872084783152) (lf 12013854883)) (node (lf 12684992669) (lf 8855337974269622157364) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1117018060370149476) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1400971) (lf 3457347) (lf 909811792090447892) (lf 1400971)) (node (lf 1351104630041640972) (lf 7822230218754297856024) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933703852041) (lf 963872580610555962) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892553) (lf 1130514567211335702) (lf 1892553) (lf 1892553))) (node (node (lf 5570256915) (lf 3244399) (lf 828744800714293270) (lf 5570256915)) (node (lf 3959857203) (lf 810733699129049116) (lf 3959857203) (lf 3959857203)) (node (lf 6375989323) (lf 1008926169741606976) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 1103492971191943216) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957989897410068490) (lf 837768490630152203) (lf 8191237164420267802660) (lf 85232590957989897410068490)) (node (lf 66524816023607) (lf 7822320301741961707564) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976631447) (lf 8855464088253328293964) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 882780298318872584) (lf 2007277) (lf 2007277))) (node (node (lf 15369412773) (lf 1117004865827602443) (lf 7453340390867895566392) (lf 15369412773)) (node (lf 105015844192430) (lf 1026919679543509044) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451359) (lf 1130494775062216712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 855760899175251980) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p41810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x774137530d8592100a060c0c126063c3a060d30d01821df43bc82d5053e4c7e16492f2a63b0ab402a877701921f843d98401104e0ce4104531b94da4c6619c840095f72bec41152cd8eea4b3496a8f5125964b6a98bc1ab02514c46166836ea61b4c4c19c930d01820a4c787823d1c3e036c028828d1de60aac3bb8403059a3b7c7348a6d0062208c3d587c72622016c790814706aa3a2298ac19f25f14c4606d80510f8e4c42989c77708014c46734803102a6016a987c92710454c360609303112d4bfe4948806912f1df43bc87770ee60a8c153807f0592225a97ec0cd08054b7e153889783ae09ba060d2c71de603049818f0f04ea391407192c71de64c0c78780c104ea391403d82731d8a012496f8f21014e39a40cf8ea525fa064c44b52fd82ae3d6244bd2c71de64c0c7878e69055601dc3ba80f925fe225c744805303564bf409487f90f661f8406492fb25963d2c985cf5b261313e49784897a5fe03049638ef326063c3c13a8e4500f609cc7628049014e02ac44b92fb1e9616f47ad93078b0a4c163ba8616a5f71dd4964c7732525225e3ba8773112e4b2296cc0c92517201c550c9290fbd225e78782751c8a39a407c84c1055601ec03b87790eea1dcc97d8f510e2e13e498292d91eb62a8444b87b7101605f41268dbf05b63412550c0770eee1dd4255824d154206ec945530582f2201c40587af0f6e1f7c44b80c90012129a97dc4c10eea496c2728f5b1e7e4b2c0d792faa5ff4c0c06092c725fe3bca981c77726030b0c20152ff9e1e09cc06d8ec5047a387a97ed2df1e421ddc19c8341080e0b3476f52fb882605e4253880b1206225a97cc7770eea4bde03e818ca5bf4b7c97952f58f561f1c02d52f38eee100a96fc7770802033406792c71de603041618f0f04e63b1413a8e450092029c1668edf06720d54744819f25bd4ba63fd890310514b7e75280fb0356015473482391c3e051c01880db172f04a402d8b938fea2bee49387c694e724a43f540c18eea03045c9879b16e125f626084a6818303043bb872f0e4e10045be92df06aa3c844be8b8d026e29cc1c48771173d25f63bb8b6912fa4b5c752816f15f61dd43b985730c2e3d6c2f985bd172e3d2c0dd84bf004e04f296fc7770182100c1668b7d08021ce4397836f07361e845cf52dd925a242a963c7770ee601fc96e42e389ae12ea060c0c10eee1004201833906c20aa416182c91dbe3c3c779805503a2082441187ab10861e6c3cb82e2818303043bb87751d124b7c7ad84030592185c779857325d203d407d92c6a5e3496c7a852ef810212fa96fce8901821ddc3ba85fb25c616f4752807d03224b7c07a92e91de54bb60e792eb864a00f40f752e980a61ddc200840306720aa416681311dbe4b9e3fe81d104124b963dd882aa5c71dd43b992c891e724ac47952e1905603243dd87e4a5af1ddc3ba92d6a5bf1ddc3b992dd859209aa96dd25b1eb503063bb80c108052e463bb8355080129b60e882088183030c06080bb016a1ddc3ba80cf059a0b0c16492d91dbe3c3c7798f5b03a2185c2b9840106720824411882510521eac3d787b7108620c43fd82e1049e29b4752819101ea04047448e69025a052c7ac4a6d8eea1cbc39381ab02e63a241aa81371e421dc4536838917214b663bb8775036606bc7448ea525af04040c852d585c24b4e06492d190864b3e49387dca59b1dd43b980df05c2210c3d587dd019213e496452cb8eea1dcc27f92c9a5263d2a963cea5258b1ddc3ba92c380fa064295cc77710bf0b4420145698e8e113c2f585688f871f0c42f41e1a57221920efc1df03c21d02960c13706dd4afe0b78196909f24ac42752bd8e924af22bbc7590aed4af6184833090b324b442c52bb8e8e15242f6856aa57324b442652b78e8e0c2c19852b58a76158a959c1250699243e4878722a563204c456c91f11592006460892d10211f063e088008f8b1f1446085bea55f22a4956c92d118122d649688b4a557204c428c91f10a14aa629f85c0a54f0094013863ea54b0b2413352a3858e09a22a3c53b0a8e110c00a8881124e1ea2950c6bf0bc212cc276529f8b1a4a7629c856083b307640eb928ca5370f34946807f03ae0b24134529983ae0a2c13352978b0a15f40855295884a12da949c081084a12fa948c2e510464a3e493884287a31ddc1eb83d0a51b1ddc1e8528b8b0a183a944c92710e14a1e237876308d94a1648187faa50711bc940c65b0cc21d0293fc1d903b61d0293ec76308dd49ee074815f038149e62f384f2a4ef1cc439d8588a4eb13e428c527381d2057c0e152718b76496c93048cd924e2332937c5e709ed49b65bd83d7191949ae366878aa4d3188c29a52678ee61ddc65d5265858a1bea25bc081096d498e312878a8c3f187c3c552619c2616f470e52558102107c92a525f890e497620e846ea4b7188c3095259891e11ba92bc0ed092a01ba92ac4d1096d494e247846ca4a3123c29a524f8bde0f7c3c5524d8bde1e2a925c1dd04cd492648d88df9256237a923c7370e561b34922c5e70f15490e39f8733073208641b752418942171291fc66b246d14ae29580d0a47b04240c5523b8a9a153c015523986060f941d7523783ba0b1c10e4c518be614fc2df4c3da46a30f42d58c50a46b16542cc8c3ea46733ec68a8593199948c628785131af9) (ReplayFast.packedGroup 6 0x36c9b787bf0e2e36fc6f285f50c4e37323dfc07b091a039c92f846f01563a5c20884c1006a3a84254847d1136017c3df87d0a6df1dcc36b82db1a5949c60e8805526dd286e06088ff265a49c450d53558eea037c92d8ed694371a643ba877314364c1c76e5271818223fc34c850109364b5c99888970f6e0ac43b9805503a24d549b8927126ee4de43d588430e020ba43cd87a11bca1a346f353798fba20bc064817304a94dde3ba87731b861b5c9bb527184e24b5c3ba877301a6037c06d80d705ba4dcc9ba92711b864dde6df868d0f2a37029bad3071e9d49c6938936309324d829b9d3071c854dc60e880550d324dbe158936d8eee094441887af104a4c6a96ec72325ba23729aac0c111fe1a643ba8773143716f43c6c78d1b8523fe96b9331112e03043db82b1265a1ddc3ba87731d8e3a3c02a9293260e286c7758ef10a0206bc2de80c90fbe1f843d787b3100e224c41388ff26aa4dae98c8208a6bf1b5c3698dc2a6ab09c43b9877525263bac2808779001e004c0e68179095a129c75581930da61b6c0458dc7145638b438b934b81ce4ca602480a691ff015428082b101921f7c3d788930fba1eac421931d05ca004c36984ac912f4b5c06087b705624cb43ba877325264c1c47f88971d8e3bc47478eeb0a0601e450d8055260e3bc43bb81af01921f843d98401104e0ce41064a1b81a6037c06d80d71dda38049a58e2c912f1ddc3b9807f059209ac9aa8491112e010c9af48ffa60e4b5c06087b705624cb447f8ec30d3236ec7468a1b1db936ee03b805503a22e44682c25117e720945c7c9291061286e060932d0f6e23fc76186990a02092403b82b10efa1de43ba8773035e16f450d8dbb171e19f433c829f03f208ec6e08dbf17e6341406492d50fc20e143d98ecd104e2e42682c7750ee60b7c6824ec380ee4c1c3b9877525264b5c74d8ed51e9206bc0e88503263a034c06f80db01ae3d0c709934b1c7128fe0218d5891ff01dc98387730eea4a4c96b82b104e209cc13a8a3f0e060b6c16e88ff1d363b547a481af00aa2e4428192e09093212441348ff8eea1dcc28086991d8623fc02a936d143523fe28086991d8601dc3ba877311fe1ecc4138b911d1a16f468248ff8eea1dcc3f088ff01921bac2ff8d049d8701dc7218ec31dba3d3c03d804900aa039c0558b91098213944128f3b0f5e104c9944a3fa60e4b5c158936b0a021a6437288ff0f66209c51f8edd148701545c84a3f8eea1dcc5218679147e4dbc6dd4a438eea1dcc5218dbf26df2e449b6c5bd1d194dae13a827304e201dc98387730eea4a4c96b82b11c723a6c76a8ebb1e9201545c880490a0606bc41288270f5e1ecc40387e111fe032437280df049a3d0c03d87730eea4a4c96b8e9b01ce029c98381931e9206bc9b4c17701f239829b3c7dd124e1f4a9aac7770ee601fc164826b26aa225a9afc0e126bd4d9606b827905c94d8e03d8043014d4d869ae935f82be01ba9aec77d0ef6010c0d4535b81921efc3f353598fc203229aac07b0eee1dcc164826b080e0a341aa8246a6a3208c5c8532b8f760b92982c1cb04dd2e460e8820a8f6f4cb406093052656034c3db8b910086057c9a6c49100dd4d2e021934782be356624c806e97233b2498f8ee103a24b5c74880d301620aec02a87750ee6381406e8f051722496c1238f0d00924d1c3d7882504161944949848d24be3c0477e86990b7a35649a4c47d1e114d1e03d93511062224c1718f010d3216f412884ab04e2130405542e380f61dd43b982e28f6f4cac05a930501824cb476482bb00aa39d498f8ee103a24d1c702931526963a4410480fb10521edc3fd8129028e39529a3d32d1d920304982931f1dc2074473a932b016a0aec02a82451dee0d0498a82091d2220a407d87b70ff604a40a88f08a6574c1403d932d1d9203049aa931f1dc24d1c995934ca68f07449a882bb00aa1dd43b992d71d224d1c105865125264d2478080c90d321f7c3d78893260e3c342de8dc3095a1b5c2088dbf26af1a3c2375347a5ae3a449a882bb00aa209c3d987e1268e03229aac7770ee601d403b8e911dc24b141649353804a09ba9a6d3510576015406487e10f66209c9a580550eee1dcc1048a6d03963b84164826ea6971ddc98c532ba62a4caa982c77708024cb4060934b1e0a3b2444b92c71dc2074415d80550672082441487b70ff6209c3d987e11c5e01cc9a887390e5e4c1406480d51c0a4d34122836ea6a31dd43b98501269f4a4c780534d9c5e01cc3ba925b1e1a140c06480d51c0a4b5c3be877b035249ea982c775260a4b5c74881af24b63c329a5cec9112e4b1c77081d10576015419c820910521edc3fd88270f661f84717807301b213f4064930526934b5c7489347835e4c1c78652d780fa4b5a9a2c5850c2d4c1619c8ec900aa39d499581b3258a3c3407a93051caa15cc096814b1e114d0e07a80fb258a3a3a9a0d2931d354cfe02d800302510b9e06f84fd05cd4cf604682e126771f5499cc92910894cde04080d0a66b245c3fc53338ff2212648b87e085cf032438187e505ce1eee3dd8848a66301d403b8e8ea65f037c06d8e16a65b0b34979532b9d2206ac73a48619d1e06ac739438b80a60c940a4838b02524c9c4305329912612a2993c9270fe94c9602d92cf81924b3c3e353239206202a990c7770ee6)) (q (ReplayFast.packedGroup 6 0x3a447458e9308123222745ce91060a4e6c74a87730eee26e493382710eea4c4c06693a71d1609cc13c8e8f1c4e09b4165801b1d4a02ac3c98ea30c264eac65c82db19114eae3bc93a98a461c5a9d3c30527363a4498987730eee26e41388221047237dc06d93b11d1a3a5474882af0eee1dcc4db89b524ce3a3c16981d1274b09544198831122e24a4413884514da2e441f68651273f0ba437f86f2a6271ddc3b98305137209c41358e8f04e608ec7454305a7360c12183c2ff064d0c1618393131df2090418383051d2a4b5c9d2879b27554c4e1838e9504e22264432cee304ea4ea2182c307060a2194496884d06064e9c98993ae844f08841138eb504e63be2989c339262609c444c8ee325ae39ec1a0939f04ee4ea29dacf270a023cc244cc07d0ee61ddc44c539f9e223ad41938239046638349cf8ef8a763075c136539f81b64e7496b8e7b1cb603dc0a3939f25a54ebe19c93131d9e4ebc1128eb4a75f4b1419c931300fa09c43b98777004a09b4771827304563be29d4d3151c694e9e19c83070eee3a549cc8406860f1dcc9d68306913309b401292c4860f4e9c1f187390e5e1dcc9d783eb060e226496b93a8913309c43b987771d1e226403f8e96a75f4e9c1f182710ee61ddc52693a525ae3a3c44c8e97839609b2183c773060e0e6c71443078ee630ca182c7390e5e1dcc18383e3274e0ed4182830305fe226496b93a507d63a5c9d7822106e630ca9d7d2d70efa1c9c39c872f0ee60db41988bac9d2f1df439387390ee62f3c6198393065d226613887750ef21dcc3bb8e8f00fe09b4135801b0052075c0ee80cd05520afc16584bf1d163a347488ea51d3609e402a820900f21404713882b0156235c26087e5113212a42098e9709ca3a7438b80df0e0603241f98de4a74f0f8c9d393af27620fac9da823b276a1ce4397877318664ede112836aa76b1df439387390e5e3a2c1398e9104820cbc9d98e930ee62eb41928e48a7630f8c3b98c7127623a2c1398e9104821ce439793b384560daa9d8c3e30e721cbc3b9823b06d63a4c10f8e91081234b29d7c77327594e9e3b993a7275b0fc41f28d2ca74f4b5c1f193a507d64e9a9d5d2d70e721cbc3b993a8a74f4b5c39c872f0ee64e9c9d4c36d18654e9e96b93a50ee630cc3b9839b0f2a34aa9d2c7390e5e1dcc638836d073634b49d0c7a11bcd0c1e1d883b3060e0bfc9d0939b04e23a5470693a31c6a03840cf9362a74709dc13a8eb5046a3be29d0d39b1d2a4b5c73d93151c6a396c06a8147273a014402d939f8f9224a43f5807d0eea1ddc72d811b032606329cec0311cb54e6e3bb840327330b4416187aaa72f0c0c1f883b0a72b1dcc16893938e121be29c8c7eb12521f229c7ce8f0d323a6a930d2611bed4e363b99384a7170c940f74ec389fe3b0a9c4c355080d4e1e0709362a70b1bf433c86f8a7070d5409d538182c64dfe07481c08f6f0bfc3db537b81922a844185379924e20ba9b7c7a116f94c7e98f936f1c594dc63ba877325263baa9b6c917104d4dae0a38128a687036c06b8dec912f225c75d531f84f209d4755531d922e1f2a969c05525a54c6e34c8ed48f7f1dd43b985011d851ece02980c9266604c23d5d32d0eea1dcc3d98ec30f7e4cb43bb87390e5e1eac98d527181be03223d5c23b0f551ede19381e107611ebe49688648f5701543d787b30f7e03043db82b10eea1dcc12292931cfe3aec70981cd01b600cc44b927105ca1b4c10588230f561f1c02d92c7829e3d1a938c0550eee210c3d5882326d5225e1388273258e3baa3d7c7b30f7e1dd43b987af252639fa3d7d32d0f6e1efc3d988970e5e1ce43bb840106de0ce406087750ee6014c949807705623b540e88a6d104a1ebc418825104e608ec75d4897a5f64c7c77547b3912e49c43d981d101821a649b8805500f21edc15887770ee6100419c839b14da20943d7883104a20b64714cd2b0f2a34b244bc0c10f661a649bc937124e2140403c87b70562225c0d5931d04e609d411d8e8b262a38a298ec1d100aa4db244bc05505621ddc44b48618e020ba23d9c0c10f6e1efc03c850124e24dc49bc937b27024c74963934300aa0ac43bb92f3019a100419c83990382064c3d993151c5a09e49bf47b380f21dd44308e8f01921f7c3f087af0f66201c3fc8179026216f42b986171de14e0696380d301be036c06b8eed1c0238b40b1804300de01ec055937d8a3a072298ed2c7263a4df4430531da63a07349bfc23b1d554df69638e5125f2064c02a82b10eee1dcc98a84011c5a0ce401b808d0fa61f543d587af1046211410682e50da61b5c5cd537ba6e21df43bc931f04760a7a9bcd37124e203043df87b726f24c7c739537980f20ac43be87790ee6092434c81d1048a08ec6fa8e6f053e036c1398dbb04a22e6c36b937790624ce417253718f7e4cb43bb87390e5e4c6a9b7c2731c5149c63df932d0eee1ce4397927126370dbc20052d38062016a938c0c1265a1edc98f8ec70d321df43bc877304760a7c754827317361e6c5bb47bf8eee4c343df4ec3a5263b526e6c9290fa9286e96982e491ff0b8c38b47bf81824cb43df88ff1d861eda44bc0c90fc21ecc413931a8f7f23fc96b9331112e19443db932d01821dec3bc87750ee6140434c8a1b1d1a01549838ea324e209c413982751d16389c11e80491bee) (q (ReplayFast.packedGroup 6 0x50649ee5423a7ba508aa13c7750ee63cbc94985bd1e4d50969b885bd1de1508e77182b71e61508606487dd124e1f1c02f541f821a4e3c75244ad8d3212b29eec2b527b9507698e88a4a8371a643c78cbaa8331dcc9ec5417856a0eac008801302fe129412a541584e63b8aa09c7dd019150469f182af1dc5503e3ba877309fe4d02968d2d105d150363ba877309fe502e9498f26a813502415d82bd1d9d502676f82b91e61501e9498f48a80b1f1c9fc54038e2a14d2a00c69919554ffe2c48474a5c34b84105478d8d321e329ead3d501914ff634c8ee2a7f71b443d553f988de11dc02f53f79256243648687229a0b0234682882aa627245c98953d78eea1ddc9eb83e507da32ba9fac7750eee30ac68583f119014f9e02893e6a7e70eac1fa53f1a63a211a9f7d2cf00c54fb623e8f2ca7d7107423653e980a2018a9f3c03300b54f9677982831d894bd602892f4a7c70ad41558ef8a7c31a647a453df8062393a761c7750ee63b0a9eec2bd1de54f6e793833f1e2d4f6632f86fc972f014499f88d7105608240078005172d4cfe02887cf0ffa4cfa965c50325952126424820ca7af1dd43bb8c5f07d630529eac7e3120621da97ad2f50fb94f4e77c83471ce94f4699a8808954300540648aa10f594f3e3f2824f279b235c41b46f58e161bd29e5d3cb1d490a0e0eb8282a7970eac7794879835a01d443c53c9922e22129e3c2bf1d8d4f1603d87730eee0a1c13553c3858a1c2c37c487987ea05dc43c88d710194d9e9b380c8a7831f7c064528b875603249458176a77f3b841d58ef8a77b01fc5bb42838ee61ddc03f828304d94eee02880d5011a01749dcd31d0fad4ece07d8128a7630eac12753af80ee093a9d6c155029e391a9d5c77d0ef21dcc3bb82a7054a4e9e15f826e96ef1dcc3bb8b7690cf24ac433535b920620d2990c8a710f61f6a947c2511d170234713c8371a0b235c3ec4bb98f2e34b25d6c07b01ca0a4c9944b9ba6b6229a5bbc1dd058e09ba5adc837002a235c3dc4b518e1a1be2461c92b1185247648f891c93bf1f9406448ab9d2a4b5c73d42d7925622aa113c2ff0651044e17f83b0821b089c10f939b022604320c6c2451c19044e08982d725ae39ec0298ef90eea1dcc3bb8191031a4c540128027032638d472d807301ae00dc04687d50fa624a449387df108a20bc4ef826f05520b2c25f82e51e623c9c38185011e52032492d81b31e5d277e71a80731df21df439387390e5e1de43b98ee305460aac1288b7703a2073c7678eb504420db4788833116b60ddc5a842d7a5ae0b5c17381130efa1ce4397877906e60db410a932104420a7c4ef42d782261df439c872f0ef2277c526837306da085499082d6949b1dcc3bb8b9a821b4e6c3b987771d2a04345268b9b975a3a2c9334a4da7363a5408682e6897b20bc94782e085cf1dcc3bb84bc821b043410f8e9127363a541578227067208547468055149a0b2c7528e91055e1dd43b98b9b081a34b41f987931d46496c74e89dd05cd2e6e7528e910eea1de43b9877724ce1e4c751925b1d3a1c5c551c7031971277e3b9877713bd293602a8e8f2662292e0e889b79a0a29b2086d39b043e089c0868e9502261dcc3bb9321136e277e5cd8b66936f1df43bc8225053d12f65d68c8882271df43bc877300fe01ec1518972821b3a3402a821f1d224e6c74a82af044e1df43ba87790ee61ddc4ef926719562d9c4dc89b719120fb42048c1b260a3a4c415882707260e6446b891717722a8c3dc883304a63a3c13780290396075c15380e30382029472484bd192e044c0868e9b093e00524efd39b274e3a3410f8e911d2a089c39c872f175a0dac1cc89df01a6036c06f80d7038207246fb8e9d1c4e4d8403d852a93bf2eb419c8055055e1dcc4ef83eb07d22934982882b1046235c49387e510860b9437f93ab149603229d5c77301a21be40788ea509fa3a72982c0550ee61ddc98249df80aa1dcc3bb89df05c2211c48b8827260b29b410493051d1d4e9e7468e950e721cbc3b987771cd60dcc1a38bad18354c4e413820885af088414f421fa606087c39c872f05ae3a545d6824127653796120836a97372e6c1f58b76975b1dcc9d6877318e20fac61942d784820b5a432c7a51bc90b5e96b87390e5e0db410f877310ca30cc69683f105ae39ea432c7390e5e0db410f877310ca0fac1f28c7090cb1ce4397836d1cf60b5c11b87731e221df439387390e5e0cbc5d683850ee231ba16bcf11068208ac767421f8efa1c9c39c872f0ee61ddc9338c8926060b5c96b824106da306c1f68e7b1e220d041bb8ecf1772087c19742d78482219474a422785ae4c0c11349b5922e0c164138a6c85af089c18282d7048226d2745c3ed183526d674a87730eee3224432d2670e721cbc3b9877707da4ecc60d42d7a4ce1df439387390e5e1dcc3bb92d704820db460d8c8907da39ec788837706822ee47678225065d089e18292670e721cbc3b9877727363a2c96b8865044e3be416b8c88844f1dcc3bb8c8910ca4b5c93387390e5e1dcc3bb822705af0fb460d822f06e5089e16c82d704e2226496b87770ee626dc4da8e7b1dc6089c1398ecf1d6a074411c82551c1a396c419939d028e245c3e5805a90cb09c444c92d724ce1ce439787730eee0db46448c1b07da219477c4e8b860a4e6c3b987771d2a) (ReplayFast.packedGroup 6 0x4c24a2284fd0a02512e92d8f42a88b4c2415e81ad07ee01d4028877501921f8448b87f9288a4ef49838e730c2e03ec2b9812b029e3bbaa22d30907ee5194a3583f7035a0af403a805101921f8448b87f9288a3b6e0288775260e39c430b80fb0ae604ac0a78edaa88b01fc15e805101921f8448b87f90fba249c42183e30eea1ce439787730eee185c2b9930706e64f4ca22826d04e20b841728a4d0da61b54a2554458fc2245c41387dd124e1f1c02880290396075c10582090ca20d1c2378e6f08ee51129e9c05127a63c2473a814f025d51b63bb826b04de075ca2182a6a8d701fca34c2bf28cf03bc0685465857a01d40d687751d8e4c1ca328e72a6130fdca3087751e964c24779807f16ee3b7c1f19409035a01d43ba93071d12519630b80fb068e15cc3d953e58fc2245c41387dd124e1f1c779807f16ee3b7c1f1940900a21dcc3bb93e5057e07349f3826f041205140128339068e04ec74454618ee65184a31c2cf27b151860d68cb928aa4c1c9338ec728bf3bbc739945d829e516e1a38b96a8ab0abc15c8ec8a7871dd430b8573035a01d498392671d8e127c73952678ee60b2c9c24cb98ee64f0a24fc0fb068e1eca1fbc7730eea4a4c93383f71eb601d47a4849f01b603547868e4326063cbc9e28ef10d320eac11587730eee32ec06d8f0d01aa390c9e28ef101ba3d3c05b8f5b1dba074412a8833122e209ca2a86d70e2a32e2a2ac0b700a22e429e2c2bf2789127e1fb8f49093e3cbc9338701a6061eaa24fd26707ee3d6c24f93bd28363bc224fd26707ee3d6c2808075035a014415e80c90fbe24a44188edd093e3bc434c83ab03a2095224fc3f724ce3d6c2808075035a014415e80c9093e3c3438082bd01921f744939454893f01fc3ef89290f5a1f7449387d307ee01d402887730eee0afc9e2826b04de390c13881cb005e21dc046849f02da0052a29d3031e515116019805ea87f02047985313883e039427b4f3181e60342060c0c11e610fde3b9877525260fda43bc02f01210fde2de943f28a616f4a228eeb287e0aa49338f4b259606bc03a805107561e4c98982c11e02036c06487e3120621dc20683f6a8af18643045313a4ce16f47a58793288a3bac1d5943f055206bc3bb8ed503a24c4c1a3833d28563c5c0b08aa71e8e0554730531380a20fec9898874a88b499c9658075035e50fc15480510b7a0afc78080db01921f7449387c71e960b247938793288a512c328925f1e6600d402f847d1e8d512e06487e511ae241438086e8a87f511493385bd1e964b2c0d7807500a2515c77582b728b63c9ca1f80c90fc21f8c48b8903104e21dc996944aa87f036ca1f545b9dd61ddc1d587931386516607880d0a8af499c2de8f4b259606bc03a940501b6035478093c51c71511693385bd259606bc03a80511e860374a2b82a901921f8c481887728b23baca229453a7323c9aa22c0cd0b7a3d0c7a587790eee0eac3c994450582514aa22c5bd288a3d2aa2cd2cb00ea06bc7a180dd00a20aa406487dd124e210c7a582c9057e3c9c7808703288d515e2de8f4301ba499c7a592cb035e01d402894051dd60adc06487e10fc6245c481882710ee512ca2b932d1e4d515e7a18f4b0ef21ddc1d587931386034407794538e2e3c043818cbca8970adc3bb8ed528a63c9c20383392895514e15b81af0eee0eac3c989c307ee0344077840d1e01501602887730eee01fc5bb826f1daa00a40e581d705763aec06480330fba4b8449386512809512e0288a6ca88b0eac0d782b70f260fec2de877b1daa0d1c19e942b1e2e0584a1cc6270391499e3ba87732526499a9d2d31d1065499ea22943900ea01443b98f492896515c15482c5059e0b441658f0d1dba3cbc77880db03a206b4a2984a3274a499aa29c0510ee6514c9705457a726512ea228f4900ea01443b98f4f01ba13e49c682a9058a0b3c16882cb1e1a3b747978ef103a206b4a255449a8921f72a2ac843288d51169c682d1288a509aa29c651289b1c243795445a88a4e342de81af287201d43ba877325265132a28c0db01aa38baa26c2cb059e0b1415480511dd63c0476a80db0e1207443b987770de6194410592e1104e17f448b8cbd106621d412782db07ed51169c682d1284e4e3416782c5055216f40d780750eea1dcca2292932899513e4518516a89b01443b98f431e023b5406e84fb03a2512e06492e10fba1944a24c9270de6210c37f9447881a0ba2a22d38d059616f49b8543fa6063c02a1dc77d0ef21dcc3bb807f04d609bc06881d7287d50e60b9943b288a0b44a1c8f2ea88b1ddca1c84031e5d510637f82e8a7271dcc9c9543ba8764e341689426a87301d43be87790ee61ddc1d58ef100fe2ddc165826b287a09bc76e8f490396075c15c943928823d3aa1cc0510ee6037427c9438a887038c068543b8b7a05cc03a877d0ef21dcc3bb83ab284a01fc5bb82cb04d609bc0e581d7287a50eca20c6f901a21c34a1fc0e7054d50f63bb807f0ee60b2c13780290eea12faa1dc0510ee63d0c76a80dd09f60ae4a1cc6fd286f194497054358ee60b2c9c94b5b80a200cc0e78b5b04a950ce3c68f26a8633a2479880fb075605faa17ce7b1cfe50b6a0b84aca7c31e4c9f0541b87561dcc3bb941aa8573a1c2de8e7ea8533a242808e7ea83350a415a82b728323cc2a14d3bd1dc6)))) (q (q (ReplayFast.packedGroup 6 0x3ad402480ab014e13040c984ab049a05ea07ec69b0da20fdc03a80510eea1dcc3bb82af01921f7c4948807121a0eac6558caf02fe03fc07e865d195218bc3a988eb8caa4fdc475490d8d360abc93394290cba11dc23d846f083a3b9a34dc6d10f1a0fdc03a80510eea1dcc3bb8ef9035a4a4c9338f0128f63b849df8ec928aa07446558caf28e6032434d8ca90fbe1d4c4948655100e23ac0bf892b01fe03f448654538e0636f2a14c07500a203243f08917104e1f7c49488070fba249c42187c707ee1dcc7638ee32906017c3288003000a1bcc0bf82090dfe0f941744dbf9e4e1a646df540587ee01d40289484a8071dd43b98777277e3c3c6558caf0daa32b26dec7750ee6371c6df86db1b79500677c8f0f27fb1dd43bb83ab0f2632ba9f2c57300a216147398eef01f6053c09553e18eea1dcc3bb8ef11eb64a4c1d594011e911e36115878ca78f06b40d78f2e8f1b4c0c3c64a4d800a016a424c84901911efe1598a6c8f1b29343df878d25e351e4797478d949a1efc79480f307ee1dd43b98b5101824a4c7938a1f01a20afc3c64a1f8eea1dcc03f93fd143d2d463b982c516a11efe52683f70eea1ce43978773278e4f8465c9293260e0dcca1492f10f7e0d1c62f86e118b14bc63ba92f0a7c31dd43b98cb925963d6c2809406a78f06b403a8051278e32e4a0480c90fc2245c3fc8edb278e293465c94090eea185c2b985f1093e51da9e3ca4d07ee1dd43bb8cb927c23b7476b8edf0f2603cc6578a2b01a20eac9e353e1835a01d40288a4d1972502406487e31206234c3ef892911261f7449387c707ee1dd43b9877725264f94a0183ab19564f8465754038ee61dd494981ad00ea514ca019371057e5012a29cf4f1de203cca1b5403835a0fdc3ba8793265a28ac303861901de034415f8eed28a611dca0154538c320fdc03a87751aba51bc25384c10a663bbc34585951b914f960d6807500a203243ef8929112620c440383f70eea1ddc7a893e525c603cc1d581d1282e129c4d8817b049e1304045819304e202b47224f2d87561e446574a4da8d2514c526807500a21dd430b8cb90ae65024796546b9252224aa29d45328d313f427c8cb925c5514e0d68a4d07ee01d402887750ee6185c2b98cb9281203243ef87e11252245c403883111261fe4a388edb25264c1c24f942f28d65192a1bc07f057e03429fdc08109754e16a3784a6949b0fdc03a80510eea1dcc9f78a4d1e5e3b3c0d792931e4e32e4a0480c101921f743ef892712521f1c44994530822004ca37847727094fbe3ba877309f613e4a034a4d87ee1dd43bb8cb92812293476e8edf0f2632bc51583ab28d23b1a526c7730eea4a4c03a81ad00a203243ef892911260fdc3bb8a4d08fe50dc9f783ab195e4fec7ac53ef8fc6240c46987df1252224c0d683f700ea4fbc9f2543788ee01d40d680510822004c9c2d43708dd29363ef8929100e1f7449387c7035a0fdc03a8051149a4e141d5948582fe000c02f53fb895a4fea9c2c7730eea4a4c3f1890311a61f7c4948893035a0fdc03a93e5270a1e4c303861b1dde0afca02947f094e14446e3548380a203243ee89270f8e017c00292e0a8ff1dcc3bb807f04d60bd617a80d08f1b1e347715453895a129c77184c5278a38d29fdc7931e914fbe282877b0eea1de49c287930c0e14342538d7b26e24f1427953859e923bc425393c5098a390a996c7930c1529363ee89270f8e51ba380ce35278a3b8a1fbc3f7149a1c0406d80dd28f24c0ca3147018e024cb49c24701a7de51fc9fd870107ee2934a29547fa7de1b4452687750ee651fca0cd29327694fbe52680c125724e129cad39501814e161fb8a4d28f21c06526870128f6030427e9385265a3be415893eea70b1c041609303149a1c04a3d80c109fa50649f74701949a4e1406084fd0e0251fea0493ef87ee1dd430b8573149a01d40288f2da60e39ec79680fb0356053c999c0c9266604aa9c2c77327de0aa49c253ef949a1dd43b992b927de4a4c27c8f26a7df0fdc526807500a24c1c73d8f2d0356053c23f93eea8f31dd492d8f28a8a71dd492d9452a8971dd43b992ee949b0fdc3ba8a4d01a6036c06a80dd28c6512c1d5947900f651f497d925b28fd52061a38699183551fe1f185f10e721cbc3b987771e864dd4a3a8ed706e60d1c65c8c1b0d323d42a3ec2c101a151e63ba925b1c75518e3ba925b1e09512e3ba925b261338ec9e28eeca5931dcc27e946325c529363ba92c914994b1e23d8514949b4c240d683f70eea4b1c52693071cfe3d1c0a7947928f63d2c27e944aa8f339fc15a945b1da929361fb9309258e1dd41d5850109f2128c526947b25e129361f187390e5e1dcc3bb930706e6293464452c7a6120ad40d683f700ea01443ba80c90fc2245c3fc947928364c1c73f861701f615cc963812aa8f34c2415a8075035a014406487e1122e1fe41fb87750c2e15cca38947b1db651e424f93071cfd51ee3b99462a8e31dd430b857300a251c407d812b029e3d62a3cc77507ee184c30c86170ae64c2415a8075035a014406487e1122e1fe43ef892910621f7449388a3075617c43b98edb03a20954250849f28e251cc37986ff24ea51de92d9475a6ea3a02a39c051286d51c69838e88893f06b403a849ea8df0144003805ea88b186428d53098eea1dcc94983f70eea) (q (ReplayFast.packedGroup 6 0x3c4651c193038118066de889307561ddc1fb8775195e144c3008ca31d8603c465683f7018a031c03a80510e721cbc19c837314da04dc6e1c82b11ae0704406819302f536fe13a8b649b7b224c28980fd07ee1dd439c872f0ee61ddc794947b07563b5c9498f4309fe51d49ba834706e63052656d3d727e9224e289877511264b2c4958a1f0a02496c654c7750ee6501a50fc77525b525f61cc836a9257144c07e87750ee63d44280890da5263d0a449c51324ce3b8c9b884ff28c23bc234dcf051dc20b2ca1d45138f1a144c3d592b90a27144c07e878d07ee01d402887750ee632a434d93bd282203243ef8929100e20c4449890d125625f479480c125263c9c50f8699095a12ac0088013098205e4128819304e209d471a80e7015925f66548075075605fc07c80fb25f639a4a1793fd260e4f82495c90d01fa32a403a80510a261e3434d93bd282203243f1890311a61f8448b87f91dc63bb4495848d0cc611ca495cef307ee15cc9f2932d27c12436a3d869b81fa32a428983f700ea01443ba87730d36502406487dd0fbe1f844938929122e1f1c42188071126209c486892b1e523b3c06092931e4e2e4425686510826497c791492b87ee50243ba87730eee0eac65592fb12564c6c76f492b81fa32a403a83f7075605fc00180f50eee1dd4657805114da2e4402d83391b7e051409d9430921b03f4654807500a21a6ca0480c90fba249c3e385130f1a0fdc3ba8773121a3ca47678ee3252650ec79380cd1256497c791803527da017a495c07f01921f7c49488930ee61ddc32892e1091a072c009826d094e09c42608a1b0dfe14c2486c0fd195201d4028869b281203243f288d7120a1f8c48188d30fc2245c3fc878d07ee24ac76f8ec71db63b5c76e943b265a1e4c30380cd0ae61864486492b81fa32a403a80510d36502406487dd124e210c289878d07ee1dd43b9877712fa32b403f892b0ca236f46df8dc30da6371c50d868f04e211bc014826c9b7f1dd43b987770db61b5c9c28caa9b7b144c03a805101921f7449387c725c64d1492f805f1e7e11f47ac4cad8d361e341fb877505a63bcca3293e10f2628aca2c497d8eea1de43b98eed0e2e3d44495865126be36f2495c07f01921f7449388430ee61ddc42492e10672072c9eb826d04e20b8234dc0fd19521e3403a87730d364f8c4be892b1d9e0744a39944c925701d402880c90fbe24a441888070a260fdc3ba8777075632bc4d8817f02f6003c0c9824f04e209d4139892b00a203243f08917104e1f7449388430ee629b4a3983ed273d25f607e8ca900ea01443c6869b27c603243f08917104e1f7449388430a260fdc3b98ed71e520744536947306721bcc9eb94408d371a6c9338ee28d371a6c07e8ca90a260abc93393711d8e50a423b870900ea014406487df1252224c1fb87730df21bcc06694730a62004c4be4ca9835a51e49e3492b9c564d2c754469b8a2603f43b987771dae3bb479482b900fe0b2c137826b035a072c1388ee68a271e3428987ab0a260f8c07e878d1e0a1b449ca451381fa1e3478283f700ea014477c81ad0d363c3c15e80c90fbe1f843f187e51252245c48188d7100e20c444987f911a62414289892b277a50b4770492b9df23c3c15e81ad07ee3b244958f0d28024cb43c98ee10ae6181ca1d8619019a243648686ff0dd212345bbc65108e52436246853481fb0fdc3ba87390e5e1dcc3bb80fd09fa13e49f792e325924ae494993071e4e3b54a3083731cfe1d4e1d583471829144e3ba8773269d03f63c680fd0f5614143c6877901fa1c5c1fb807500a21dd43bb85130ea64ef4a118dbf035a03243f089170ff22ddc381890d195a4f841d593e50c2d2dde07e8753277a508c03a805107ee14143c687790e2e144c6df81ad01921f7c49488931062201c3ee89270f8e059c3ba877716ed1d4e3ba875301fa502428985050f1a1de438b83f700ea01443b98777195203047678dbf0e06514c03f865114364b8474bc2711d2d32a607e940900ea014406487dd124e210c28985050f1a1de438b83f70eea1ddc65487031b8e32b49c2c3eb05d132a6654807f01fa502403a805101921f7449387c70a264b8c76f934500be11fc7ac534580ea014406487df1252224c40383f7005a001c0018005005e129c0bc8ee71c8a13040c98271015d32a607e940900ea014406487e1122e1fe43ef8929112620c440387730eea0fdc28992931952185c76d947128ca16142b9849f285d36fe3ba877301823b8c38192931b7d3b9e03a805101921f8448b882707ee4b54104833927ad32a603a805101921f7c49488931062201c3ee89270f8e14143c6877901fa1c5c1fb81670eea1ddc9f0890d16ef4b8c77993cb282e5014656850f094d24363ba87030f26371a289c5050f1a1de407e871707ee01d402887750ee63be47879403035a4a4c15e807f16ee3c040648ec90fc2245c3fc892b1e1a1e4c486851292571dd430b85850ae64f4a289c1ad00ea014415e80c90fca235c48287e31206234c3ef892911261f7449387c707ee1e4c30386e90a2614449c2490d9b861b4c6e340fda57251ec3ba80fd0ea706b40d593c7268a39ea07ec69b07ee01d402887750ee603f4767929324ce0ab47938ee3019207443ef947312521bf437988071126033c06686ff143609c413a82731c6a) (ReplayFast.packedGroup 6 0x7440bf8ed50b7a3b721fbc9030fdd05ee1668402818f031c9cc92f3018f1dd43b983f72816031c1fb810d02f63b3c289d3bd1dc61a64a3d80c082f701e406383f711563a5472d814725f2064c0bd8513273a4b4c3e489290faa1c040d98f2f28f24c5471a84c5011d1c060bd83f71df2031c4558e950eea1ddc03e81911cb6051c28992d30f8e249c3fa87dd055a01e407a8051019204ac27f85730c2e3cba1fbc7750ee64a4c1fb44bb8e06145a1fbc0c7021a12ec38093bd1b7a4b5c48684bb0e024ef46de877502f6144c96b93dd00a20fdc73f8e611dd600c40a3807725ea032496492cb1e86496c7a443f789761c049de8dbd0eea05ec28992d727ba014403c83f7019213fc280930a87ef031c08693bd112601443ee89270f8e1e3434c83f71ca11e363ee89270f8e01441fb8e688e0312ec0bd80c70ef61dd43bc9409195e4b5c97c8701036203f473a8e891cfe184c92d931503761c5c74084f31c4a3a1438184c5275a2b42380c17b09765024657851325ae1c0425d940902f632bc96b87390e5e0dcc654878d09fe140427c8a1f1ea11e3644c80790eea1ddc03e819101ea144c96b805101921f743f08927122e1f1c3fc892b0f1a39249ef8e7105c6393a724c07900a203243f08917104e1f7449388430fa609c4063810d05ca4b5436993d725c208342508005039a0d1c0488e6f051a38923c6c0511cea39543c68ec899531dd43bb807d032203d496b8ea9195132be0638ea51d223a6c74680790a0232bc0d880fd1b874c1c7354caf81b6014406487dd124e1f1c06d80c71c924b4c0aa8ea09127224c74446019e023b8434c8f0e897751ec0bd80c70eea32bc96b92f903264e3416584bb017606c40da80fd1cea391c7398031262a496c7428e2528ea4eb413a847f277512ee0bd8caf00fa4b5c28987750eee06449c682cb01ea515402886010c2e15cc6e18ec71ce2393c76a8077028e04ac3fa87fb124e240c3e387e3097603226e1c77502f632bc03e87770322009c3b98dc326ae1bca6e1c7750c02185c2b9817b195e01f496b85130eee06449c682cb01ea5154028865128be2e4403b81d1105651cc46b87cf0ffa12ec73f8347026112ee3ba84f924b612ea300c17b195e4b5c289938d0596515402886011d8e4f7c7388e4f1dba01dc0a38ec3264918060bd8caf00fa4b5c28987750eee06449c682cb004e5154a2f8e631b861802731c72f0e6e4ffa6e1c1d100ee01443289473172213fc4158e871cce235c1a38147267d32bea2a80c70eea3a4474d8e8d01b632bc30b85851cd63a840d8945c995f031c9338e8f03a201e474880db00a21dcc07e8ea3281e0324a3994488e033b54300ce7f1cc20d1c0a38b968a274c54a2844bfa7c6504477044bb8a263b5c7408e63028e4b4a0bdc0c7021a1dd43b98cb9097603040bd8699281505ee25d817b057e3b8a25dccb90ef61dd43bc87730e024ef41608601195e36f42828081097612fc989947c8e031dd43b9929319725024063810d00a21dd439c872f0eee370c03e92d725f2064430083730326009c07a82bf0e02185c2b98ca91db61a6476a8e7f1cc207441a38031028e3d1c09687f50ff6249c48187e910520474107855f0ca23ccc773c48908dd3b6e96b8eeb1ce606c47544ca980a23a247798edf03620d1c973892a8e030afc3ba877700fa064407a92d7018e043402880fd0e023aa49b88ca91daa39fc73081d10f260d1c0a38c21025209343fd8b5d12060bb44148c750da6083a754c7750eee01f40c880f525ae031c086805100f2140434c8ec71ca239cc0a3834702521fec48187e3019203546f2d3151c591c0606380fd0eea1ddc03e819101ea4b5c0288ef31eb624ac03b92cb0ff6240c3f187010191370e3b987771b7a01fc15f826b05e30bc4068470181aa1c026dec0c7283d32be063810d1d3a3a94a1f938e925701447448e690f1a3b7a486c1b11d1239fc449c6991ce51e361a3936a8e034c54722469b85723b1a300c07d28cd144e06380d501ba38ec98a8e9c87ef00c4171c14700b505ee06387750ee61ddc74a8ee300fa4d4c0c840fd836206d474392d71d45031e06380fd25721eaa07ed303018f031c06e80db07ee03f4300817b28c65004786417b845618041fb80c701b6035406e80fd02f61dd43b9851328f238d40608f2f05c650ca300c3f7018e036c06a80dd01fa05ec3ba860128c63be47878f0d0f261a6c92f8efd091a4d246ae469b8eea031c06d86011df203f478780dd28c63c343c983f701aa05eca2880d3091a19e42988d5d09ca3c2423e8efc8c03031c06a87010456144e1fb87390e5e3794656417b8eea1dcc3bb8f051e523d4498483ab19561a6448640fd818e036c1fb80fd16a23be465680fd16a2031c06e80db0d363be41d583f701a6514403d80d1059e3b2405a80b700ea014439c872f06720dcc1b58a6d02c2370a07ec0c701ba035406d83f71e0a3ca498483ab04563ca43ba87390e5e1ddc76b824106d63c6c19e8c14818f1e3406387ab2572031e28983f70eea1dcc3bb8893018e4b2c49580fd075632ac65786e125b503f628980c70eea1dcca0c40c79b7a031c1679392818f144c07e80c7281a4bc2063cdbd0eea496c30083f7112636f42898cad07560fdc76e80c5018e01d402887390e5e0ce41b58a6d073220ac46b880d02f6))) (q (ReplayFast.packedGroup 6 0x214283895f0ea615a43f745078efa1de415187390e5e0dcc06387751c023b847638ef11ce616f41a38b8316b208e498f4305810a51540d68075018e1df43ba87390e5e1de43bb83051c263b547808eeb00aa07441d585070c16184c92d8e43053e08e41b58f170f1a1024606460b818e384c02183ab1daa01547809455035a01d47a4860b12521f7c3fb87011e8626a40a2815f02c639fc9ed93b2935303a46ac470181be13ec064460b818e384c0748075100e20c4380827126c6064c9b445079dd63c040638e130efa1dec3ba87790eee0a8c71c827501ae2d941278b69106224a43ef80c90bfa3d2492d8f4309e62d8c28384c916c2122c7994305810a1dd4182925b01e228fc2b4895f0c16010c2528b8302c63562252c0430ad20eac078877524b651540d680750efa1de43bb85bd1dba01544d889290fbe20944398b670192129420482d91e3e26a453644a5875603c43ba925b035a1dcc3bb8c8927e612842528c7b02be4df40374b678eea496c7aa877b0e4e1dcc3bb87370946127464b84e51e7615bc733855f193926c603a8807106232e4380460b8eea496c063860b1c39257e1d5808528aa06b403a877d0eea1de43b98777054626c4607827501ae2d944af8b670b7a128c76e80c903a24f3a4d8c0c70eea1ddc9308dbf1bd915a61d580f10eea496c063877d0ef21ddc39b8e051e1a16f45c189b102c608e414f8eaf16ca09dc7178043015601bc92b85691caa3bf4784855f193128fe078877524b651540d680c71c023b847638ef100aa13fc2de8b8302c628fc0638e0102c61dd492d8ef101e201d471680d701921f743ef87e3124e24a448187d3100e234c6bd81c30c32181477785730aea39cc09e802724a535ee06b8075032605e411c8003263e02324d4c3ed16d208e414f499b8fc6032237cc99b1e190c160429455035a01d43be87750ef21ddc37c83051dae3b1c76484f901be0eac6bd86131b7a390c138829f04723b3420489a925a936f67648ec71dae1df43bd87790eee0a8c2798e2b098a09d45b14d7b9b7a3b72182c0850df251540d680750efa1dd43bc8055188a184c6fd8d7b075607447218271053e0c141278239106220dc49488d70fca21cc7248f1b08120cf49f94e4989f249c2721c04300f603a43bd877926c602ac0dd84ed1c77125c037430583a20eac02a945500ea1df43bc8271053e093c11c88331dee245c19e83049af751547708eed01be35ea6fdc7750c2e15cc30986190be251543be877b0ef21dcc3bb82a309e637ec1d58e431e0a38ec13a8b6716ca12845b14e4389f2390c71780df093e4dcc7124e4389f20eac0748055035a01d43bb80d9098a032424f8b630fba09d413b89271cea3abc451815f008a145423b806e9bf751547708e2d1dda035c6bdc4f92785311602a9455035a1fbc62283ab03a236f47a784f91af536f63f7804300f603a43be877b0ef216f45c18163047201bc14f80ab091613b26bdc0e900ea3c3406f80c90fbe24a44038831049e32e613893630326399c64ac0f902ed3116778899b8b7a09145c147ef8efa1dec3ba87790eee0a8c27987ef0756303c4cd8f051e9e09d42de8b64981f1df43bc82a30eea1ddc7178e430b7a2d9498f823917071ce4397836b1959266e3ba8777098a2d8c64a82750b7a3c323f7c77d0ef20a8c3ba87390e5e1ddc7708e2d1de23bb42de84c5170632546bd931f07e208e41b58c448df351540d68075018e37fc70b8e011c0a015406f84f90756074406487df1252201c418824f04e209d41398ded1bf601ec02480e31be2029c07c819302ed0a0e3ba87730eee306c60a84a1181d02160638085048637da042c0c70fde01d437c8777010a1dcc03f82bf04d609c49e28283035a3cc412180c71c26031c70f85011bfe01544cd46f9810a1dcc15f947f0df1266e0638dff1c2e37ec6f682b90072131406c890da6ce0242042c0851972507c0d681ab278e1a6e9838e7a810b1a6c99880c70e721cbc48683731972507c72480851c1a3c9c76780c11cf61a646de80fb00aa1dd43b98c59284e185c2b992e70261021639c872f06e61a6c3ba87730eee0eac0428ed51cfe3d2c02a81d101f60d1c6108c1b0f261b6c7a4820f0c2e20ac2b988d70ffa04c2042c7390e5e0dcc34d83ab1c9e03ac0428e51068e506c74444a58b7a50ac1a38edc810b0eac3ba87730eee266c4ce8c151836128c2de88930d32129407d8edf1eb6074430b8573093e04c43fd87f91206245c3da8835101200541278177005a02141388193014e3912728d41b1dbd393e06387730eee37fc6fa94811c3d392665c941f0e721cbc48683730d36031c3ba8e011dc63b1c7398ef300aa03ec1a38e490c2e15cc09887fb120620a411a8eab039a0822724c7751de250943c98c5e9b7b0d0411f8f1095a339c419e8e788ea71ce43978373018e1dd43bb8dff1bea38349308752921b243465c8ad1283d32be17780d099533b7c19e8f2095a3090c06387750ee61ddc7068e131c3e0eac34c8cab260e498250fc9b510e924ae0af94388c1716f406387750eee3cb470645978fc6240c4698597260e3bc22cbc0c71c02057c7758ef30a023a3c77187750f2616f4303860b15ce165c777490d818e090c700469b8d360ad41598ece8d371a6c77147ef848638323c6ced5067a3c5a380c24f001e) (q (ReplayFast.packedGroup 6 0x182e2048c3d246508b610f80c125ae031c3058e131e4e3c0473f822d047251540298ed51d760d1c0e682091056235c3ec931525f238e40c9807301ae09e401c808c8c1709140638e0d081701e497c8193262a4b5c06387751c0a37d49a18ded1be20abc02981b1006e102c04687d512521f7c72480c91c2e13fc92d8e1c8817031c138827511323802141d3bd0ee6276ca3d8892843f03040b38283043e08a414193bd018e384c700840b0d32387a141c0c125ae059c03e80c70efa1c9c3ba87390e5e1ddc1b99315032200943058283115638347678e351cb63b8c11f823527463c441988eb527560d0434d428380fa1dd43bb8191004a182c98a8167021a4b5c12182828d370c945a7460b8ee61ddc9d345078a0e32b2173c2e715a10a0e65680c70ef61de46ff8e131bea38041a384a10d320a0c70f8b5109e5165e07b838a8a0f128414142e7867e0d1c76642838506309216fc05300aa39c2060c0c701820b7c1188df685bf030406382df018208c417380c1277a51ec0638e051c261dd43bc8e1f1362496c38b850685cf03042cb82e70452031c709941b1c3d165e20580c08ad300a4232440b85821dcc32f86f485cf03049de80c70452380216fc2311c19093e9bd825481831dd439c872f0ef202140608e951d363a442cb925b05be3a9438b824f06d63a4c20482e685bf3a443ba925b1d3a3a3402a80791d2a515416f8e490362370a16fc77524b63a7406f84f9018e37dc3ee87e1124e245c451882705be15a40b1840a8b2f03047468e9b00f2021474a8e910e721cbc751860b1d4a1e4c127836b1d2610242cb460b9d46031c6fb80e91d223a3474a87390e5e1cdc305824f06d63a4c5c18409067a30e42fd8c29093216249b0927a8c173a8c74a80fd1d1a0154a2a8e911d3a1c043f08917104e093c2b4ce8d00aa3a5439c872f06d63a4c204833d133e4c1453682cb1d1d0b7e3b986ff0cba1bca127c0c7048a37da060c085018e01d41278e0d1e4e3b3c77c8055055a0b7c06093b50ad251e406f87030c1639240c687dd0fc23c44493891711461fe4205814502be39ec1a093b28ad3031c7068ecf0efa1c9c3ba87390e5e3cbc2de818d06d63c4411e8eb5065e396c1928ba9178e0d041be8e7b02be2a0a16fcecf1df2031c70682df28f215a411e8eb48ad301d42b4860b83561a6a2b4c1cd01be13e415680550ee6392497087dd0ca2249c37986fd10861bfc165941505c90b7e77c8ecf278e3cbc2de818d1e2215a416f94351dc50b7e78887390e5e0dac2de84ff1d9e01d4393877503a20b7c3b8870918b6341c1bf8dc485bf3b3c1568055018e38343ba87730dfe1bcc32892e101ae0b7c71a8c2b00860d044d4815f1cf515a679793c7018e383407482ad00aa01d479487010fbe1f844948917100e1fe42b48e7b01f60d040bc8129032605140e0456981d21dec49544a5808e495a0c6c0c703190c1616586fc849f01d404280c70eea06b4a2a8305094a496c1278e131daa3c047a58f4300aa13f406f870301921f743f08927122e228c3fc840b028a057c0b18e7f0f1a4eca205c0e9038207249ae86190df1093e18280850ef21dd4252925b0e2e1ce4397824f081615a41b5840d05cf182c38182e71dad182e3bb8c8b1a620fc461a42e785ce1c0c36a8f1b0b2f0cf461c4569810a0c14252877524b6093c20585010ef21c5ca2a81ad00ea031c3bb860b0ad237fc9aa8ed701d2058c38181c103924d7430c806f08ee146c453887b0fce39244dd83eb14a115a603a81ad010a51541828775094a496c3bc8717049e1404205860b048a1dd492d80c70e721cbc3bb8e170e064c1c1b98df5068e30741f58c7488171ce43978ec90ad20dac77b833d08161fba141c28307d6311a127d455035a01d43b987771e1e3b7c7a8805509f2037c06487df0fc224a448b88071062209c127807f0b2e32a47908409259a3a5c10446f980de11dc28d424f818e387c07481ad00ea3bcc9e581d1049e09c413a8e4526c6064c64a8e688c1709140638dff265e385c02a80c90e064b42283c0c70ee61ddc7008e1707561a6455144a5860a021406387390e5e12947098f011e963d243c9824506d63c5c3c68409187112961828085018e1ce439788d50c1612942838e1d1dba09141b58f1f08120cf43f745078a0251540d687390e5e16f43c98b83195a0dcc0b0824500ea031c28380e3038207240c986191be2181c07c88d902f221ec40745078eea289c37c9343019a03240e487e30c32240c4698606894b0214182860b11aa1dd43b987771362141c76e8ef1188a0eac34c84a512bd141e042830511aa16f49fe8b830a0e3b1a4d8c0c71c0249849fe8e1c91ab51540d68075018e1ce43978e1f1dbe3d6c0748055259616f45c18cad02c608e419c83731d8a49ec0e681c90326082430c882b11ae203446a81790c0a03d42b9813c8b2f031c1228e1e8ad3031c1228e048a0f021418285691362140428380e300f60c1404282d301a112962528caa8a0f01540428569060a51540d680750a0e257c71680d70b2e03224d8c0c70efa1dd43bc87771c3e3bcc9e58f5b047216f414f8ec504e62d922b4c0c71c0a3b24770856918891fbe3c78c388ea7015410546f980fe1df43bc87730eee4b7c13543058ef21df40428773060a01fc165946c8c17031c37c8e048a0f) (ReplayFast.packedGroup 6 0x11460af80e900de49ec222c47701d201dc7698193034a05dc404880b122e240c442883504aa094c0098005039e09c48b780ab0472130419882010c82114422291ac85c70b8c28391a923ca454c8e6910101f606ac393824523fd1c9e1568055068229b441489030ff604a40a490a88a0f141c8a29191238243dc03a81ad075603ec15c81d104aa20cc41b891711ae1fe4406843102ee05140c9937e8a0f0abc28987df0a0e44ec876903100ea06b407d83470bb645c411c91c90ef61c9a2edc0d700aa073413c8039041220ac41188d7124e1f943dc87d90ffa210c0648015012204c417284110a1215cc92991d28a0f0abc03b81d10bb6141c86645db868e074403b8055055e176c8108275136d176e1a381d100ee015415783ab0bb51f7e157918b225643848158077035a0eac07d827504a620dc46b880d0df205da3c6c48f2365144e16c8513227643b4393824523921dee0a891d48ef31b342764727868e10c43fd89031052015415782090deb0734300c23d22e1144e1578513219a06c41a3860103a201dc02a8a6d104e245c419825104e6446411c914d029241fa300c05514da20ac46b87fd025203dc83f451383a201dc1578507875609544198917104e01541578a6d048a0642218c1ad00aa0d1c9d942d9808603848c5912b21c201dc1d581ad0862037c8d991b505b2141c0a28d5885b3438407d83ab00ee0384157825504a6142c0e782d9032645bc43c82390321141e07d8053106620dc48b88d70ff22034095817f0ae615d42dd8617236d10c687080fb035a462c1d58077055e10c40c981771016240c41a8255039e45bc11c8191233a102443c443181c20abc9b1850b04e220c4494884505c21024122919c85c70b8c8d491e522a647347ec9101086242a407d81ab01b6074403a82ad00aa00c496987c7124e1ea43fa8015025610442b9806380aa018c23a87c70ca2249c9a8406380b6018c01a847727d6482a218c14f24250e2e03a850685c70e2c218919123163f0489590e100ee0eac0d680fb05c605fc0bb81930b76036c0288077055e020c071850b1066245c3e587f90a2646dc37a812b0ae614fc30785bf0c4623048da91b3125a11fc408805d00620672289c83112521f7c41989170ff2144a285c07700f6095412981cf04e24ca48b742e381b60eac03b82af1012202c48b89030f9620d412a800500a20b8c84744958dea06b406d805107560abc9d987f5124e1f1c0288077267e235c41b8a4d04a90fee2fd85f927aa0fea218c38b057210c41a390cd21ee3e5c87680750756074412a8833106e245c46b87cb101a036c0d680e3092a07040a292d320d5125603a819302ee03e48354431857210c47d59145219a036c0d88b97028e41fa218c2b900aa01d430081ad057212548e0438b8862142c1c5919123163f04895902b055e01dc1d580db005e09d4129883711ae1f6404686f9832a423a289c0db00a20abc06485f90dea04aa1c5c34707164332285c4310a2610c403a81ad0a1646448c58fc121c240ac15783ab00a209d41298833122e1fe49d986f5829e46d2285c1ad00ea015415c850b1f9a470487b90370756074407d802f04aa20cc48b87b10ff2209c00a8131041e1a6e208860b8ae6194423a450b8572015403a850b0c030eac0e885db84aa26d4419450b857206b424ac49521d910c68d491e522a647347ec9101208a0154156807503a2036c0d580fb005e09d41288dbb106620c441b8651122e24a446b87b10f961f7c42287d9002a017c06482e5012210c4285920b24be4842289d12b228a408489d8055057201cc13a8a4a8a0f05fc25fc3c904a912567e280db08172e5c0a791d487e7184c30a85510bb10f269ad880a871706b403a805505720d1c87b8f9721da404c06d83ab03a200bc13a8255106620c441b89171252235c3e587df108a1f6402f80c905ca024423b86ff0a16130488582e781e214c2141c2b900aa06b450f93f2845b06ac1a08b968447470420491c8843f064410f82230bae30ac62f83eb182a0f3c1e987870e7a1ada111c7850f121adc1e7873b0bb6305461583eb18bd06460c890e1067e467210fcc5918e230cc2ed85d707d61cfc3c483c9183506461a3833d21f9043643d889a81fb249c40240c181824b5c116821f0eee03f473f93db1e023c9c78b84090362031c709807d0eea064407a8e61071608f475d40fd8182059c08680fd0a26030498a80fd1c6a4be472d803702ce22ac029821f1df208b478880c71c1a1dd43bb807d032200940c980791d9e0d041118ee3113208f49d54223855a035c53682751a0903f6060931500f2059c39c872f25ae08b41b6810d043e1df43bc840b195a128c25080fd277a12fc151828300a606c41738223263e0fcc19f8eb31cb238cc01e80d712190fce3bb8b5716aa0fac5ae42e78182087c0b3810d01fa4ef420580e900fa180416fc2cf01a10a0e3be8779277a0a8c03c87771cf239d47238e251ce6102401b80d704ea0a0c5be8b5f07e6243207ec0c102ce1ce439792d7045a0db4086821f195a128c20587750eee01f40c880f525f24c5403c877b0e4e1de439b82df05ce515428384f309ea496c252849501fa1dc42c4814503761a6c09487fb12061f8c06486f501ae38cc3058e3e8deb3c347848575187a315234dc72f0e4e1dc473c8e751d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc94c40ed81da494241bc0f124d102be03d80ae815701ec05543338e920cca19ac749066912e604084b88d671dcc359426f80fe09ba133c07f04cd09a603f826884d701fc135483180fe492a136c07f04d90f363bb83cc8ad71d1c2b545d58eea175235bc7730d6d175e3ba85d68bb31dd42ec45d38eea174a054c07b0151029e03d80a6815b01ec056464f8e8a193a2b8c7470ae115b63a3856c8adf1d1c2b746b58ee61ad235cc7730d711ac63b986b086631d2419843378e920cda197c749065d1dc63a1877087a71ddc1e943cf8eee0f3a1e5c777079520be03e923c831701f40c5418980fa06220c7c07d031d209e212846c9047031c70d480b818e384a403c0c71c1120160638e0c8fd713a43c547dd85321e2a3e5c8ab03911e3616880d088a3034416891b909fa1e32171c23d22dd032617180c908a246a225ec4bd04a111468e681d122a601d48f282ad2152114482280d704ea00dc0ca928e88a3454c85480f9239a074403a91e5055a015403d80e308a23f6406d80310fba05140b092d323fe484c3e387c90f96249c4948917104620bc3f5884714da0944138827322f2012405380ab0326046c08e83770abe0ba4905870509ca48423eed0a922a611447ec91e501c6473409d8025003222140c981a7034a1f743f3c15524251f7601880db00f603e40e88075055a3c9496987c70f92249c494882f0fd6094408d827104e60c7405591790fab202c100445181c601d48e691e502be010c442806f034a114406f84992421114602180e302be01bc3fa810321523c9412291ff066211443bdc1572425114612291ff08a21a26139823d22f111460e882ad00aa09444198831122e24a4413884514da0b841bf83770d222a22064c2e308a2201c06491452322470481b8075035a0ae41d581d104aa20cc41b891711ae209c40687e70ef6477c284c16102750326157889b212a44ec8c58fc5206206b406d80c9028a058496991c904461f1c3e5833d124e245c438884704170fe43cb82e88193462c7e29095027605040128019004e082c0e69171136206548c58fc501b601540d68075006203e415792d30f8e1f243e589271252245c3ee87d50fd6211c064808f011a046c138831d0402511c26086ff0a12474c07886890a61082e4d8819501b601540d6807501f20abc96987c70f961f344938917120620144118847117a05dc10483e504160ba244dc2af00ee24ac83f912b1f56408401881d101b609d41288833122e1f2c46a81450276009c44d492b80ee0abc0d683ab12be074412a8833122e26ec09d814502c224aa4ddc2af00ee0eac0e882551066245c41387cb00aa009c07a84bf136e036c5c88651137600c49fc49bb8ca2400c01793f8936f3e040ca8f6892bf01dc815908f04ea03e40ca8253079205da403c2e3100e45148c891c100ea0eac15c81d104aa20cc48b88270fce477c0b0813b01ea20aa403c45105c6201c89d895f1f8926d631d802a92bf462c06d8055035a01d477482af00f6038c4af814502c247241119095067a4b4c3e387cb124e245c3ee8823108e0324104820d05c20ba40e686510db209c437f917123b2012437980a70156069c0d289a98d7e1e2a4afd18b027603d444290950326257c4d489b182aa47524d4c0db035a01d496987c7124e20140bb83e507d62a6a4afc13b212a064c07a80270282020c8ea815512be0cf4547495f8062036c0d68075055e4b4c3e387c90f961f344938929122e240c40288230fd6211c45e817702360b84174820b039a0c1c13f88c190a620f6484883c841715cc02a820b0ca211bc3d1879d23aa11dc2db480780ee0abc22882e3100e0744460814502c224ac48b883304aa0eac7d5907f229a235457d87e692570abc3e588270fce3f4c46a90a28fcf01543f348d581b64b4a460c1d101c601dc157807b0276009400c802701ea040c4158e991f5641fc06d8031110a069444d88c104a24534198827104e60cf40a980ab22322a5410086bf0c661ada460cfab0062036c0e88077055e226c128827304764462455c4e924c5226e02a8833122e1f2c413805f1722224e23b865108dd221607181c09057038c65184be900f038c03b82af08a20b8c7e0912b00a2036c0d683ab100e0514847803101f2016c3e38927100a20bc0bb81930a15201e1d581ad01c604ec07a908f0062036c0288077100e0702405c6c90f15201e0c981771012245c3e5805b0ff705548da47f981c601ec05480a703861c063668299248911461718451228a1c048c847f582be04ea3bdc07501ea05dc0ca909a8e03470415c81d102be49ec09d819301ea12fa228c2e308a21dec380913a8fdf123c8e947e58d9a0a7a380c1ad00ea0abc84a87012062035c01b8195048a088c99e82790c011c0693d81a70dea057c09d810502820154157824523920cf4104882b11ae1f943f791d30e0216148eb47efa12a3ba425291d50ad647440ab855f15211f9e19e8a6c8fc7094441b88d70fb2328c04647e1832649ea3efc27504e6409a3bdc15f027603d40e882af24f6064c25f81d100ee01541578245229a0cf45368827122e20cc12882730e4f08f488c44bf80ee06b41d584bf02ed1146157918b225606b41d584508a0f4ce4418445180ee057c09d8025003e006407a8103211e114481580d704ea00dc0ca8e8b04a5) (ReplayFast.packedGroup 6 0x10843a04a6d80920a6c27580aa94a301240718ed51da6029c3eec29b0fb911460a283391daa057c87080530356276c942899b08a2034416891b90a0613f48db91b324b6188c29785e107e50b8e48f919d211e0b648b7804901c63b5476987f9034a069c1718fc102a629363c58a4b80920a6c51f80ab0d7e29bc16d8ab885c7247c8ce82e3211d28fe024829b01561b1435f8af2923f0ce41aa90e1211e09147e080db028e21e6018870180b62e4c4ed434b90f23f041a5919d123e1c04847492da35a13948d94701a2de01248ce80db01c63b5476980f90062054c02d87c90f9e29cc3dd8701032606940d3811d236a157c8d6892d04e202ac275878a944f1c0c27e8516925b4674155840f05c11c0602480e31daa3b4c380491f85b2423a1a5c8791f82036c064891f211e45bc024837501c63b5476983e3125a0584870834b03261c0605380a90e02071a496c37501c60f8c0e08193034a0d2c8708929a706040c9468400869700c407c81ab028e016c3e387c9264e29cc094812b02360bf43ae832706962164426491f81b60aac0198273039e0944419931d00b61fee3fd908e90f3423c122919d05c70b6417147d582ee1b8e1d484008817010c3fa802502060cc41b8829b0f150dc607187d501550b661558273007a082e0e7832504a207bc40f883281930304064833905b2082c43c4223832a247a105c0c101920b641b8913b044640c420583390dc6082a3f3c0f10a5d082e8e6903104163f12379d2cf11a9082e2068339212a00bc06b82ad035a1bcc3e387cf25121eec10546f39362016a371c601092b035c1568039039a09e410488251b9a1f84046440ba39a0da4876833900ea06b407d84951f8a035c156840a892b0ab411c85db22e10dc616c81d1055a088c06080c906720dc4810827504a220cc9b687be86e30744156837104aa09441d582752089088e16c80c101920ce443c849505b2030406487e722763f1406d91cd035a01d4156807b00aa0ce40718929125a05140b081330446425446a87c70f9e4c3c94488db0f76082410683f905d20b840e581cd0ca21b8c37f827122e2476402486f3005602ac35f863b0d6d24b677483390182425449681cd22e201243fc8193034a26c401880f901c6036c8e681ad00ea0ab403d808300aa030446a87c70f921f3c07e88db14e61eec0bb8179023a046c068853b05a6289c41c884d060e102413f82e0944f038c77492ad0b7e13ec8e98709091a287e29a895f915614c2496d095055a082497287cf1362235484a4929a39a06b419c840b21d91f9e16c84950182032419c89291fb21efc97287cf21521f9c46a49298672074415687bf104a4b945c787cf04aa0eac7d5907f11aa249e0aa91608deb1bd4104491f81f212fa24ac2d90182032419c849510f347948a291c1056a0eac0e8851384aa0dc6419936d04110da61b4873506e1125624a91cd0a2649ec0d281a710f11fbe06f87ee90f30384021815f00de091443ac23d1057472484a9171066e0c9424b91d50ae247440ab86898abe29fa24ac2d9055a0304064833903a21efc4128b8f04aa0944139849507561c9a24ac1d1055a1efc4128b8f0d12094216cd12b2352462c8c883ab056a06b44af91a92316464406080c906720b647e0912b092a438406d81ad056a0eac415814502c24674847840900620fd402d931d10e920ae8478885006244ac07c80db035a0eac0c9817710124c74222c7fb00b50b6603d912b235206b48c582b50756464406080c90672038416c804302be49ec0378193211e03e4415887903961024222835123390fee0da83fa897b0aac25e490d80e6243248bc05525c1212602a88488a8f15142a3491580ee2d6a489d27d0b1112fe15a84be922301dc9d8490f81ba4b1a256c0790959242e281932c893f0ae424f490980e64eea483c777253521de0398876920b0acc6dd4903818e498244bc8970181017e028805e80b7014402d406180a2018202ec05100b905de03a817684130154104409180e6024204ac0730129094603b825082f301d40bc417f80ea05fa046c073011912a603c84a8841f0154107420d80aa0832098c053026104ae029812a825b014c096412f80a604ba094c0530251129e03c84a6895701e4255408f80e6023a049c0730125095603b825484a701dc129417d80ea05f247ec91f121d23b648f88ec90bb247c42e48e1923e23823d8c9170f6122ee48b88ba903f245c40f47ed922e1fb246dc92728251ea649387a89123249c47e487d924e2242437c87d10dd215e43e8856908321f4420481790fa205a401c87d100506de46d81b69193236c46448b791b622da458c8db1161228646d88a0911f236c447481591b6205220dc909083523de48488f691df2424477489f9212227a446c9091119238e48488e28f7b24b43de48f1925a23c2474c92d11d121ee43d890691b321ec46c48bf90f622fa453c87b114d222e43d888a91af235c482482191ae2082469c90311a522f648188bc90c7240c43147ad92521eb2441c92911052076494881c8e472454391487f92261c8a40cc9110e451ef64858722883721fc20d41b7903206da00ac7bd00291ee63dc80148f6b1ed400a47b18f6200523d6c7ad00291ea63d480148f7f01543df49db81f6014c98b49bb87aa4ada495c07f2545226e03f92a490e3)) (q (ReplayFast.packedGroup 6 0x460c16e908704e203e446a80310f8e1f243e687cf261e4de453988bd0f76082412a83390752218400c804b028645ec2b9855f08fa047c1bd85b490c30ce407180a703260ffc08d82d106ee21848c2495f96ba038c155837502c228fc16e908721ae064c13880f911aa06ac05387c7003a4c9c987812b0c16290a3fcc0e3018e292c60e804916ca1fe44af8271014e069c5b392e50f9e235460a8e5f15292d9e02480e312be09c405381a7032602ac5c88b651496031c0e882ab04120ce460784e9187a1d1473e8b67027530f65b2878a982b036c46a805b006a42b2607c1d10556082419c8b9101b630f460787c90f9e29cc3dd8c1520d603e40188c4582360ddc38282e8981f036c46a8c0f27d130f663d8c1582762d9c364864d09d9257e0e882ab04a220cc98e8c148ff301245ae80c703a2015415580771e2a1fe4851819312bd30765258057048d2d7606d82ab04e62d72525c0e3018e07441558375039207042f48193034a28fc5258c150f8e4c3c10483390f161d243a183a6982b038c52581c1034a07242f480c711aa397c3c54c0f88fe42d251fc1d100aa0aac03b82dd04e6421c4afc0f911aa00c43e387c9261e4de43d48a730412290c12a8631023604743ad83ad112f0c1c228c53d0f7a213216ec0db03a20aac5ae8251210e20cc98e88d485370b8c14d82dd01ae3da4122823d207e225c81342dd83a201dc62d8c3d1ed10a6e16e81450192038c22880df147e202c7088fe31f02257c7e982d91f6a01245b28885034e0a6c3c5495f81c605140e081a512bd28fe11e80e3028a010c03780df1889114606482dd05c611447c082a11f6a28fc579cfd302ae3f9251fcb65028a257e3ef8f9712530d5449447df82963f92150c1d104e60a8422247d58faa1f7c0a4815722191f7e835815121691f5685190fd0296481a228c0e3028a010c9a642dd85c6032422880d705ba3da411e80d703a20aac14e87df204e0944419936d04120ce43ea903f112f0b6480147d581a64e040b18a6e85bb114406f80d305c60b744058e111fc6225c0248b650faa09c405380ab034e1faa3eac0c905c60b7444b8b650092037c7f18e11101602d406981d105560944419883526da4c8c10483391f0203e445581930fa922ae05488ab038d225e0e8805505563ed4139890504a220cc9b6820906723e041558fb504e60944419881f266a194406f8fe31c22202c05a807701f20b6401e8fd30f6207bc208831d112e05847cb812b0ae611d244bc0d3038207241d381a50d1a1a444af42dd8086037c06982e30556032463a827104e60b749c380ab0326225c11c8c0f01f228fc0af8c1518f62e4460e910c947f4e1c0d381a5008602ac03d806f147e2bcc7a18f410f152bce28f8c4715e5225e1389387034e069444b8eb90fd6460263ac2e3047a31d214dc29b191313a40554c7ba40a2e448854c7583a20aac1288833266a241432880b500aa01dc63a815f02c631ec85190fd22ea03e401e812b0f6215cc208847498f72e4486b82d920d531d602180df01a601bc622c245093242cc8c082d9240911461718451188930f613a8c3c988b07441558c5b1ed209d412893cd0fb23da44db8c451f01316e11e8c5a98e30e145434b69a07e2e448094a6f839229bc2f481a90f0e0f645b486b498b707443ef86d903a21e9403b8445097a09d48134c45806e023261ec4bd05431e9436c429d85421e1c14e46d985564ddc128445185c603240718451101638447c086d91fa60b647da804916ca30f413880a70156069c622878b1fca3e0453686bf0d8a3f742b8855f1b45316620e848908c531167c08fd305b23ed402480e3187a09c405580a7034e01ec16d8fe5188a3f8c27484e51fba15c42af8ce9188f1e3435a4c458e061e347f44c3d83a201dc20784bc96cb01240718299149b069405346d99f021b64139823b1f691b6607c81d100aa0aac03b890504a220cc5c793cd26da211410482e5067229340b08f970356277c36c8fe915b30b442024a4d83a20aac12889051c22202c07181c1032606940d38ad9149a3ed256cc1d1055620cc9b682090eb6207c3f693cd00aa01dc5b2445185c61144139824515b2057c60a8b91047a435a60ec1d100aa01dc2729107007e157c08e87e9261e1ea452184110ca2496260ac27318292b66139804301c609c40559387034e303c11e8ad896cf0094081833104012b66021806f16ce125c24c91830ae213b42af86bf15b1305611e9174981f08f48434b9186822e0e3df92e913b52da616883fe88a30b8c0e882ab00ee11425b3c04300de08f424b917a96cb00f43dc81ef03e204743188323086e190c29e92dc916f22dc43f4b6387520ffa5b0d31d00b52d7e20e846296bb073c0198b5b84a24e9402d4b598d820a8a5aac039039e2d46046891f9c4e0942222c07704e6073c25e42e385c640ac06b8275123e45bc8478195006e02343eb931d047a11147e04b4f85ca1e941704ad18e022a8e19c840494a32e4c02d491f81ae09d41558077039e114612884bd171e21143d282e4869706940d3878a85c70d2c064891f233a423c16c916f05c6114406d823d1f8111460a2804901f2038c03d82ab00ee11447e0803100b61f2453991b514a2069c05485e7038d29460a280e31daa3b4c5288193034a04742af91ad152b29b43c54a838846) (q (ReplayFast.packedGroup 6 0x6540749171053a09e424a8a59067229ba2edc0f900ea0ab41a085db0c0112f607480c905c616d40db913b055a010c14d84bd035643b40af888500de06940d38874897b425407c804300f601d402a86f501d220a4972928513be04a460e90ed268e474a14dcee91dd6010c07491c906720d04876815f110a01bc0d281a7081620aa0dbc2e3055a16d403b81d1036e09d406b825110664db4393829b229a12f41be87be8e4f0b8c0e882ad036e09d4128883326da4c7406b80830b6a0a6c8a687bf0682433483f8a95006e3eac3f087e2836f16d414d914d036e41fc16cc15722c106de14d902105c616d48a680c90e4e3eac5ae911900920b6406280b501c6074415683e320fe23543e387d1261e4de445387bf04a209541a0833b04e20ec405380ab10da13040db8c3d22be458423f861b0a2930f60d38e991d3613a461e42d9a29a41fc16c91191ab2036c11e8faa9ab341fc071914d00f601dc15680550e4e3eac46a87c7261e236c3df8a430682194486680d105a2459427e850322be458c2c28cb9891a11ca393d14d20fe0b6439346f3a45a140c91545b58b6a1bcc65c91909a0b03f40bc4b5584ee2d5265cd1c1228a40dc1228fcd213632e40aa91f299730dd40ca80f9005e03540e880750566015402d87c70f924c3c9bc87a914e61efc521825104aa1d6c3188277075a225a656c2ff075d32a6264808e96a30ce41ff47e384ea2d42379c2e3055a16d4379913b2042074413a80d704a220cc9e6931d0fb232a47d5802f00b6017c43b86d9028a143c3f180f122bd32a611c93812232064c5aa46f38b6a0a6c81882451f8a1bcc4d8c9b121291bce1228fc5005e035c02d87c91b9a42540ca808d04f232a2171d12b05c6462a2dac0c9048a202c2da91911f9a45148e08c9721ee426c0a3803100ea06ac37980fb0566074402a8cad0d360182656ceff08ee32b40d281a719d132b665c804b195933a66558a1e9973038c05484e5195b47cc23e91e8943f038c50f4cab8e1e1e2a379c0e300f647c406e82b300aa016c3e38c5b11b516d612280c90b6a462c7e286f3212932a611d91708de71bcc8e980e7006244ec07c80db00ea0ab402a8c9721da06ac0a3870111aa0ce43e3932701fa236c095857315b2476428191d70c46257e30b895f038d1bce06d913b00ea0ab402a807b01c6307464b90ed0356051c3794c9781c605840e081a5125116d607185b4992b00a423045b58b6a325a63ac47f27d116d60a28c7503a20aac122837501920f8c14d8fab16ba058488c907f219a16d4024803111aa03dc13887c70f92029c9bc8a730326325264cc7430f15325e63a81d1055609141ba80c907c60a6c7d581c10326069483f8929006243340a380f716ba23543e387c926f229cc64ac2550f6e046a63dd3270fd131d6171912a98b713f4623c0d105a247da622c8db289d307627e80d105a24762607c55f02392d6e16886fa947f42cc27e878d21711ed608e83f70f690b7620e847485370b7414d82e3019228fc06680f116b607441558861181e400c0aa9050981f1f1c3e980db04ea00bc43b808d0db2017c0ca850f21652d6e06d82ab10c21f1c02d93e9005e413c23f905090c307444304a9581b6235402d802f2005292e13a802f16b528fe16e829b01b60b8c0e88055055601dc51f814514962a5413a900316d240fc07c803111aa1f1c3e487cf263a4c3c9bc87a914e61eec1048a4304aa303c60e904e9033047429e855f0837106c40c4c1d8ca2104460ac48d08dd303e07c82ab00ee303c9ac81691889303e328841109f6414c5b3c58508e92a560a285b4949705140e88055055601dc0b085b504ea400c80980f9006223540d5869b8f8e4c9c98787a902561a6c52145b583a20aac48282510ca220cc98e85b4947f032416e829b05c607443f19003147e0ce43df92e50f9e2354525814706aa404a51fc2dd147d1f8e06d82ab00ee09d401787e29497400c0a9903e947f03240e481c10bd206a41ec840092bf16ec0c9817890c34c3c9bc820904aa1fe619c8b62879305dc1e482548fd717ac3c542dd85360b8c06482dd0fd61fe40a98155240d1fe6851815921691fae0a280e303820694494845188a2051c0aa910c8e0b4c7402f4451a0d6053c85a42dd8ff20b7402480e301b6074415588610ff2114416e8b6500922d7407180db03a2015415580770412290c19c875b0ca2257c19d85b50f8e1f243e787d126f229cc3dd88a704a2095413883a9014e02ac1ff8193034e06ec16887eb01f200c408d87a9023a0ddc1bd82e90dfe1c1427485350d6a1a4469547058c6214f440c87050a7a18c4914855f08351fae26080c71cbe42e485a8a270fd642ca513c0db08fe289a4afc1d100aa0aac03b90a301f2235401887c70f921ea49bc8a730c62094412a8271075a029c0c988978236225c08e445185ba012407180db03a20aac1ba816108a2218641292e5171e1f3c12888d527d2305413890b508fe02ac27290b288a32d7407180db03a2015415580770412290c19c875b0ca216d43e387c926f229cc128825504e20ea41d680a707fe064c168886101f200c408d87a9023a0c1c318845090c303f4993906b217206ac07d88db025605e428185730b76185c85b45b581b623549f48c15216a11fc92f90b285bb2d7406d81d10556257c8ba8b9121ae) (ReplayFast.packedGroup 6 0x47fc5c8927b2201307615981d107560954419936d24f6064611f8190843f087c12581d1036e306e7ec84bf01f23e0254ac0f9047e47fc3f685db14df08d48bc4a59856607441d584bf04aa03e441990a326da287e19e87be843f087c0c98a1f1ed201ec0684a1f84960acc0e880c9143e41141d5825510664cd4218927b2025287e15981d1270e09c41288833266a4db493d823f143e06460c887be943f440417191fe8b6b06b40d59100843f064c10f824a87f74cd4218421f81920b1415981d100ee01540e385b50c46087c7ec8fe91fce0eac0d68503049d087e06482c5038e188c0e08085056601dc02a927b02c60da450f904520aa414c80983ab0322087c28183fb093d16d60e080c9058a01dc2da8a6f143e3f6452c8fe8943f0bac9c345b5819248447f1904f143e0eac93d8163052a0a5c1b48191079e16d2141c33d050529be03b904520aa29661d581ad09fa093a50fcfe3270e413a14dc4c1011d092e064918b036e0a6c815912b1f82423c07c824a915718a432346f981aa142e017805a84971be406a802f0a16030c02d87c70f9203f46e6817704960232285c6f901aa2d5450f44978c46071a21bc4370f8e016c0018005097d10de1d582b501fa4de4285800f04a90a6e064807b036e3f0476a918b22563b4c21b89db233a29648d482c3052645bc01988ab092d0a4e16180e5175a2d940248293034e02ac14d82f8892f016c3e48a73211e03e424b4a59a11e03e425f81cf143f08dc8b7450b875606b40bb44378192039403d81b71f82462c8958193175a45bc28591a90586276c8ce84371157037479891b2886f00cc0e7805100b6423c3e4881d14e61f1c03a80f9064a1ea40f781f3023e09c421b88aa93b70904064450b9f822eb48b7803301ca0ad41d5850b10664c740308241233a423c2858833103e00cc0e780f9064a082c48a81f304e210cc455c0a7009646b23f7c31125191bd61ef86c7054916d635a8c1a881700dc205429b8d8a1e2a0dbc243019316d40db80c923be426c0ab91f2819306dc8a291910b6a477c064829b1f9a47045c890f70dea1fbc06980b901ba03548f8903700f61e348fb91c103a201d415980551dfe3c044558651148620944168b8f10f6426c12a86e501f200c41d486ff0f5a287c20881a508da07044afc137080122ae92f846f23d210a421386b923e611f484d856d1057157c6a147ef83a201d415980550fde40dc017805b0f8e1f249bc8dcd14e6094413b9173213603e40ca87a9023a023c208855b098210d48f4804d08bd1fbe1598055115619443f7882b23e91fbe071807b00ea06bc3f78503188d1fbe46d87c70fdd22ae1598a4325ca1f3c3f7d09b0062016a37ac6f501ba12348f846f588ee074403a82b300aa4fa43e387c926f237345398255213603e401887a908221bd481b819516aa047404791730ab6130421a91e90f97013432684648deb015403d80e301f201d4246848923e647c48f48c5b0abe236c0b4811c8aff04f4013846c86e30ce43df429b81d206dc8e09191056616d48ef9145172243dc0af8371053640dc06c91f1094a47a401d849900de426c0229173081709dc105429b836e47042da91df232245145c890f702be221414d909b03260ce407c87bf104a29cc2ed840a86e306dc8e09191228a0dc481b82b3213606545aa840b847a45ca1b8c1b7238216d48ef9191228a2e4487b815f01d203240e880750566015477f8f010086221484d8193034a069c07c829b06720d941ae87bf066220949728a73171e094413880ab0816277c0d791f50bb645cc1b8802524fe15fc09e45db807a125e192811a881701ec77f8f0118b61f2c8f8429b82be010c7808eff110a069c0d2909b01d201bc8ef87f50816040c8b98333064a125c8f985710d1247a20dbc5b5036e0cec14d44bd9506118a19dd1c9212a055c8ea42e38682276a14dc2e30b6a06dc89d82ad0676034c06b80db20623f14021829b097a43b40af87ef00dd12f64ed87fd25ca1bd219dc0c905c616d40db91c922760ab425e8fc5045a43b419d9031005e016c3e48a730bb606bc8eb91d5212a03e40ca811d0abe47442c28875883a122423645dba3923f14017805b0f9229cc6e687c701fa0ab403a805507c6236c8ea909501f206540bc817702360474047853b0642157c1d7886b10da227c46484cb09f616fa19dc1b705c60ab489d85b5239212f47e2822d21da03247758ee900f6038c30085db018a06bc8eb878d23b2425401888d50f8e1f24987889106760834328858508ea009c214842702860d0e1b2835d0e810cee89d80f901c601d47758ee9055a0cec8b88b6506861b9438191d324b6188c45585e307e50d0e02a8651040a1eb42088b6686770cec1a1881d14e601540e6832503e61d4c3d6811f0c5210dc29e841a9057161423947e38c661ada300c07500aa00b4024804b00b642548b891d10f9203e40e6832514e620743d6811f086e07ca2edc0e300f60ab411690ed00ea015484a80f911aa1f1c07e88db183a03448e982d123b2140c8eb86230b0a257a25ec0c905c606dc89d84bd0bb606ac876815f0c011c9e046811b0fda1f5a2edc1b7097a40c417185b5239244ec393815f21da176c84a4727836e12f406482e30b6a1c9c8e447e18d761ada393d031227642542ed90ed0c0308f489d9031212a)))) (q (q (ReplayFast.packedGroup 6 0xcf43df882525ca2e3c3e7825100c209c423b821f034e069474c8ce8843f029c025916108fa456a0f9c347043d05c6031808501aa037405b80d3049603240f98171209d082e469860882e3400c07c8171208a0b0c01888610f8e0184161905108fa1c5482482f924be09c4328890482e307441d584bf04aa064c4199335086205c40b4822283e7018c042824b01920a4c161807b01ba031c0e880b701a621843e387e910360904205803100c23cc407c85b5240a10dc192820b0326047c0f98271087a029c025921c88170b0c03d8f3121650f260c983c88527018c04280dd016202dc069824b01920a4c12083fb01f200c420591ff0062074402a85450092012c8bc920b064a082c38a82710c02064c28985da8c03482c05684e709d2071c17c851d058a484c2b886b508fa20aa2a2d1ff0062074402a823722f20c941058271014e02ac0c984e50bb6482c289c7e90fe229cc3d488210f9207cc21980608817074402a83ab04aa20cc98e936d0f620184521841111250fee0e890a90a26428a1c5cbad00920c841a5429383a2484485983ab01f2095425f883303264cd49b684310f7e442c19e8169240902160648a6f00c6092c064829301090dc62a4856e86430a5c64442938586074405a80b705260c847c089b701f20f241d48402864308fc1618d7b016e2da46dd8c5b21fa41ac2058370852702c405a80b701a6090c7c08e1110160b0c1498fb506423f4c43087e91b8a10da190ce1110160a4c7da803d01f2325c7cb8fe503a201545c18c4706920d141d48255071620cc99a936d0f6204ac52186310a8a15d447e88c50b7d09ee16187ee810b092c0e880c900c6034c05b827b183602141908601046a088c854904523fe102c8bc422383a20eac1fd82228c0307440218a591e4a42a48ff8a951066094413893870156069c0d28b912202057c11a9179066e0c944d48a848643092c0e880c900c6034c05b827b047e306a13dc60113b608d430089db032630f413d927b0641276e0e88fd91fa6144e1d583fb867a144a190c1d11b7a0c845b4803d270e09c4128820b106647fc1fd90fc8c03064c0b4823f06433f647cb8347170509ee60e8f8080c7092c064806316aa276c84a8ad123920f8c89d82d501f200c402d87c70f9203f46e68a730c0210dc08d811d064237b4818808d04f620e43d792ad075e05dc0be81af1beb14ec2df4deda2762b448e4803100b61f245398601086e45c47758ee905251806018805b0f9220740c98195206203943008bad014e45c413881cd27152b4684a82c322762b4481881951bea37b48764df585860d542024ad1a2760b0c5688ded192e43b26f6c03100b61f1c07e80f903561c043fc817695a300c41618ded15a243b24edcb5500c6092c06491cd0572276c8e4833d1be208dc8b84df1839a4f9c57d82089bdb03940c981689b871fbc0e04dbf86120cba5aac0630192090c7e2443781f2176a0c8c23522e1018e12580c9032210dc03147cb856621822dad1811e820a4a21bc43505860acc43087c700b600bc0189002886b03946df40638322018c1259153086a16d43e384368b6b0acc0e8930f26f21efc1f78254886b454c21a914d067a1efc97287cf086f016c018907e886b454c15981d128b643340b0907f0062016c3e3930f26f21efc12a83e507e22afa031c0c901de018a20dc05d075b4ee4047422d8fa2229c28d42238b6a40fa0b8d013044641aa0b4c1610381018e0c8824b0566074403b8055019208b40908063035a0eb4822802f00b61f1c3e493791b9a29cc12a825102d205c413b808f0f5245e485484c1082204742ad84350f96482a1d6c1ad0566074403b805505aa020c85480f90062016c3e387c9261e4de43d48a730f7e290c12a82510c621d6c1d68169023a14f43de872310721f0c1a685db0501018e12581910566074403b805500c610dc12a83ab075a4114017805b0f8e1f249878dcd14e61efc521875b215203f420d4437856620cc98e936d00b64fa45218035005e11dc328925d2091018e064824b032210dc031822c8d371afc35b406380f60acc0e8807700aa42a407c803100b61f1c46d87a9082203441628063242e16142819214886f0acc0e883ab086e09540c98833175a4c749b693e700b64fa4521803508ee194492e917a883703e40ca87a902f2023c08e86310a8a10d420d45b58446428a116c2b303a208b488083ab086e09540c98833263a4f9c02d90d7005e2d52116c2b3045a16d45cb834723fe03ec34d823322f11a6e15981d100ee0154019869b27cd2d565d690128323092c064819114de03bc5aa4c478586311a5aac2430566370c7cb8da31fa637146df8f6916aa08dc7da4dc585860acc0c98f81136e3f9407c8bad1f6a00f4192886104161fa4138811f014e157c0258fdc9b47368c0b081c107b224a26e1cdbf136e316a6dfc07b058603426ded0d7172245d26ddc19520d62e448514da385864e226bdd27b0fdf100c20283d90fdd35661ff87f502064a3262dc2c3056607440d580fb07920ea4623c3ff06722e0a0c8c0c901de03240c88a6f84863eaa10fc0f702521ff497287be8323092c0648191043d0dc611a90d68323074461e81911fb2088c7c0419185662d5453782b303a20eac25f825501ea20cc9b6819106e21fd261ec083032626dc60ecc1d047e) (q (ReplayFast.packedGroup 6 0xb40248e13106620d498e93231c8e390c3118e451f1a0a847c54e4781421acc26f86c10d764a5405685bb0c1a064c2998e451f1203e40be4e4591aa0174871847f21c9384e12a8e0103a243525c4c7350e7e16240a2872d0e721a540508e430376188c310878b0ad62e2405480ad005a012c02482711c8a3e5c86b90e1039e384a722c0771c892e2603b84eb0d9a1b14053802d00922e24722c6991f3a439c869910900a223540e880f908261eb43e44b89a21e443486b910b220e09cc381855f1711390e0e381a707e502862129293097200ac30680a1038d38fe7af9017201e403446a81d10f8e4de412a86950d32404c94985c90c1a06a40e34e35867238ce06684049c5f00dc15582751c5e094c41993cd263a1f6402d808d032a3e22717c2750d2a4a4c7178f9d0d323e5a717c03700b61f246e68877011a13140ca90cc9c1341bc830906d1ee211fc1558275005e01743e393791c124ebc82e81d10442417a716cff920163fcc8028077055606ac07d8e2b89fa3872712c6950d324a4c8104e1f9c124ebc7cf81d104423e8270ec0532665386e07b81951c2f06ac0bb93d10255384e46a93a5275d38463818a2705ca13042628275252a44ea706d16b227e1c0c13a82e49c13073c13b93ae9c0b0c2c200450785560b8428393ae9c030aac0e7827304a137fe262827901224cec1724dfb8e060ba26fbc30907ba0cc26f6c3c511350e5e3b083970ee13716161840687470e8c1984dc3a3420cfc8724dbd8c5219126ddc8e911b9368e2f2878a9af717942b74d598aa2175264bc2c90809322635d878a98b710942374c4790a2089a44ec32b0e3e191a233c89d099d117622e801d08cd30f607380aa983b215c1934c1b918e227c2674b918bbe152c2b54b8389660e2a5b4c30b25192d5616b88df0c861c742b04af38882133a2e3c5fb0b8d2b462a5856e87670fac1d94a9583fe0cca542c76706d929be2a4856c94b315242b54a4b86120cca520c8f11071276e22b864e93b3078411349b58ece04dc1b649b18a0a189a350c6d50d4124b64568868924f18cc35849058bc212cc2e9489d91e22272430c767026e1622417c1850ba920ae46288ad0ac520862a585d285eb0bb417a481b87ae1e2a16dc1bd01a109f616d827c901704640cd47fb908209fa3fcc7af10211fbe12f86b28fc7097c1e543b585fe0ed23efc1d704d11f5603c80770f6f18ac351477b93b21e6c52047138a761712386c2c9078a101a36cc0790a02236a344c07b288519a62f085d8871b11fc23e838d236646b40738665809602a2300d3fb25de176e20f926e8b6b176c0d585b48bb7176c86481b322b1176e0d881ad036a43422e7c14500ba11fc867449781e2125a2dac1af035a44122a2c0dd01aa036c81c44318afa10c42e781bd0c1d14f631a86b08a27454c85481952089139e02180a8897f04040c444378d9a13d2218c5cf105d109e19f812888171c2c17c434596ba0acc0e8805100ee00c446a80f70f8e1f243d4930f26f229cc3df8a4304aa1d6c1a08345068e18c43db83b1023e21a429e88fc87f7036c15981d114950e3623f847d12590e2e2a885dd0c1a174a19dc41d0b0a11b2190c6bd0fc508fe0c492f70212174a0dbc273039e1b62064c0c9007a06dc11f89b11f8908fe11f833a85c71c3493242938c7a26d2127c6650cd21d020dbc24f007a06dc493907e836f032401e81b70526093a16cc63f0e8108ce11990d6852703bc0a282930586370a149c14504820a4c0e882b301de07040c984bf01f20fea149d1ff02a642a213dc5ed0f15093e06481b7007a093c13d8af31f0109ee064803d036e093c13d907f05b2453213dc0c9007a06dc1278293032609ec01e81b7056607441fd80f9097e1dec8ff4293a4f61f52127c24f047e3eaa127c0ef03a2051411f8f810382064c60d8da30fbe3e5a125c429084e1d020dbc03d036e1fec7e0422380ee0ad4945419187ba0cba042c077056a0eac12740638bce13b201ec0c90496018c06980b7016a021401e8fc501ba03548e9903122763bac7748191071645c20c8d0951dd63ba40c882c30e2a090417c91c9052e0a541119263046b064c0e3421f95f61d4a0c8c1cd212a00c407c91cd032243b410f91c9064a0cf4104882510524b9453988630f9e047c1c680610b4a475210fd1cd212a3bac774816102d207240d381a50c46498c8eb91d5052e1c4c19082f900960b148e8857123b2157c3c98ade83230d1c21892e9041100f61258063010a00f4818913b016a02dc0649095032a087c161823f23920644111c0f9039a10dc3f480fd261e05dc3fc8208843f021489d803d2062425403180d923a602dc069824b0192087c876927b02be072411a823f094a17a48b891c923a206a48ea8571064a0f74344421fa39a0d1c21887fd25ca08240e68190807b03241258063010a08fc8e4913b016e425411182c3046a45c40e6803d064a087c0c981a5086e1fa4993930f05c6082487683391ab1087e0e6927b270e43b4138821f05c5088e11f91c9239a0cf484a8223032608d48b881cd086e082498787e8844708fc8e4927b175a4e1c876917104e210c40e6803d064a087e0f788210ff905c627381a70151021603180b701a6092c064808501ba03540b8915f204241fc03d821f05863cc210fd1530062031c0e88241229a) (ReplayFast.packedGroup 6 0x35407d81ab14a204aa0bec0d5005e125c311852f03260a6a050c7350e7e05842c48e3510320ce45c48ad902c605142b9817d014201d40d580fb02561fdc5c792ff068a1a2415486e30b762d741c688930a66157406d8e1d0a02128c84c90bd1c0218c4845455d8d120b0c92d909c8a67051434482a911260b0c09592850f9a1ffc45f87fd25ca1fdc53980310aba235492d853323f2303c8f5489381ba13e470e4533828a012c20e868905860aa440c8533238601844498a428abb00c434482c3059a0aa40a2812b0ffe22fc3fb8a73266a014c56c8a3f181e15740258e13232e14049ac80dd0a66464a709c12b250a1f3420a455da31e15748d84c0f8062157c23e811d0b66064c30c81c6947f46548de855d81b6140470e438d96ba1cd439f81610672162471a8819014205f40d580fb028a15cc09587f725fe1b8c2dd816317120d14200873d15b220643d8868905860b34154807b028a03ec0d5812b250a1f3403a83a9076e0c6418b8e170aba384c92d8193005a303c06d8e1d147e23541c691b4981f45cc8f880dd27cd0e3606d88d5071a01725aec3390e7e1cd40b0858915b238d440c873d014205f40d580fb028a15cc09587f725fe1b8c2dd87b102c62e241a2868905860b341548b8f266a2d747e68fc51f82074420083a9275e15741398fb48dc71b8c0bf4b5d8d120b0c16682a9035601d4029881906722b640b18b5d1f7a3f0c7e881d10d321b8c12a4b5d8d120aa440c8ad902c62d749ac80df24b63f1c7f586991c0208ec7db4b5d90322b6428084a309f23fac7e58e010c623eea40fc03f181d206603f82c901a10d160a2857301f606ac03a834503261b8c70b47b1a5264a542a2c6bf0d65105606d805a868b15cc09592850f9a2b6424b840505520b3416183451ff640ec81c8f650062037423f805c868b04ac94287cd068a3dbc7b580df1c550d162a28e2d0062235402e902f08fe40b2050c17d0e7e1cd40b085891c6a058c05082cd1545028698c83b707820ce45c48ad9028a02840f88e2505862a8a0f8c60d038e178c0d440a1862e0c641db83c107522e2456c81450e5a1ce42b9807b0d12105415482c30aba384c016804b1c9e07c4050878a83e3014c7b98fa31f5e3e847d48f9f01ee01dc0e8855f04e64ebc41987ed103e22ec3d8811d03e2064c21981c70c3216ca050c689055205142b980db0142390c30c81bb0c460d1402d87c70f9a1f449bc88bd114e20640e893af04e209cc056911b223e44742608a26903341dc89f913908fa157c2d94345a24244c489591150d322d72050c0db00f63924050860d0d2a071c0c9834520ea03dc40c43459ca20d1471f91389ca341dc5ae90729c7f036c02d87c914e603dc1a28e3e9c9f1a24154807b00a644cc7d2912320f245248a1807703a203dc23e80610f8e4de43d4825508261a5405091448f6b014c7b98fab1f463ebc7d08fa901ee01e40e8803f0abe104c3da4e4989be4a5234bc0db00a61a5c83e9083210a41dc83f9075006a11f4209807703a201743e386d9024e1ea234bc0db01ee00c440c88d50f9229cc34b91391c7f04742af913e8d2f036c07b881911aa1f1c018805300ee07441a286970f524594209915c903300c489791290ca711f42af865300b91a5e03b803101ee014c34b86992256458446a834903a21f1c3e487a914e62062712d01b203a3fcc7b09025203238941a24b8987861002232c0f701f63fca0bec33902c205f420b8465202229b6161840488cb38d439a873f02c216240b181450d120b0c7c890fb0062119406e90f9092e064c0cf90c701f214cc02590f508fa157c0308653a7220472299c497034a188c20a872d0e721e2c27480ab0d8e14ca318c4150e5a1ce40248b650fba1e2c2748c3c8abb2d94024872d0e721cfc39a927f00f6100418c8e1288cb05840b1868905863e440188339059243a416690dd0552051417d837507c610041e190c7086b03e41a644158c42069c0e3434d80ee074402a805b0f8e4c3c3d48a43082218c4328875b08de0d3442d848927ee105487a4417a0c610d47f8417d86721cfc39a81610b122b6471a8163028a1cb417d873906ea0f8c20282a9059a0b240be905f1fe241847b8907101b611940e384010c420edc1e1841688cb0ce456c90710e5a0bec39c837507c6067c0d281a7082f416c07f84170f1503fe02d80ff0f91105e019803520ba29b483440ff80ee074402a805b0f8e4c3c52186510eb6194c1a6885b27ee03fc3d68411082a11bc244906882fb0ce471a817d08010f2620e804b09d602ac3658464854300c402888d503a21f1c3e49379261e29cc521875b069a216c3e1884f10ce0a845ae8255060e046c07c83b0854301dc34a862f25260a8434c90d30e4603e420b87a885434334886872301f2157408e417d82c21cfc39a8589080a0b2416682a9019e2b640b1814507520edc1e18319062e05f471f80b501be036c7cc8f8f1f123e3424b8b8901f207441e4417d862e0c641e183b707820ea439a873f02c216240b18145080a033c15482cd1c7e384c01682a121e63e3c86290db01f2391c46a81c70c261f1c0c985bb01fa05f2723d0f10c32188c877847f0e0613f41168e4485431cfc39a85891c2605145c482a09c271cb439c802b084a390c0dd8621014e49ac05442a18e6a1cfc2c4873d0e72))) (q (ReplayFast.packedGroup 6 0x7240c985e90b122b6430686230f6208ec11786910cfa101423782a9082206a4041817703e203ec0448e17014220340a79097212242249e681d104e64eba0f8c0db0c4607c4836906120e241748358703036f1a640db41f180ea03e40f8845102aa43c488990d90d3224520f8c03101b6188c0288e450aba391c3e382a10f52073c86a417787c605dc06e81f121d2105c86e90fb006203e40aa834c83e303ec70b80a1029e427a0bbd0f901424272086c5bd094d028607c81471c2d024e19c80090142024a07fc66b0439028604383390e7e1cd4004840106160e9c18c850914da0c5c1e183b707820ea4122873d05f60dd41f1858915b21834310822f0d2219f43d8840508de0334154841d0382064c0d480a1219e416c86290c72186055415040a18142420c83c814f0d2d02860a380310d2e393a043c3390e7e1cd400484010632142453683c3076e0f04122873d0e5a1ce404380951ec23e2407181c103923dcc0c985e90f1615ac7d785890792052c56c860d045e1ec43da409580ea091439e87350e7e0ea41e083b7061602540e481c501a603c407181931ebe3d947b18f6b00a606ac04482ab2646266c27e8ad91edd02561d381670ae6162456c860d0c46188411d86910cfa1ec435c840508de0334154801d082210740e08d7b032606a404a810d01f6385c04480ff101a13049e680ab014209c40a58f771f0e3e0434c8252821b3e3c7cc8f951f363e747cb8f710abe11e434c8d4281ff03ec70b8089101a203c9e6810d0142052c7bb8f871f023e0c27e8699095102867f78fb91f923f9434c8e00812b3e447e78f7901f6052c70b408780121cf439a872d0e721cfc19c8083010e059c04a840107820edc1858929074e162456c860d0c461884120823b0d221a1c346867d0f621ae43c5829d08de1b3c20e84ee812b0ce400480939c660722044c1ab01f605da043c2450112021c0e481c50196033406980f101de064c1ff83a907820f0c18c83171f463eb47d284c5099209d41558fab1f52387c20f93cd00561f64016808c810f09140434089810e07240e280cd01a603bc0c983ff07520f041e18fa31f4a09d415580931c4e387a043c73d0e6a1cfc20083c1076e0f0c7d189290b122b643068623048208ec7d887b11f5a3e947cf82b71f560364381803d807237fa004c73d0e6a1cfc19c816302c2162471a8ad917122064050808303e21ec407f80091f563dcc7d18fb1006e0adc34c803d080a0b341618fa11f4a074406b8275123e024201ec4c1098a131c7d682331f5100260a2816302c21cfc39a85891c6a0ce456c8b890142020c0f8873d10321ec407f800905f615cc0d580fb02561fdc5c792ff0dc600f400280371eee3e1c7c082b70d320a6c0448250807b06ac07d812b0fee3734041881906722b641ba8087068a3e047e289b71c3602541d4824d07fe0b3401e4345835603ec09587f714e63734a3583390536386c0ca83a9011e02541ff80b901ae0b341618fc31f7a09dc12683490952106444b429b835603ec09587f728d62e3c0398f771f0e0adc34c85010952387400980d704aa3de41d48dc4810f206426080871f0213142638f831efe08ce311817d890e14ba043c0fb035601cc70d819507520ffc15482cd0586021c7e18fc501ae127470e408782561fdc6e68b8f00e6021c0468e1d04ea12747e64087810e035c7e68fbd09420744128400990323e5c7b88f9d1f1e3e2401b81950012496c7cc40098a021a6415b80d9098a023c3e9937910fa12a4255800900261b640b9825481ff1cf439a873f02c20ce42c48ad91c6a20645c480a1010607c43d88163028a00bc06a829b068a05f407f841b0466131421a805a846700bc87b906b221a065423f890904ee08ca21ac7d1114e1f246e680d5005e023c0c98195038e41bc838861908fe13f428a441b81aa00bc878906121da11fc0ca84c5083503fe06a802f0e7a0ce456c87b101fe43c487990ed08fe13f438184c500ba507428b40ff8a0a035419c8ad905f60dd41f180ff059a10d207fc27505560354017853320e203fc82f453381aa00bc0ca83fb1c8910d62828b8915b20ffc1d48e2f1c1105f619c8e3501420a6c1a2873f0e6a05842c48b89010607c420280d5005e1cf419c8ad910321ec40b0814505f60dd41f182a9059a0b0c0be906321ba10d4874417d828a14cc24b819302fa41ac87682a121c1157687990710542439a299d06d21de438c0ca82a082fb03540178145032605f41c6cb610fad05f606a802f011e0234263827521d643bc243817c868b1cf439a873f02c2162456c88191712020c0f887b1028a0d140b0873f0e6a16245c490cf15b2434c39e8819010607c43d890cd01aa00bc2e784c50fa2101445382c3144e431a14dc0a101aa00bc39a873f02c2162471a881906722e2456c814505360e3429984c509f2101415482c300b61f243e787d11b9a1eec453808f0326071c30c851508fe38348a4453385360354017873d15b220645c4808303e21ec48b2916108fe01743e787d10f76229c202913b056e03541618e1122890e3619c81450e7e1cd40b085891c6a028414d873d15b220645c4808303e21ec41a2c34507190fee9dc808c871b2b6424b915f227a459c2028699059a0b0c89683fb228d0d160dd861283e318340f8840107b2071a14dc573005e) (q (ReplayFast.packedGroup 6 0x11ba495c1dd12553ba615c833d10910fee06a83fb00b53b9e0a9805a9dc704049c14ee18d7e18ec25886b09d3317a41ef8e98882b00c420a4edf8096029a76ecf85029a41ba76dc07501f606ac5504845a5d621141704e3b808e38ea76bc5eb0add3b5629d85609da7209410448718ba2062a1dcc3b910e13b3e19c870c9d9306946744ec79722117a74ec2ad1d393a360d88e8c9d8b17842794ec380ee07443d64ebb8ece0dca75cc19f03153ad601b8195023920263f688089d671cec2b74e8f8ede3a3c2414eaf8d921a4a048c27901212e6e30288d90ffd14665cd85189d5707341044ea9849a48e2752d2c307b2062a001c0db055a236c70e87c70006016a751c1d1122d3a860f6832d133e1922521c2b314853a760d8945a908b20744224e9b84f2286a74cc6c70f153a5e3dd82e09d2b3f8c2638f6a9d2719cc2314e918ede1ef448c4e618e923982747c88f12453a3615c945a9d1717ac52c4e89805e4c921c6c38d011d3a1e25986b09cb3073472c4533835614ca742c1ed0c913a0636286bb097139fe31486429cfb1e8c28b4e7b8d961e2a73cc8b11ceb04542b34e73a7ce1f1c10388da9ce31d841ce87709b7b270c6de4e6fa7e20b92735c883088539a63b087709ccf083c97481309cc70f543c54e6187ba493272fc5e30f15396e08a822710aa22c449748b78f6a089a2bbc759116e15da72cc2ad122d39561888e5187ae0f32727c1cd05761d4a724c5150e0b1c144524e47808603840374e4589f2130c253844327922252721ca6514be0e1452d4e3f819a1bf271ac4db1c5f107c25b4e2d81f206540bc4e2b814e02ac713c3d9249938962de817e9c3f06ac07d81309c37014c0d989de9c2f154c21687409c27174494a4e118566083a706c1b10261252e4a586e49c1323dc4634801900206620cec08b033938162a48dff8ece1d026f4c54d08c137163b0839b0ee131b621e891f8c56190a38dc7670b111c6638c871b123d30761ca8df6981f10ec3214b89887a2d525b0c4b309e92d763148643099628fe45088e494670f7c36680a5054506760ce92b10ac927b68c4919d0d3246924e7c62b0c8a270e60e88e6843f087c02f49478bce251a4d0c08100fe0c8403d8023002e1afc4d049b7888221fe43f89b3916215824d3c6c30f15268e2f784f28d731adc35c86bb0df5251e3628946934313d4279851d08c5267e4718852933b0bf4087832893130bf419449518bca29624a5c8d713bd251e040807b0a4613ca49dc62b0c8924d625085be8dc7020403e85df0dc524c64988947126a046449d49478222043c4c449319262251c08a895092931d74959492f8a7216442b149298c560934492c4a10d45247e2b1891586521ed642b88b28dc7152c2ec407180e2007c09d814302c21ea436cc9e90f36295a2ffc3a50f51144e36382a2869f23dc435411791c6190a038c91f019e0ffc08b87b50dc6007c0a180cb010201c41a7838b038d01c628985e500e1144e06581c6822f007c0a18897022e0d3a1f7d0ab032a411a1a7c7a1139d045e00f814314b21ed4371813b028a033c03d807f004201f41ff80711292268c4cf816f134e0fac8ab907b226e407c2d28117134249ec7d380d500ba1f1c987867f0f7e08748934071803e04ec0a283ef00e20f941f889ec80e3048448a816f0ea20c0c040807b00e201fc03e8513076241ec89b901f10d221b401b885d11921e841a789c9125e49ec159853b0b4a3e9c2e089ed01aa017427f85ff259d0fbe48a801f0276051403f807d02de44fc8ab927b0a120ad41f780cf010201ec010807d0d2e420c8b090231f5e0cf401b805101aa016c89787c7043a1b64335916a8f871f0c492491f8f42267a48ac7a1129d225e040807d0aa21762417c02f00ba4ee443b47b58f6a203e3d0880d8f2a27b23dac01f0276050c28481bb0f5227a43d38a328dc7007c09d86e3129606ec4d687a713651b8e371880d0f6a26fa406c7a113591ed600f83a502751b8e00f81430dc626fc3d4c75f0ee11b8e4d6899d06fe26b44ce80cf07fe01ec03e89c307da452c81e819521411a5e852914f032a41020f2c04b0155078e0f181e50e8118c603b82ab13bd173e61e83df0151157620e8ee68a6703ec70e449d89724bbc2f08d58886b0ae40da935883df07340f7441b829e04ba20cc61b0c11105e38a85308793011403743c38f2a1e8469343b7868a0edc3cb879b1a5d0ede6f487a51a650d363ca8ade869336b43cd8cec868b1e743ca87a11a610a862a8882e853717a452c42338c56191a04ac81901a201f49464087898a130c800400980120e9c70281c107ba08ec19a4009838207242f4875f08021dc41ec8c97010e1cf400483c312520904348868d0cfa316c56c86b90352020c14d809504660a8204ac3c3048a02547d78f8902963dca150cc6d0f4a30ca14dca9b0f362a3a043cc9708021ddc0e083d9251a0604043423388a208cc0a3815522261a6487842338466053c830869920e108ce84b8699218107c6803814f1fe105de35c86bf096d021e3af81c90ee214240e085e902ee189c2be808682ef07243af8623091a16242a980a18cfa11ba049c0f101c64012043c75f0e861d042148691250500262b9837506720f8c39f82fb0e6a1cf4004840107520f041db830b07860c641d3850914da021c0498e330382) (ReplayFast.packedGroup 6 0x1fee06c8ca8882f03cc20b47918586519a213c1b1084d171e29f85c68e0f0ad448844ad8a0212b2365c1b512151b0e0178908852f178c14b46a989f23bb2353c5e71341187616780fe8b9f039c2e742a18bc60a820b8c0e302e105a60778168899b035443b43b980ea1dcc3ba807926810a461858f1a85131af449341d985920ee205fc2c7106102f64c1807500f201cc03b8977017a1aec36086bd12ea28e40f6827f10721ebc4f789bd03b202fc81890210d4e0f1482a8289208902fe0ec80bd0d7625dc35e8a3913061fec039807900ee1b044ba81ed04fe20e43d789ef137a4ab434a84c100ea0a4489d9171017e01242f880af0b860614510429183b202f435d89770d7a28e44c1807300f201dc360897503da09fc41c87af13de26f403a86a704ca06648c29119078a45e4144c78f14a5076605e86bb12ee1af451c89830ff601cc03c80770d8225d40f6827f107e22842668839255a1a5403a86a903b2406c14485f10ba2170c51042898a0a01cc03b8965206a187447841d9817a1aa435d89770d7a28e44c1807300f201dc360897503da09fc41c87af13de26f495686950f0e01d405f85f10b8628842e8911703b206660248200817f01e403987fb00ee25d413f883f1142133428288390f5e27bc4de8815255a01d44b288f1017e263c510861d0b8502fe03a80730332255a05ec97713061fec260807500f201cc03b870712da0a444fd90532062408436180bd0d9e27d443589ef137a0f14822879114a502f6039807700f240c43fd80b1017e02f413886cb051228e481b87d505ca23e442588a1114e133c266843b0a36186c82846c38e0e0a444fd89610d861b1c03a807300f2408403b903120a6260c014801d04d237b410082cb208a409c82a8793147a07b44bd4291930625dc383897101c625b414887fb09821e1403a807903ca02b44c386cf13ea21ac46389ef137a0a5c51085c50e2614dc2b78a0e930f1fec3c387850d861304056807500f201dc4c3819f2275261e26080ab003609a413682c9098202b4055804913e207944c3856f0e7e067c1e649f180ea01e40cf9118930f01e403980770cf21dec317898708ce1a8a14bc1850bad0a463fd80b1017e02f403c807300ee09c436586c7052e0a4451c91d723821f5447c82e51142212c26784cd114e10ec28d861b23a925c64c189770e0e038c3fd84c112e202ac00e84b8931f1e1c3c281850baa1cfc94649878d1e261c4f884391415261e0f6898692e325b43fd807900e61b2c3638a390faa23e445084cd0a0a2594518807900e61b1c3658a390faa23e445084cd0c3a263a4b6c7fb0f0a01e40398077148a25c43618a3703da09fc41c883f255a228426784cd085e11042828a0d12ca23c42b785490a9625b24f7c07500ee0ed24b2c7850c4d1c1e4bb89830ff61e1403a807900e601dc2f88707148a25c43618a3703da09fc41c883f255a22842e184cf143a10bc2208ad114191c1e4c1897713f61c1c3fd85f1131e01e403b80732062038c03b807900e640c403a913b0ff613040cf80ac8e0f260c4bb89ef0ff617c44c78707019a09a401489618cf24d5a383c9830ff625dc2f8898f13f627bc4b0870691f70b2c068470780e601e436180770cf21c1c3bd90550c5e1b6c35188fb108225924b0c6c30be21fec26087870f0a02b4055801b04da09a4164819f079a1cfc2ec807500f201dc33c868d0ef618bc35188fb11f2210446489610b861e8451149fb93061fec26089f9884a12e24fbc0e3015527d603c807711ee1a8c31789f38ce61dea4f7ca530f36278a4c7c78500ea01e403986cb0d8e28e43ea88f91142232426785c3085e11045108ad1141d25c652286c712e1261e220896692c301cc03b896112c627524bbc7970f4a27aa4b6c079142a314450e496580e601dc4bd8a3d12c707b413f48f18ff61e1403c807300ee28bc36086bd12da28b40f6827f107220fc95688a1099e10bc2208a090ade01d403c85370a96171450c47fb8ff61b0c36489fd0f2e280a3fdc7fb13f21b1451c879714791fee039807711e2258c4b286c50d7e29144ba87d503da1fec47d496592c601cc03b89fd12ca1aec0f689fb04fe29043ea49638d8e1b344fe48f1931e23c44b186cd13de1a443ce89fe91e3263c039807703da09fc41c88f10faa261c314877b0f3a25dc33d89ef0d7e27ca4c3c07700e607b413f883b930e20ea4bbca470d7e27fa4b1c98f12c61a443ce897693230c441b5492f822a24ba4c7c98f0f2e25ec3668a02931f01d403c807300ee07b413f883b1072238495688f10c8a19243ea871d087a17144c786bf141a2e4450e498f93ee2e444fa498b885e35ea4c1c9831e3e264a4c3c8e10c89260e361898f0d7626443ea88f511c218ac36289830c8623e4464878500ea01e42178441130e262c2b74f1f8f2e265a4c5c5370a9617144c54f1b87aa0f2a78bc55f023d29360718a4c9e2b092c237417782ee1aca788c0e701593c3e16586af0ded38460e88e109e1b0e241c28a769e1311041194f058b1e14e42bc43ef87de455a780c11914f616945444eff8bca15aa77ec7590e9e1d546f14ef982ae3dc2554cef9177e0e1c5544ef9870a0e2453d43fb805e0fea77bc1cd05720822273c0e109cd3bce2a585d49de3036427e890c9ddf18e40154eed8826130c2534eeb8cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213269cc441087a34e2842c99f046541fe7128232a0ef1a3436747c58f8a2372839c99b11a618120c0c3d9004a0602838c3d9192d41ae21e887ea0d307a419a50638d8a3262830c1ed04fe2304196505f83da09fc82a893aa0bb07b4742827f20ab21044735053895e405a827c1ed139d3e962b28e25123d132e25084ca9f2f07b47cb401591b200522b0c4a108823b542b088af02ce23dc7d2928ca08b4ab446e503f849611d281ece250c9140e600d89f6941b1a3450650378eb214e443f50358b5a351a816c5530e8140ae24d842f09d9409e95685c0a03f22b476a500d93ee012c0d44c97a51a325c1e64803822a200a7f4c53b0b8127de4fb81a89d7704dc75d4d898a764902630c385184d168e2d18ae8979316842d285a915892eae5e4837f1755168e2d185a71ac531266cc85ab1a9130b6630859f18812f9e6168ce497bb36dc29d8d96931f263c5f08bfb0b3e2fa24c7cbdd131e16ac5eb4bdd97ba16945f34c2d8b5633025d2cc490b4a30fa554caa917c22b2c1c18ccc95d32ba4565859f15b929d654c8a7514f20dfc544459597d22f0c1bf8ba48b2730b47f4458b9b12162c2ca85929b133624806901e9b1336246cb85991a7d40362c785a51a993fbe03e80211f992a667f78a992019407e6b1858d1b5d164e6c685931a8d40763a587510e9a31aa80cc3cd079e01fc80b418183023f3280bc317063200aa809c07d00f606a2449c079112540463a8874f18512a661c2837707062a62806d00d186d403e0d480e3039140361bc8abc9fdf0dec1c38385151d3fae97784f49fd331841bb8d14934f1d144d34fe7883e12e27f1c5370add30b61bd838518593f463a286c91c4d3cb629f8f2c92571d8418883d907960f3449581811fa13f66363881a9fa70bbc1234ad18bbe2b427e8c37313220e7409e4dd78c5e375a7e6d28d079a0b241344fcb8e7a0f2a7e3d2490edd2cfe3d38b3e9f2b337c0458b7c8c733e541194213842618e40f34fc58bbe152c026856e9f8710141e54fc18a7626ca7dec539136710f463689b311c93eee1c18a709f731e7c3d08d0c9c4f1ddc7134fb79ae21e646b14fb59eaa17a43134fb19bbe1e6c68e4b55809a118a517c44116a9133e0ca84ce925f28bc7d884d3125d3ec63468eed0bce189a517ca2f27f53eae07180a69f5304445454fa584921eda48ac9150acd3e8e08c8f4f04653e863d08cde9e973d2c4724f9f8f0a3dda7cec62f1f330bf43ad87bc9f2f0bf41934f95933e0cb2530c11514c13e4604d81a8945f27e42f0892f8d1a28ba401c915125d056e459880302b532be17b8cae9ea33d445ea4f8f85fa0ddc0f68326947f133c51f86469f1b141436887169f1701240574f898ed63c7a4e1c37b13863c227c3cb050f362bfa7bfc5dd19313de63b58e28980b30143cd8bce9eef14a43134f6f90aa20540cb4f6b8f2a4dba7b2c08b099d3d8e395878a9ec31e546d349f18f3e27c27afc85706553d6e220891e9eb3377c3cc8dca9eab3d04654c7a119513d3e47288e710ae22c47a7832a9ea31b6c5e64f4f8e4215927a5c8b10acd3d263a78cfc9e8f1a3478f4f438882190a773c42d0c7d2856773879f14293d065a6879b164926c64d884ca9e7f33743cd8d869e770b4438b4f338f4e1e644f5481b8eee206a797c2f30e2d3cb62fd85be9e5317ac22c856e9e4f4b0c0d44f259e2e2832517ca2f1dd93c86790879b0f2a3422790cd0b0f4237226d4cf210f2e1e546d44f219b561e746d64f1f93fe1e6c4fe49ff99de1e846d649f593fe27d2689cd130f4a1e843d38dd09a273c7c3cf879d1a253c7e69787a31a293c6e2f38a2e9c5338a43cd93a09e2f1a34776ceed1e0b1e7c3d087951a2d3bb6776879b0f4e3752776cd330f323452773cd2b0f4e373a75aceb51d871e844c14eb598161e6c5e949a19d6a1e7c4d04eb597f61e9c5e94e49804e4bba694c7a11a51148629080d09c8b179c64c4e2b8aca389645888e49c0b0b2c137802925dd35862d085a51ac137ee080818a9ba7246c42782d706521c842b14d318232045453345958b2a16ac69e4cb38aaa1d022b0c53b0e264abc2b04ca98f2a2c9a622c0df188931463a183b6988f1e6c3d08cbe83c30ed40f0830697fb2ff4677879719d52ff63cd87a51b552fe65fc879b0f4e36625fccce50f3233ba352c62f0db61a925dcc8fd11ea1a8a506cbb90f4a1e9c5064bb997721e643cb8d12977334c43d18d1696c32ff43cd8bc896bb22b42b24b41887a4a7a523c7a50f4e2fe2520cbc90f462f42432ca410f362192520cbb91a5128f628e8626946f0dd43b84a3186ea311a517c5230c4d28b651687970f4a2f52516cc090f362f42511c7950f3a3022510cc0b0f2e301a50ec119032d2866659879b190528563d08d10941b374c3cd8d129417167c2d08b2a9407167c2d08d6693ff1e9c67789fd8f2a33b24fdc7951a3d07760ee82c704dd162e2cf85a10b16354a4facd970f2a36624f8c795168126863ca8bfc931f167c2d08be0930f2f4c4c1c79517a925ee06e8e4892e31ddc7154223835a088a042c1ad010925b601f8f1692cb104c722492788762d72488c0df1bf510d602a8434883313ec20c41f3836207ca485c74f1e0924260188ee691e303e475a40918072024243bc0551d8520fe0d78e24907317845b048318e8e38120f7c03303dd) (ReplayFast.packedGroup 6 0x2b2630084f294d331843b5837b0b2926de4db85a50b5229a24dbcb7f0b6229aa432c8650b4a163c6a748659a8616646c54181998216646704095876e02540c0879b0f2e2de20c0cb9d0f4a2df204acf25012a06042f48dc106e1060679283d90bd21ddc64c818110ca1cfc2b784e31385219679283d90bd21ddc4db8c9883033c942f48b57216d02560c0809510ca1ea41ba8a2d209e0bec78a4095812a1a445644181812a06045f68cd51591354657c85a71ae12b2679281bb17fa3544564858d15c61e6c5574ac995921e5c5664d518b4e16446a887971aa935be6c68add0b36351a565cacb0b1a2b825f6cf250a3a2fb466ad0a3076d2fb61858f250bd20f6464b81851387185c3134095812a3c942f48bdb13852d5e39f8f29030a2fb24e1cb570ed602543a383d91ade422c66a89c30f2a1e847148f2116fa337c9fd81ed0942460c483903902ce1d1c792908b19be17a467e853f0ae249042179044a0a730cc55c812519ed270e5ab876b13863ad281cc9511e493f063158c0e9f3f2f541c48a8a9a531e746944a758ed629d41c4838117451a8e12486a296af025479285e916ae2f6e39f856a976306142ec4b57812a3c944a880950e8e3c946b7908b19aa1ddc2f483d90f16270c7e08e291d6a18ac5ed8eff0ae22ec429b842f02ce191c46e92ad1e422d5c2e085f11f3d3f063468d6e9e1309e41fd4d6f9ade0eda66acf2507b2152c0c28fcd005233526b7c0951e4a17a46b7873f0ade370633e855c9adf3714792809512a23c9404a83d90bd21ddc64c86cf136f41c44db81850c2d2d5e7908b571ae2361c21d8cf1a08a49025abcf210f362d5a66ac5e918df12e42ec4bdb97b607b486b4bef8f36302a351c49b0d452fb639f86e320a617625edcbd303da2dea5d8cf250bd20f6481c49b78bd226da5c2cb8503da2f8a5b8c41d08e10df654c837c96d718ac34e437d94ea2f4c1be8bb096af33ec66e8d33199a17ec82f49c387b20c2c19a823b066106061ec8f250e8e17a43bb878b0d9e0c2c1ec833503023fbc79285e9212a07dc85e90a0936f15c427186268ac3246c3b74095812a1dac714856106220c2c39682fb012a18ac5f787a1068a422c5b589b7138614ec5f68b57184a07b478449c396e230ac66a81ed138526de5e38ba3178214ec3a889b696d71cb48458b6a8ac302543b58e29012a1e8404a85610f2a2df22b0cbdb012a2fbc63790d31e4a1dac1ec8eb50ac207b48704c6f8f421d2484583d918de15863b587951e42158466f4c6f87b20614483832f072641c25f7cf8901292fb6315908e97bf0bf48274bdb868a02525ccc7a10f3a2de21a4c53b0a7233c2150c79d0f4233aa04ac09505420d245ed47b58882430a1a4c72d21160c441858b6b06923ad43da8f2121ba07b47e084411e7d1ed65cc8d831b8231bc69584410f692f6e04a83b705433c941ec85e90eee3264150907696d71cfc79285e907b206142ec892b897200744fb42a18e5a422c49588651e4a0a84396908b06161cd417d869117fa28b45f7853b16d524ae495872d211621923dacf8f0f6a3b52495c72d1e4a422c188830b0e6a0bec4958bed17b614ec3488bdf16d735bc5b590d50f362e726b7c53b03da3f0421e90d5199735bc3cd8cca97b72f6c8688bef97de43245b54bef83da2fbc21e8a371c112fbe6ae879b19892f6e8688bda97db0f642f4877719321cfc0c285d909be06a25efc53b0c562fb45f78bdf175e1d748354bed8f4a26cc5df4bdb8c562fb45d48bdb0a721d7496e8c6c92571cb48458bfc812b025482a42a18c1a0a8204ac92b1e2a025486ecb7b21af1e6c5cf4095812a0edc79286c521161ddc73090dd1d6a07b486b50e39ae241fe3cd8ccc9f8341fc76a439b87361ea25b5cb711f822daa78ac7770d2219f478a50a387421ea278ac75f0e863c52495c92b20ab41541ec8f1f21463c8471485611e7d40e681c8fcca1470f640c28fcd00360f6479285e9030a27da82fc43b2145415679283d90bd21ddc83b8c98925724ac71483d91e4a1ddc87183b70d8a398486990dd01063c848428eb50f362dec67d81ed0bf641540b385c1118a238449d5055a51a092482f4281a0aa0a02869d0d31e4943963aa875718a9438e7928777173e0edc3628e61181607b486990e1a1ba422c86bc19f21ad4376362852321b7180493c50d787b2241c75f50d387b20614866c3cd251a06f440c492b8eee0f6479285e920c62194495877707b23c942f49063219a14ec86990d521ae1e6c4d98ccaa1af26cc6b750d58f4a1e5c4d98ccea1a716ec868c5e90c2e28f2866c77707b23c942f4906317f924ae866892b07fa4312866cf2507b217a43bb90b720c6431c864c79b0f4a371a863cd0b1a0f1e5c68350c587b23fbc16d8f24a18710f469d50858a7614fc6c645258a4a0342777c5ed0ad5382684283268b871a7470485c28c6f1d8c3a086371ddd423e3a8908e812b025485b50bda47642e6225856e9f231c842e0409587b206142a885e3079a3f342ec83fd005212e47c88094a16f0f640c28c96a15b34cc1c18af8a15334241bb8c5ca14708cc25088dd255a170a850c1f703fa00aa84ec76707324b0284dc6c509ed3c262208f092133389476a509583fa0cd2847c2fd06f63a42834c8df20d224ea845c6c51c4d421e24d87b6a08b41141195027a04e)) (q (ReplayFast.packedGroup 6 0x5926c9cbf10e861d1c6c68b3782322cda5c0c7431dd9263e3a487430e8e263c3a28b8103da280e6ce8a031b9535862d28d929abf0e646b04d419abe280c6a04d938b56364a8f4c04716bd47963a2874716bd477e3a187491512169c5f051d98e861d1c3a48be915ba043c59951d79666045458149318f021e0c3a38749202624c28e9c39900d947363cd8db48b8712842e1427b8e8e0f7c13d49cf85fa273a215c42b0b9a4bba8e4c74706de422c418813c992b006c64a50f3a1e600aa14bc4b3052d34862a88c6e990f2dd4690824d190d470e02880db0556266a8bcd17927cd47063a387750bbe1e2a8dec5dd0bd2062a8dcc7850f120a8a070c04301c11f1625087c4a36f0fc418183ae926b14fc49a50d38c6a434a003c00701ba017c3e888a70f9e1eec27e870312221e9c28d4b4f84f2035c9b68847169d15be2f6856e9b7f0e4c6df40638a46018a8d9c6ed0a7946c603f82cb28b146b63ca8abe9fdf1ccc7f74c319a4e321c1f88c30a353035402f5197859609ba8cac5eb0ae1464e3908578947703c43134995947625e40f68994a323008c230408d805e02328c7c79d15ed462e07d812aa30b16ec0c5518183be49fc123517b80b645e69f882e0890f121c9f55175805e01721d8c303076145ce03b80752035141e0e782730a0d11167fd8ff5088a3fe28b8c88b0fb545be1ef86c11a9d45ae5d6828703cd459e07481c8a2cb109423a51638a061baa8afce47048d45762598668931304644c4480385fa0dec4014569809a15a4100515b89f2145a8acc04d0401454e1868330a29b0f5419a4f778bca3dda216c73b0bb210b425c514b8e7e1cd42c451478c0a05e497f88cea28b48ec2b751438f1215aa85ec04d21793eb606d80df1f5944f603e94588977037c25d513b80a2508289bc6630ab9212e06f82e50a2e229c425513386821efa898c1b30aea42da896c07f058e0342895c10110e1194e0188652a247039c26b80a9003a12da779c5df1de544861a39200a23f036c02f46578f9a0172103c2070cad446e35784b8a2331a5437b511785fe1ef20aec0dd02b9439617d87bc8fc70f5c3f147ef8fde097c7e547ef8d821fba51ec5e7147924461588910a1a71aec8694c97814a325a5d8c3dd066d178e2f18bb09c0b1abc70249db8d92276a048c0d7012120e635f8838882f123420b4f018bba439276ec3d51db939ce02a8e7288170b1420544f182223c02277c4f10f0a13ba88ac33d1ded444e23d803500b9443e41487cd00b600143a9453380ea14ca885c119044d44261ed878aa20f0c3c1984d958a7604442b192b1257d350e162946698671e84619486590ca18346a1406d80da358609b81649a8735846a185ab1b2944160a490a51faa051c87f510180f6020427a50fd80fa02042ec50f39a7e40d2876d0ed18720dec5ea4ba9975243cc5e350f982660dba87bc215080543d609b88610e7e2a12879c37b18552ea61c2837f175143be3998735021525067cf8795128227a41c1899497cf31dc69983771815038607080aa97571e547cf4a998f2a1e841bd8c3894eb164c5d545a1931e2f9c1bb85a086fb0df454c8a74a1db0dfc1c28bb294d329a42ca4acb9a4e18bc696426195961e5413050eb8a761592616d0eb1e3d2a361f58a8c8b4316846164c3b987634ca816c31120bd3bf63b3902c97db3bf45f650eb999a163467d50e98dde1aca873c1a121c906060c0858f0b4a330a872c60d1ab143863ca87a1157d435e3bb83d9159143562a6856ea1a71bb43594cb38ec632ca85ec081217909ae15f826a9bff15446ff43f387e6175a868c2bf058a1aca3fdc03b0ff543160eb826c9dbb0c2c19841499dba054c0a48f9aa187040409d50bd883e00aa85bc0f702552e560728b94a15b0b241375077a8960302637c42b096d2e9609e836e8b432e942d585a098830b4437e4c3fa0ee2e7a61dccbf07ca31da0c1c5e30ab2060c63745a1987630fc2d08c409adf1d9469f874095d335bc57450a3991e0934696509599da0fac64f508b86de04143a050779bce093465f50358ece32ca7a8c6b70dde099a186c30d061e00aa69fc3131a7d2e5671f871697032e045ca859f171534fe18a802a958b4ae406045af958a2b0c2d78d3e958b16a42d08ac4800701540014ae9991a0fc461b45a38b462ba481a8d96979f3d445e745558ece155418a87409e5317b478ad23b0ad531267948f15189141c6430906b8aa611ba82fc7672581415605289a2a08b04dc1b44fef8e7e0daa7cfcfef1f3e42b46054fef957e34cc1c38bd49f3f0e147cf4c1387d60fb46094c2d985a31325f3cbe7199a33b42cf8d1497cf2f9c2d285a1198d3ca66b88dad0b3e375278ac5a50b4235926e0c3e5154d36ce63e83f1184d35be1f683eb183d354e68485f51a29353e2f48c9899ab1b043b9878a99831d2c8724c978bde10da042c1d101092fb63a68db296af1b041ef8773159317a43c542db87b20cc2130c2db04c2169c2c68ae285b7363c56f859b1a9109866aa85911599025679285e907b202541888fef16ae2fb436285231592067c9468fcd04c20b6a630cccf0b3233f25f6c0951b8a0eda5cecb9d0f4a1e6c57b4b9d95761e5c55f4b5786220f640c2928d1f9a09848624acb9ade2b2c2d385911aa5025679285e907b20254362852321161cb48698c97033e) (q (ReplayFast.packedGroup 6 0x3ea48028cb9026e3ea4802865d2016140480181371eb24024809c6230c293d662818f589f5313e427e90031eb3402c32e91649e07123423641d59c4638849f3805b1fea00b40ea803500562a0c8004ea384623d72719c2431ff532de1188ff6996b037402f4c8584e60b9250dc0771d45226e2688fe68783174494941d9855a015448b89df1cb2286c0e581d111ae3fd41388ff90dca07646f6889b0d2a0f047e6421f8002003410f4be39fe207c4a2d4bc98a12058408081411fe606b47ff8e330011240615e84fd08da11bc2b985850ca240248038793036a1ba420c88d312010d76074815f079201bc00c801d0fea09142c290090b02388c7108a4b1ffa11bc33e8f9f0f263ffc1ae928295ab15cc2c28961201214d42818793036a515a2d7c4fd01ba1c0c11693e88113387c9e880888b57122477545a38b4616bc5e485b10b562b5253eca7d17c60e1c1c18cdc97c72f041c48be285771b1c17982ba98cf3ee47ac4c31986232dc1f28c6a985f319c68f83e51969305e60b8c2f07e2321260bc3ed07d6305a60ccc3107da0fac60c4dc18afa160c0ef4a9b951a370455f4a8d951a2a6a61dcae918753bde6768b2502322f4a77acd3115bd3af62c3874095a734fc5424a7d95a629f41c28aaa9d673acc85984c720093ace26484c320051c1606e87051d65393e3fb8b8f0e0d2bee9f38afb1c9d20be06a882e9d67130c8ad4b6996d20a92756c0dd08fe146ca0e805c9d4f4c8428b4e7780964792547c41f08c52a365468a8e9a6334c47d48b04905714ec41585be87e7184c1f980d09cdb297c3cd8a669c63313c65083e519dd329e6538c5707ca33f26fcc3bb25f937c685083328b9313642e48e2e9b5f020403f87e09b1b14e42c78562974f020403f807d079e0f4c3c4873f0bb12e0629d81110ac526e6126808100f601fc03e808b2062406c250816f13711bd603d807f0de92da600b802116d127963d0879d13c92da6179820087e71dd4040807d07e52a66110829c950f1b34927451380f601fc28943d180fe01f418883d094d318542ee85d88d73033c040807f0d71293e03f807d07ae0f3a4edc9e90f4a293a4e4c07f00fa0f545b4494f8052009c18d44f18d8e326222bc5eb08ae3acc4ed43258056061c80c432180fe020419042bb87b607e414f41b9a7721332036c4f100da1d0c3a389c903722b741c18cec837327240a28325129e01b415d83750e4a1cb43a187470e9233b42ca837703712726036811502321d0c51087431702260e0dd8f5483734b0409b8225046206e24a7c06d0e861d1c3a48d8d14d22fc2484c0e9079101b603687a10e92260a0dccdf91c6237e44848e6c80db2a1c1ba837b070a1e740dc868f19f201b461a41b9870a0dec1928a87028a0dd4392872d0e8e06e46708c2713924b0409b89b5059a089411880d11bf239b4069890883730e1454c8931070a04644a78ba70f3a0c9454383750e4a1cb496089b5059a06e4068494f8f021e0c809894e837306e458b8b23087a19e4112855d1d6d2e9e1c2837b150e0dd43a287250e5a1d1c67a8c2f13ae339c96089b502320b3406881b9163d2a1e3a4874317552a0625f85889213242407b8a6d972604b2534ca69022a2b840dd8a8692631e5467e42bb92620aec536832506ea1c943968743046e08ac736836f1d4e2a041a08c5494db0dd4392872d0e861d245f88bc506fe08ac1b78ba6857724c4536814501de055c3a1874902be3d3470c80dd006236bc5f88bc506fe08dc115805b1d7e3b643e48df1103a0aec0f78f5704e2102a6d7c157064a08dc75f4a8186f60e146144a6d8e861d2411b8a6d02a636bc1928bf107122f12536c7430e922a045708385155d24c60ab8243046e08ac53689311e9a3b6470c8ebf02a603749f387c7261e44543c88f2a94db08ac11b824306ea055c396814520be3d3476c8e191d7e03749f387c7261e44545368f2a9b5f090c6fc4a87950e36ba718c0dd01b63c0a705c0f70259074e0e681d3064d37ae75e87151d592a1e3d38cfa94b71c7c193434d8f2a2cd20abc15723ea0d3408a8a5b0f2a055c8fa834d022a296c2d28acd0d1e463a52dc74314432be43cd8abc892b135c0738530869b1d0c3a4834d23be1a3c510434d8e9216942d48a8714f5055e8fa874714b6055c56f87430e8e1e5456e4157869a47d439687830e861d1c0ab814b02aa37ac6d684951c8e381c6f99215033e0d541e690951c1512563c087830e861d240d484950672430a6f5c74723b112563c08783035212541228df31bd608bc11d82411dc637f46fc8e031c160ae45a78ef6892b39dc7038e31048608f41188ef51d62125476550c3874e430c73b52158e861d241d38e06a3b316c43ca8d4894b71a3c3a187471b510d368fa87430e8e0d3490a91d90b6213c40878b290d1e36a2278c7490e863ad21a6d1f50e8e1d243a18a5b069a13c453f434da3ea296c3a38119069a476252dc7470e921d0c5318a6514b61e546985217a5ba190a278c4f1150f1d243a18a890d1e1e7454352158e861d242d4811502222c0a908c1ed1b79482e23e847f1e6948161568752a3ff139433251f99b9a023a8fbc1b1216d364e06e911294d31d0c3a48d928b2b29a42ca8c4d06ee33b28facb810e8606ec7aa87430e8e1d2475a91f182323c7a874c7290efe43a26e5c2410486) (ReplayFast.packedGroup 6 0xd960428fff020a040c0138e231c4214841b28741080a04e41f14365810a0d947ff452b9c42388c0818105049d14860428fff020a040c7118e21049e310220cc05500ea06bc424899b06724c8c20383a9107d0f8e31a847486cb0d942024085883204140818e231c42093c0138b67083214840808ff306ce3fdc0138103020a199c295932307c603d40128e231c4240240429003107e0eac7fc866d0d5a1d042c38474810b3fcc04285d5a5de12e42f085d4810b015434a86af010a3fe2333ce231c422d9c80484ff2006127623a849d1d7914ae20c852102023fcc0d683671fee015403a8105020602dc00f8e231c42266c068852b2012199c27c90030b0a093c8b24667803e199a295c4fb0125148600f85208833007c20c852181a6034220cd00b02023fcc0d683671fee015403a80b70a561bac4cd88d30e0215cc0808ff3035a009c00f85852012401c3c986cb083216ec2de9005200611bc29092948e03009c23a46eb8206040428185012012400c94b91648a57402c1b38ff700aa0404013801f0ca220d43b1876502821c04375850309fa402480286150a5611b2375c6950ca2402c7f981ad00ea02dc4ef88d70dd61e4c804801f01a206fc30a470182023fcc0d683e306ce3fdc02a8103016e009438048358ca2402c0808ff3035a0f8c1b38ff700aa041408180b7004a388c71087410c6a1c063368ff903a20eac38082550d32400c50d81030202009c00f850309fa12e480490050a424a5c236470180ea02dc07a8835171e4c8c9e0817f0a0216ec94990028cdb09bc72882688ccf024c06843678cda040c0828e231c420d9c3a08139004e199c23a466d820a040c0128e231c4208741c7c6670cda1d0207fd035264902de154838f2016009471980ff062a0ce41c7900b1cce38cc05b8e231c4208ac7fd82ab055e3fe47ff86ad06c20d8c1a987411fe23ff40848ff31d460534380903580661ec230ec027004a187433586ab062a40d2528c03314a204a281ad03508e90e3e1c78e329e1f198c10e4e679c66399c805838f85620e3a771c2f70ded399e71982a927b138ce7fb82b91ffe0ab47fd801f0f211276355849c943f11dc30d84fb188a229c46c851509824a5424485bb200211a430248cd98b63d7430d84fb188a1224800911308d21f1c3e888cd114e181448785bb09824a52234c4770c3631140d981af036a3fc47f98fff00fa040473391130fa2229c6e784250f223fec50f84691c65399e0a281591dc63ff2719c0350c3613ec7568bc98dfe1c0c5ad900a943f11d409e865d028a16bc80548a380a2186c27d8c451c4638849ac88db263a228c889890f1b9e05140f884c10102109494a85bb20e615cc23a8a1f0282196c00c85591add287e028861b188a4d64839931d0aea444c7f88145027910d627e8501200a50fc80142bd89fa0af49ac416980aa3fe403b8fff0f8e4c7498788db086a40240b48a1f1ff905a67ff81b11fe206b47f98101179205840b48351027a07240d083cb0c1a4b0a6e7cc450a0a400c75984f90a2935ae16280d0996f198c7fb4c4988fe401a622c0dd1051252e2ae900092232e4c9f4490183e23d72432c0db1053080c7ae47b381b64f9a1fac22f1ff902fe06d8409055e45e41fa827104e63fe41d480be8f6308947fa435d8066197c282855d06ba400434a847b196a1f1c9bc887d1c023fe478790031d661ba627c841309510e3e1158ffa86bb0b3c37b4203996e03a4248823d1fea080c1ae8fff057209141218ffd1ff60cf488a840910524db49428863108e1ec480586e91dd63fe400e8273269a0b840af90071c660e3c7f847b1892208f47fa835d1ffe09147fe911526da211c4148863250a090c7fd8409067a080c48890050f623fc41c790068f6303a4248823d1fea0d747ff82451ffa44549b6884704863fec2048911200a20a4469815f0afe4d3400e8ad4871f3ff47ff812102a206c41b4838f025e15d491a862320110d76248835c8dd303a428cc07f11f50d7607488191ff208f47fa82431ff60acc0e68245040614641048825171e380434a863120161a648018827252615442b98c5b0ca21094805835d1fe221947f983c1122518c61688eeb0046034228cc33901d23fdc7fe83411fe21fd40af801926991196805870309fa037c32882a90ae611a428c8ff100a606c42d68ff7058e199c7fc863111ae1b9437486990f26400c80484650f6116b60d88053068e16b49ac87b326da003c10745ad80160034733451988d62402232c46b049205dc80585730ca201dc15480cd0b0a18342e88ff11fe6014c0d585ad1ff6119429784b9200a1a5438180df1295119632885d11fe616b47fd81ab08ca2e442dd900700ee0aa406684c10a32401429a86750b46051409587f725fe05e40c984968b5b0aa416082c31fee3ffc0e8834710c914660d580530e06037c37085190b5a14ca432c20f25d2387a370c703188905de80580cd09fa140c28090052012400c2358469200e1b8431a90d302ee183429a46e188d227e49498e8b0c1a14d433a8c490dc221946b58dcf0b3e36928adcff106c23ffa861c1cf05661d4a859d4450c29425609d8ff096c70aac1398b63275d40c6993923f06720d841a98ff11ffa053409750198b0a4022534ca690c2d3d6638182e49c67401406f8e32847308e47fe4cb9826e)))) (q (q (ReplayFast.packedGroup 6 0x4e0c7fe424f855a2194042931d26da4fa4127814503e20ce409d43e3883a219428d87030b56402a164c65d2015049e800803508fe2f243829003000f1f4445387c7264e11fc156886518b645942ae85732002287c80485851fe20d647ff8bc9000e049c551841a824f03140d582391fe5001e01a87c7261e1f2423f82ad10ca014416482d11ff2402c03b87bf09fa236c003812710ed0d667f881b117c50b8e3e888a70f8e21f427c855d2002021c01a8705082612ec25486ff2232402a098c47d24be4002095c6330c9d00b61718ffb0256401c07888650e1246c40168ff90f8e4de42028ff7059e04c2016c2031eba03c438480851c4638841f193e900be05140f8802d006a00cc284813d20023fd41ac83510926193425e89510a691016042930f14861efc32883390a123fc41a38fff05a21bdc34a87ca8263197c89682250dee3fe47fa86951c0104ae171812b0a0a024a095cffd1ff61c24803840701a201fc7fc813102563fda098cffd200e101c432870902624c3c3e382030809101e43282a905a20b2c1678fff1ff23fdc19e84090f7e4db498788470f8e0b841398ff5047a10167ae815927d20f8e23e900106cb10742d542e38cba0b8a10bc5310bce14d20ecd2c31fe504c652186510df504b6011865d182904ae32f86fa8173174492d40b7867e0fd2042c131196e080c7ae81310ca204b419c80851fe2009c7118e21068e02dc7ff80b50356048c7f9810702121c347fc8a43261e1f1c1f193e8816f02147f8812d068e3ffc05b81310ca202e455182c305923fec7fc8865143502e6414808503e2085c05c80c5026219440428ff1016e03d401393e908ee11b42b981d90255085e06280851fe203d43e39327025615cc10b8fa92009085e01380f5018a02147f887c7264e04ac2b98f02841f3ffc40c8ff88263009c2378365004e11bc23b80851fe2007c2828c45026240241078f5d03e2085c06281b103563ffc7f987911ff6122480091130fa2229c5e485170982384c7594239806a31143828517200613047094217804e11d4042820f1eba07c4622846f08ee15cc7f880f5122204aa107c027080d04c6622802708de02147f881b309f604c42488f5c8263009c237847708ea15cc0428ff1016e03d4098812b1c3a4a140008656826302140f8412d905204c47fd8865004e085c237865108da021405b81f1025a0766942910f196d04c60ec9005004e085c237846d003e04c40798f311ad650dc0bb41d9804e085c237865108da021405b8c45200e080c7ae8239025a07c423f8ffb0ffa4a140ec92e50f9a3fdc02e8005041d08e6013821708da401c042812d250a07c423f87cd0589085e0428477042e4a143e682031eba08e47fb81d91ff607c4162c86527d1076600f8e231c4204c4160947d1e6210d40ec90048473080c7ae8217250a1f343fe92e508ee02dc12782391ff602e4098423988ee02dc11c805e849f447c11cc0050411085e23b80851fe20b147ff8239016a03140d981ab20123fcc101810702123d7410b8ff7025a093c1b2c48d200904b60428ff101ea15cc0f8812c849f04c47fd80b7004e388c71084750ca2093c106900b105a1c0c45390b2842f02d41668216847302147f880f504710b160428ff101ea06c411cc1290447080c4804131810a3fc402980b701ea009c11182c105860afc7fb8fff1ff206c403b813126b23114802848d08da11bc2b986511c1a4ba47084223803e519a10bc01f01a202147f880f5004e388c71081b3035640247f982030862041c7ae838f08ea11bc2b9847703e229b49f441d989f2402c801866b0c3a3b8a098d33526da04c43058e1082ff0b3c3358105843a11d419c85731c3d040e1a38208810b02dc07a80271c4638840808103020a3fcc03a808503b205fc80582c505a20b2c1678ffb1ffe3fe47fb88650756015410b8b6720121274801883f09fe4b6210bc17f0a56402a0bfc085042e3fec15f82c11ff23fdc0bf8825044619445214223810a085c7fd82c11fee01540ec81011fe601d405b817f0dd64f046229005004e30520bfc1011fe6021410b8ffb05863ffc15f8ff907560b047fb81d103b202dc07a8027171e4bfc12a817f0d2a1a642dd92ef2005085e11c8ff704063d7402881011fe602141668fff058e3fe443280cd01ea009c10b86eb08ea088c09a8ca2847321940ec808502023fcc03a80b7004e0d948048503080a3d7411c8651080f1244237423990ca396450d8ff51ff20b247ff8ee9047110160ec81011fe601d405b81050206009c7118e2106ce0f8e23b928286cf520c89d8651006a252a1b2c02706ca13f480285851e050d96432882903b204047f98075016e009c2c2847508da194423b948283b304047f981050206009c0d790091c4638840ec408582023fcc0828103004e388c7108085035e40240ecc585250211d2042c01f01a2024c1b2900b28ce3fec38184fd01a602147ff83671fee04047f9807503b20f8c80181011fe601d408180b7004e19448b2846f252e11dc2ae848d0922401c8049001200a228c7ae43e386ca402c280801f01a2034c0428fff06ce3fdc02a81011fe601d408180b701ea0f8c09c9297080e40241d481af25b220fa1f1c3652016140424d801f01a2034c0428fff06ce3fdc0808ff3020a02dc07a802708ea194420c8a692011) (q (ReplayFast.packedGroup 6 0x11fc0494007824e1614804900704063d747fd80bf1fee00b4069824f114a04bc80284fb0c36145428d83e3010e1c0c8009003201604c432e8006825f03c4016412d95b23ffa05fc2031eba3fec042812d02760d5c7fe83611ffe0d7c0938767067200b406980cb0b0a401c8048159025e07543e39289017e1ec2096c127005a03347118e21026e16042c381df1e1d049e0168093005a049c0778ffa824f04b480582031eba401c23f8085028604f465c8145005a034c0df93e90fa2229c09383e3200219748b28dce825b401c0b4812d1ff505a6077802c825b080c7ae847f010a04f40a2802d037e16bc093c61b080d00b61018f5d024e07c40b482171fee05cc0938ff103623ffc0d58ff300fa1e34805802d200a1c0c40c8ff9055a21940bb87c70f9e4c3c3dd9133190a3ff411d8ff4824f049c0169005025a05a410b8ff7055a080c7ae8085028604f419c814502ee1f1c98787bf041208347fc80050ca201fc8b282dd01a2400c80082cb086a402a0bbc127005a40141018f5d02d2219409893e9200211dc9f54127805a40141018f5d02d2085c7fb886502ee3ffc40c8ff9024e1944521930f0f8e401c2028c74824f05dc7ff802d200a080c7ae8169042e3fdc43281d9200e07c423f93e90aba049a0ecc1771ffe15cc0169005025a085c7fb816910ca080c7ae8585200e4024202847f0c3623341279003114a14541f1808682ef05cc0d881b5058905ce0169005025a05a410b8ff7055a080c7ae8865010a05dc7fc8173200200d423d813122761f1c006930f04120ce440c8fff067a0d1c7fe85091fe105ce0bb8ff900fe00b4802812d02d2085c7fb82ad04063d744328051083a05cc9ac8079200620640688fff059615743288465043e11dc413417382ee3fe403f802d200a05a40b9846f103203442368fff059611920bbc02d200a04b40b482171fee0ab41018f5d10ca014403b8a1b26b2194498e813120021074237817384063d740b482171fee11dc1274131806a11ec65a402d805a080c7ae8169042e3fdc4328131045a20647fc81730ca2497c800803502ee225498e936d00b6048c3df4177891a05cc328846f082205dc801900b026208b440c8ff90d3204b40428e231c4212b425485bb098214c4297870f0c4640240d78ff31d4a498a0b9c1772006402c2468131045a20647fc8699042e3fdc0e8812d02d20ab40428a43104a20b45c7946b10f6095437283a90dfe14c426084ab0b7605cc0ec413182ee400c03c812d02d2085c7fb82ad10ca04c450d8273041d04c60b482171fee0ab44328177200601e41018f5d025a0d9c3288131200d09ce0968169042e3fdc15682031eba21940288085122e21240028339068e4c941718ff0845b3ffc0d881b51fe240242c2901282ef0adc328848d201605dc7ff8827025a05a443282171fee0ab42b985ad1fe2401c2c0842504063d747118e21250608b488788d315a908b61018f5d010a05140ac813b06a23ff20bbc2031eba05a410b8ff710323fe42468c5b0ca208b45219001261e00d43e3911f08fa401a096c273200a04b40bb900b0a02400c15bc48d18b509ce0b482171fee0ab443282031eba09cc1ac8fff09fa13e415b4177825a402c2809003266e05a410b8ff7055a21941018f5d04e60d647ff881902ee0b1e2468826825b05a410b8ff7055a21941018f5d04e60d647ff812d0f190ade805900305a24cda139c085056e09cc09e42b7810a32e40a182738b0a402427d850304e64012091c339010a0514091909484e700b48054217856e401410b82cd1ffe0b1c7fc82a902d2080c7ae9137200200d423d8272856f123410b82c71ff20b347ff82cf201605a43318c5b2006219416a8699045e08947fe8409088909ce43282031eba08bc112805f1ffa3fd43e7840904e63a5a116c46921a6226a10bc217200a034401186631829085e0b4886504063d743318225020a3fd4804803309f6085c80587030459085e0b482031eba08947fa8663042e0d720b4c2b7200a3fec0b4823704563fd47fb85170f8e4c3c86194371ff1145e1018f5d0066312465a42b79ff605a41018f5d005a1c5480594371ff20adc1158ff703a2090411b87531ffa3fd498780330f8e401c0ac80610262127633e83b688d3124c205c4d10a6105a60b482410ca2102c8028715091a105c92f847318b613d43d48eae886b141423d8eb30e0a104c65a86d30f8e21f4254440b84063d7411b8ff5006608ac7fb81cd04823ff432880850aba50dc8008ff908f601dc1598cb50f8e4c3c88a820922663ffc19c8ff10586050c2c28419086a4022116c22d200d05a6328816905de085e347841882d3085c8028c450f121e141018f5d046e3fd4019822b1fee19442ae943720023fe4152847b05660be42058cb50586402c27e8168842f1c542468216845b11fc30d822d196910d62449001200e11dc1018f5d08d2228a20cc0d1004611ba171c14502750b1680c8ff0825f06cc0da915a820b08ac803847f00a2388c7108ffb05c611d42b985851b823fc40f882c50f8e1f4498e9327114e106410e810506723fcc09780c503623ffc5e48239083744dc8004419988a0b3416382cf1ffe3fe480581b100ee0af2171c41d200200d42129003200e11fc622805f0e0a1c0c80582cf05c5101e30a9008880b02140a281f102b2) (ReplayFast.packedGroup 6 0x12fc48947cb982e30ba3d8c3eb02251d4e0c485d88e471d443a58c568e1f33043ae8c768e1b03c43c6470580ee470a25dc4fd09751c062f490e6812b190404a46fb89861ba2082c6cd02091bde2f590b880c71b1403146eb8ee645ba372c0d522e91b4e01791a88d97057c8b346ad829644c232fc76b0cbd177e2ef88208d3f1aec8d9469980e645ca073c0e723fd19b62f285708cd70c5484546678d763d42185c0531db500f606b803c85b70c2c16d46638eea37fa32fc74b17d917de6a58d5d0bee355a32bcb9b216d193e35888fb0d6d187607186648c172ea48548bf48bab38b440488f08b5f06ac8c5408d84ea02322d6c0d71d3516ae2e892ee8b270b2c35787de8b071794313452b8c52163c295453d8d8e09ea295c4ad2539148618189488a2f12b45a0450f8d9a206a284c7471b45141e22e9226895b045c45744ab8c5219520cec4410a7204440ce437188ba118c0259278825718a417f878917fa04ac1b88dbd03da15ac52c85710a6e10bc32188dd0f7a1d6459c83df17190dc61ba838306e104ae17f87a5021e1e24095822706ea0dc61bc87710ec230e2095c62910a6215c4718643085e0dc46bd8cfd0a6e04aa232cdc702de2d2a222cdc902de2d3221ac43517a2301c1bf8bae886b10d461a838518e510d61bb837b1a5d10c68768be6884f01cc02880d51d11106e6778119164d101e2049178880b0a9c14e83d7232d0fd60b783e5257e1fe41d843e3865e0e7639a8770872b0c0c9fb438f8076110c8b8808e86db07b41b3c8df109e0d8e52d864486c3024c39d915c86bf33b4556835d873a1ea21adc2930fc10d6669c8d45087635ca1abc76b1a250d4e0878115163104ae31487590e45021e31980930d9204ac41c81d700920a3404343519fbe13147ee4039805e00e401d8fb2869f092c2364335819a0702171c0e301590b7e02584bc85bb0f941f88cce85930eac28342c5891a14ba15bc0f90ca5043627f810c8503316c2c085850e8218d42ea427388823e92127c39f0bca08e62b5822d8e7e15342a78df084471a7c1a783ae84431d8c10c92c1208a04dc816873f0e721cb439e92fd08d603446b782c300ca05dc123421f982630a210bca750b262fea107c6bf1d0d0836014826704da0b2c77042098c7a024a101c2810c8907c6362924483bf1dcc64441d98dde03420eac309072a0cca0e5c309072a26d20bbc04502c905ce184839520bd05a61ed81f91b7d0566366829d054e1e241eb8e0509e5054604082de829b135c9fd41498a3a49ba006d105001a052483281551f2505260a7814b1ef504be399873f06d904b63a28e7a82531b1c3668530824f1f4c3e38843099a46a428782e48247046445b8566820b1dd42f081038e92442207fc44f232903161ee833481871fb408e40bf82ce0ed205dc6c104be1ada05bc02b0c7a0994049c4b30d35021e05380cd01ce4a84134408589da00ce27a802d81ce029a007c6cd20a900360a4815102b23be2005c4fb036a236a003ca8d15360fb41f88a9c800b1afc29e4001805a03bc7fd8001055e3ffc1558ff90562402c1568ff70186001c7f8802d01a6032c1018f5d010a388c710866b247e0d4c1ad83631ffa40fc0a6857303aa40c43e34001800e00b406982031eba0004005809309fa00148058ff706b204b2005c0010672002c7fb80c5000e3fc401680d304063d740f88b96801700b4049800584063d7427d84fd2012402c335810480070c2c8a64001810e000400780031fee00141ad802d0126001c7f881b3201206ac7f982031eba388c710810508620e3a002c02d000200143e39379000e3fc40d58ff3001e000c7fb81691ff603343868ff90f62073c5b14001801e000c7fb8001005a034c1018f5d00a203fa000c0071fe200b406980cd04063d7403b8075017600040058ff91fe6016c1e287c7264e2d44094400384063d740018ff5039a00b406980cd001e00cc3e3930f04120ce4006937902d23fec5b18ff90ea6001c7f880b70e1a39cc0d58ff2801b000c7fa81cd00661f1c9878209001e00b406982031eba0144091800d11b500ce0018ff504063d740198007005a034c0f8805a8007001c1018f5d03e2000a006c07700ea00347fc8ff31d9e0822001c1691ff6003c05b8003000a1f1c3e8930f114e00b40038ff1012606cc80481ab1fe6003c06582031eba02147118e21086202fc081900104721c0c1648bc88207013420e802b039649fc3a985830ca20b7205fc02d0126080c6248f5c800b00b404980d304063d7462493e8800705a47fd80071fe200b406982031eba014446d9359264a000c3e3936d000a15cc9f4875308ee2dda05bc0071fe200b406982031eba01dc03a80bb1ff23fcc7678b96801f00b406982031eba01440038ff11ffe06c405b935926da4cd446d87c7017e40040938ff7068e21240818651001e38342b982dc824f001c7f88fff0362080c7ae8051005a034c05b88db0f8e02fc20d40b79ffe001c7f882031eba021403b8079001600347fc9003016e3fd40eb90bd200202fc3e39327261e040c7fb82211ffa053421340bf805a080c7ae8131012502de0038fff005a034c1018f5d016e0d647fb40b79ffe080c7ae80071fe202fc1018f5d0016001c7f881b1005a034c05b8a50817f05341fa40878446001e01680ef200e080c7ae802d000e))) (q (ReplayFast.packedGroup 6 0x165c14c911c81f701cc06b82e10f76386a064c3d710860f7c97b914f22921e243c1877d04e23ebc06d80c9055203ec3ee90230a161f3c3dd82e105031024200915681f70aa48a48faf01b6453c123911d059a45e4204915681930f5c1ef92f722923ebc06d914f04e203241ff829922ae4474157840681934bdc1ff9149229e408c7d7915701ae00bc157840922f501c6044814510860f7c1ed87890c4628ec064828101f604dc0b0815f0f520a0c03891fb23ce47cc8f08fcf036a448c99b860b086240ec15488488507022431180fb02c21ea409b80c910860f6c03891fb105a4782038c0890f12188c07d813707ae01c451d82eb01a103ee06480890f12188c51d81450c32210c2b992771052372c07d4281819202243c486231476051430c88430ae60f5c4af927710524c0407dd1fb23e60a0c87d40c981121e243118a3b02ce25440a28619108615cc1eb828112be49dc07d88292456443440c81af0b5e47543fe87ff25ca2364200833908060b3416891b501921bcc9168e110db6182207dc145108615cc1ed914b10320b2407d9111035e16f427f8697119e234c97f87051f36058c3d4906f11aa38b482f9015059a1a2207dc573028a206416482ab0f0e49dc24d86b710860f7c1ed8271035616bc3fb87ff250a2e3c40e88d90d2e03ec25185330e0a035c7f6905702c60a6490490bf25da2112251c501094648bc129870d02de255207dc5af0fee4bfc0d580fb02f21814280922f0e1a281c4c68119217d18162d787f728d64a140d582ab0a661c1406b8fed20ae139c07384c1244a104c25342c9a3ba43c4141c1af10250a060448623028a1864421857307be0f6c138828122460a3c14c8283035a0b2430288450e0e477440990f0908b461c86c88138b7a13fc5cd85ae8e0f05142b981cf0e0e20cc98e93350f6616bc7cd911102c616f43d490f50c1643fa302d1d5230644340e78e4f0b5d0b262b9813702c2057c3d48605240e3f948ea91830812036c1644605855e06b4466805101b6181490490bf23ba461c20481cf1089181603a85bd09fe41ca141d21b2426473c0d785bd09fe181446888d3266a1c142d78fdb24f6440a140c0890f12188c51d8167028a1864421857304e20a0490d81af0506440c93b85af10521ffc90988d90d2f16f427f86048507411c0a2815f07de0fec7ed428181121e243118a3b02ce0514421857307be0f6c1eb82710506035c40987a921ea0a0448088d502be233448692090d2e16f40ad8b10921b182c2de83fb032a42fa480c2af0b5e14cc3fe84ff0f76482420482e091ab43fc4169110919b3fb47ea882d8b7a182a140c08910261ea406b82af035a0b54311814510860f6c416815f0502233218dc1f503f600aa140c0890c46057c09a816710861e0c3be85870b020c6c39e8429252a28f414048cda40e48ac7f284310c1621262fe842686370f6c1eb87830efa1d048c0831a905b02243d487890c4628ec0a288430ae60f6c93b8829240e4434218860b0a6617f491548298f0e2332409c0d7055e06b404487890c4628ec0a28619108615cc3c3816102c649dc414882d10262124466d337084a4a549498a3d04b21acc378846e909344347f28e8d236920b68888fed1d3a46ea414c2d5225a2a62409c0750b7a13fc839853300a23e6a141c2af028a15cc82b828302c2058c00090151eda16bc06d92850a661f3427f850311aa414482c8151205d0a0e82b87a921ea4104218860b08121e4c2de905920a246c40a89033050640ba0adc84902b62c9a2b1c76726222b4a1a3c0cf080505fe218879515d1056e1f88b0681132544466858507ae0f7c09083d710860f7c46692f707b6056c044857304e2204c0e080d301d2038c07783ef0ac6420c837909f21763e14000817f055e00bc84883471c3e4c9c09345638ac60fac414810f105920a65e38a791b2a2f0a2b1c563105229da0bfc7830efa420c837909f21763e1400081ad00a60abc0178811216a240477884cd21821f5c99a8dc1084a05fa480c4c1099238bc8584811898a2042409c84324b5158e0878111176d0d4e2a48d7a82b7210c1eb83df25ee056c04483db066a070420180e301de158c6478aa7021e0d4a408c4f91219065e0cb8813102221449568f910651158e19a840325ee158c6858abf02de043c841456392a221941a9c3ef081a427a0adc08910860f6c1eb8bf715162ef46ca895117d502261ef83db1f0e0f7c1eb808902434bf40e0408987ae210c1ef92f707b62404736857312a20d4c5888b0d161e20a404483830a76158c090815a92231e5458943538f362c6c58c8f5506a61ea41ba88b681132c34414906f2156420c1f68088920339b459e8b15164e0e0c48089511669240669888b691f73c345dd48d78f4221da45bc8b7256923361ef8789114728ec0e0489b9ede089a43bc87723ae04440878be890ef2b7453281191511210e3c483d710ee0f7c78084bf0c1a0e2c42185510b12189c3b18c5b10f714a41db487790863bb2432c10f1de9214e986829c90930fac1f28b0a90870f7c1eb8a0d0ebe1544780860d150120fe58b859f163920e600c831a906b390c41a8b0307122bfa41ace43070e0e0c59241239916048c675482d82322ab2414c829161e045452e48298232043c54f48218c1a3c6a404d30d03ba0da23e9c5511ab2) (q (ReplayFast.packedGroup 6 0x1c64a883df0f121e0c3be80710c4e048c0ad875f0f5205fc8a5848d049611bc33a8bfc82ff0584451415b9e3e048e038878907be048c45140a18ebe092c24680a0824717fc091414982de442c9558a1c82470f5c1ed83df1086019c038814904e2065c114812310c2490c838412382fe056c2d28c79177e308c0918cce845305fc97b813712be056c2d28c79177e308c16e816f023241ea0cbc071032d056e0ad8d32832f1e2443d862682931e243138b1b178e228c0a48d090b4a21ec6624149823232043af87a906ba0dd40b08163080230ac685910b0b120fc442a848d0a6e3df44588cc508fa1592038c06710860f7c1ed83d704e217c403881491562342c67185a90b4e3424662868b1a0d05260a48c7d17862c64556816f1e3e05de08787a906ea065a0a4c14914be169c7aa8691162d05260a48177153a16a42d3926d18f21a2c3cb8c8a82ef14ec0b785c1118a232c428881702ee1e5443b92be82ef1ea41ba910b14f2169c5df868b0f2e2f420a4c53b157e34c46478bd50b5205bc69985c10f5228c4462407180ce01c40a4835d02ee33bc69985a510f6333a0bbc14906ba210c790814906ba05dc29d8f1e82ef05241ae8f1f02ee05241ae80710be20f7c1ed8f550f2a0edc0b78ef70a52148c2e08ccd19ba231421c8b5c82ff2c942d28b1682ef05241ae817e8293210c1eb85f107be0f6c0a485ff02ed086e0b7853b204e089a0bbc3df02fe3d544fe81771e4105fe138879524d905de29d816f0b82232c4379397050101c62f8884307be0f6c1eb807102ee05260a483750f5210c20bbc07110860f7c1ed82710f2a17fc0add26d164a2f4c6848ced186e048e0b78a1d0ff24e5a038c84307ae17c41ef83db04e20d74038837502461e540a4cb27191e2f54685841b0215048e9368b2517a6342477b810b82de065a07dc73b0e7a18d431e810b08de00ac05184530291032635b86b50e7a02261678eba80e30d740df8123026e0d743c3821505d605dc1b4406787ae09c404480c906ba01c414183df10860224064835d00e205141ed895100ce0dd407d879506be2f4c6848ef7116d048e068880d13d101c604481bf01920d7403880d10f361e8452b407181920224038835d0f0e048c14282cb02b5048e044807101920d7409183d710860f7c033817f04360bb41db421b8552033c0b192f7026e0ce40df814504521e3415783e9057a0b041d5909721e23f2410d91da8583433c7d7912f1f5a2e5a15ed14907564712157d157243242ac881821b1fb508a61ae878702b5086e06e887882ff1e1c16782c102b505de168815b8e2e0eda033c08900e206fc06483d7026e05940bf80cf026e0f5c1ef87890f0e019c00e8425083a10a432784ed101202a4175823d0539019e09b83d702b605dc033804308de086c1b4930110a505fe20182312089056e0678d3f0ac5048e04480c906ba210c1eb807107be4bdc1ed895102460abc48887951776046464f4123826e05142b9908320de42ec03a81ab0b5e4cd494281232602100c84f82a905a2037c29984fd2181048e09b906f00a6051485581231f0a058c8529045081208a484f41238f9a03746c982bd21620d9486040c981121e2403881bf0c4e17c41eb884307be4bdc0a2857307b61e0c3be8271080203240bf87a902c2058c4a8812302b60b248418f85215641bc85d8075035a014406e85af266a4a1415e87cd2182364c32e855d21610b263cd82af977a2c5408c8ca082b715cc0ad879b02d60f948ab921922063f6c2d780dd00624a143e6805d1b2611dc907857d0aba1074338928308c6006c41c416b97662c2c08c8c4e82b7420c855815b07d60f940b78c5e82474bdc0b580fb02462c1c5d18c2b184e046445b412387e2455c90c8fdb22061e5c2d792850f9a364c907855d0cea2c8c0918a2c82db01343268c5882d74bdc63e8b0d135a2ed4640811901a2420c7c2906f217620ac154816d02d6224a0bfc4010f12189c2f892f702fe311c141d26d0f2a323a0bfc17f05060f943d0915705331e6c222428382fe0a0c62f8bb3161605bc8ab81970232254471842838f2a0fac5848c5d02de455a0bfc17f18720a063ca8c3682ff254407d83f10f2a3bdc85540fb9a162f54677841b116d032642183df07b60f5c13883750f52182c06480fb02de05fc5838aff06f62c920bfc17f0f420ddc581417f95fa0e1458440fb81f605fc5d08385183d05fe3d08377177503ee6068bb506f649b2064c3d70802210c1ef92f722ae0f6c1ba87a902fd01c606480710f520bcc1db407181120e641eb840100e202241eb884307be4bdc0648285227e455c15a82950d32408c07981450ae6125c0b0816322d2420c86792770b6a3ebc8fb80531052035499a828122c1032603883d710860f7c04492f72292032409b80fb06ea0a64141840922ae125c8a5817b20bd0a6615482af0806455a141c137219e0ce42b98271050602d406b9023053244742cb908285070b840a28847266a382c84140fb87ae210c1ef808925ee01c40648399229d032604483d710860f7c97b8071229210048ab80c901f6453a140c4ff26b103ee2b9814502c2058c84190cf1f5e10545c991f681930f5c42183df25ee45248ab82af028a0f6c1ba82810f520324305843122ae0f7c138849724f645a42da90cf210617f407d833f2046) (ReplayFast.packedGroup 6 0x149c04c8ec48583097c7e580ba8127024c1e2915c81271afc25980930d6a18d45ad40878d7a159c19086330ab20b04043456787b2397a160c09308b609941de82c08ac7351c3da8d66816f11848ae8187016d15662f089a88aaf07dc850863b0581146e362926e8a2f161c3b2847486a30d447b3450b8d8a092a062cbdb018912b62d48111029112ae21e86290a2d128e39f8efe893f0f7c14f446587be0294228c6cd054d045e3148116888b1b1c081443787aa07c21f9c52707e510a62f68570881304446c644078f1a4cdc35843ff89ce4e1c2f3877887d301f406843e79a42209a1e5c18119f61634676437780e601e481043738b9a31ba1afc9e513b50d7668e87a51bb50cfe4e4840285c30f5c1e542dd8daa361a168c74f0e450b3677e90f2859314fc67142c18eea1d040bfc5590aae00aa06bc0d7006e05fa15ec7951ded0ae627e87030a350a66296871683a30744159825085170f5c12f8b58850717d42f98d5484971d1c3f54229925e177a10dc5510b1107ce27e86e0832f1a441db417f81f20654393417798b61d8c2c4416b87b607e419b415981e614d20a7c3931bed05262208f4b1e8504be2798edf09d904ae05286cd1fd5042e3148c0e81f70f7c7a040898eb21e1c46e88e511d2223c2558f8d090100e61ef803901f6042c0958b3f007203ec421812b021602241eb8789025e32c46db816f14b2365c5ee8119029221a443688ad102a23242b2880b0e2610bc2638083093610dc6be414982de1ec46ea412f8f4e042a095c03907be17fc0e2410b811204ac07d803910860f7c3c4810b19fe2c7468a8d0f14b2339429d8119025e1a1c686412f8c521a44663843d095a1592085c84307be022409580fb0f12042c6848b1b1a062964671812f1a0205243488cc4829318a408c859f087a12b42b3412f8216210c07d86871a11042e08587a30f1204bc52c868d19d504be04480fb07be0f5c13887a3025e0524592868d164505263d18119256a22cc40b92bf24da1a34645412f8f46022401c83df07ae167c09787a906ea053c0a48c790d16322a0a7c83f0d162c8a097c08901f600e442183df04e249b4592816f025e3fa446588171439022601c83db011229041ed80890072291a044c68d011104be6a98d32825719f4085c0391dd903ee01c8f0481df024499d93648143056438b408980720f6c4d0407190d210f480f4067802e464201cc3df07b601c403380390f42254475a879b1b5a04645a64039807201c404483e50606019c42183df07b602845f78377065221343d78299076102863d0807081130f5c0338196807301c401c80670f361e8463b40678072210c1ef83db07ae03ec0338c210f520dd462f8b0b176605bc44d895102d5019e07d87a906ea01c4033884307be0f6c3c487830efa03bc1d2867d0d1a1a1c05085f10112042c5338b4b168e2d1409586910b4e2cb2085c3e50216089c42687af07621e94232410b92a22192044ca8b160a2fdc1fa8111011103be07d807107ae1a340bf403982ee19e41ef8789007204dc2c288a2811325440f94039825e1e241eb83df00ce05dc15c833508060f6c04482290ece01c442185730f0e09c445181c102b617c424b810b0196034c07180ef06e61c5c39e824b0aba1bf43f0828b0f360af410d800100720a0c1f483e7029e3e0c7ba8f811ee213e424f414f80a2053c228881120d90a0e7be814f20cd086e10d8282857b299c0b78ae685730d74044822910860f7c790816f1ea90abe03d829c8503100c1618f3a81130224097c17706a610749ab408990860f7c3b38177025e17c4114807107b60ae404482830f36086e77a8d3103e70a045f5408985720af40bb83d70f0e0b2438b885f00ce1e1c0bb82bd0aba1c5c36881bf06ba051415783d710860f7c3b3812f25ee17c437f822900e20f6c1388373208a058c16083eb04360344044824b0596018c166855f219644e40f99128859b369c6c88d771b4218bc2e142c1a2aa45447d391410582449a164c3db06ba210c1ef8177045201c417a879b04350ae603382bd055e0f5c42183df02ee4bdc114833900e20f6c13882b906ba06fc2ae907d05924c0417a907b07d6086a164d0752102051437f87870e2e41e41608f7302c61244318836885830ab406f8e6f1b250ae61ef83d70382056c06992fd1ee6416c83a907b029e0ae41f48b96857b1d9c0bb8623025d0abe10a810b87ae100c117810a825f1e2431385890a5241aa085c0670f5205dc114807110860f7c1ed812f0e361a3c20c925d037e0d4c3cd82830215086e4ae8a57142628ac4cc8385029105de0bb835d076d05de0bb83b6821717c47cf810b14ce2cd42d48b4c8217042c5738adf04362a2a085c10b0b5237240a48c0a82172fac0858d90850b34c477a8b35021e2faa141c07107be0f6c46b417790860f7c3be87830f120f6c05085f1045201c407d87a515ee11945a58c0902ee371a140cd91166a05bc0bb422987ae019c114835d12a201c4140868b0f362a9c65085a719210a061eb807101f605fe3d28cbc81f71e6c03840a18c4e1ea424b817f22960282064c0cb038102261ef81c1026e03441eb884325ee1e1c12c80c9252a12c407d86b30de2092c3c6808884974a542128c5b1a7e114c051926e84530f5c0cbcc4700e1056e1ef937e82473c3447d83831549))))) (q (q (q (ReplayFast.packedGroup 6 0x16fa1bdcf21126a337a0aec76b0a8605741bd87a70b2a2f141ca8bbf0d1e0e020aec543088a05745e58b1f19ce15e408c8855116220e20aec5430ea21dac0ae81810c161dbc48d8b891e3d05762a1879d0ed63ad4315815d09ee1a3c67c457997962c7c4c48ce68a873c142f287510ed63bfc2b88537085e150c2a087048a870bf475a45418c56485a240c39519e5111600a840983763c121cac5991f790e063ce8434802b438400a85b106ff23fc30543798d1e0eda168c7750bba111200ac7a10ffe3de43b583b70d0a0d1438280150f421d44168876f1236237c636833f8d1e182a178c79519bd00567c487a1002a0b461c091ac802b00544fd87510ede246c46f891f085e0d4c782420585e61b1c47d4015840a30cc10282f110f61ff410282d10ede246445a80151ec21e84829890a85e31e8467b42d186fe0e0455c42058f420812103c5cd0be62c02102c79519fa081400a876b076e3c7c29c86850c1626cc382420590021e74102868f067d081633f879519fa40443b7891912360b5c3ce80150ed6081478f85390d1e348c55d862f08120e546458207000622b40ff8d1a840f0f741ea8b0c840b1e740ae8539040a1a3c4014205956e3e7453c415d8d1e33aa092c7490e4d00563b58e29002a20043ca87a107022afa00ac01500b31dac020c685076d0056400887b0ffa1dbc48d88df11fe240402c860b0e0a247c217887b0ffa1dbc48c88b510b22484477891b11e6237c3ca879d0f3e1e8449d891f1f82233c02080151a461fac46b40158faa18ac0928abb19f2278436e8659040a0052092c7d50c561fac0928b6f19a6018c21b849b05e231fa092c6dd0cb20154102801511b22aaa00ac125108e15e42bd85430a7e06d400a860680b31ff43b789230f82246445a8859124223bc446891b11be1e84168842f123e332455a8cf51a3227544e98bcb0902049431782070dba3e644238659090615ec0ae85430a82081402c81b515410b463fe876f1202179448d884f0f421b7c31582d10d462f345908379156d1b7e68c86df17950b463fe876f1202179448d884f0f4218ac16886a3179a3e5c5ba46a3924223bc4748bcf0ca90b4646f893b03d218ac47986a305a1240648c88b51236237c3cf87a10ed6165c7dc8ab319e6247c7e08125085e335c2bc85371dad23fe34783448dbf18bc47446dd8c5e1b7432a42078c5e1b7c10348fb853e0a9c91b915e91d324647f18f9891b3209c03148d799b210dc0318c87210d1fae36381f905e60f6c15387470bca14247ec840101821fac47f4471a1aa11c22b3c7770acd15663ba85588573037c15c470f8e9e1c3a046c0d501190de61bc899c8a37148c28d42c187ae0b020c1c02703050dde03a83768def153437b48d5855a2d3a093c0d9024d07ce15881f291a706bc8a342b782aa0ada192cba70649194e0aa865291a31e843ce8d1b06da2e62351c2650d46325a467c4330c5a190a466c679076d22b631588ac916f1e7c68848ad8a72439483448518b6221422fec7330bf9226e36385089127038c054488f887a10ec567487b8cf20d12429c8530c1521e62d285b115bd219621e843b1925214e3b587a10f2a3c7c3828801157e337c2d2875107021582168c79510a60b443b5860b0f421c147148cdf157e18ac4248c0e90a71e5442648518b322aba426c60b0b621664571484987023f1a2d6c5291722270a1c4c0730b590cfe19f837f07022aea19fcc3507122a5a067c0cf067d211e092919312910b261648ce0908b0e7c8a94843a4763bfa41fc395123520e667a8d8d19cd200e4018bd0905b29143ea8a389007200c67c482b873e3b7227bc58f0a72423a227c44f09ed20a660c8c308ffb1d343fe4817987233f46478521157d204e8518b7c90232ec40fe83dd22a5203600e80a690131e8449848018f421ffe3ca8c388ffb1d3c3a88c528ff3046448a47ef8d9a092a3f5c445057650f406047c386fe0e0455a47b58f3635523d8c5dd0ea51e9e1bd837f17951e8e3d08c8a8ec70274279475f93f20e2a393c3dd15911c8e3d08f9519511c6e5f5838519dd1c1e29380d08e0b1e844fd44378eee10da2aad2a70aa91bc62ee878a87fb0dac1fe80d08dc3128466946d58bd615ac2f5923b08b215c216fc4ed05be13ca110c39904411af69cd9076870f1af455d838717a11af61c48c708d3306fc3c64315862a43e234bcbff070a347a335c66b174907560fe81d48c6f0f5c3f745538aa618da344c60b21c518ce306821a8c631f0c3b745f58bee17d42fd8d4c8c171e543d08cce8b87179c2e146098de203420f1c1e304d9181617e8dbc8bff20042e242f1849a1eda175c2eb05e10d461a88e95098613247b440c58bda03142148eff009a37a2132c3df04c903ae075806e869f253c1a745fd8e7e0d3a2f9c5cd14c110de3a484368bbf08dc38b45cd8232044453d45c38d9a040a2e0c74907ba077a0a0c355028116d60f48a4a8ac328bc2b045979f6e1e843cf8cc6889b04bc22680a688b7179c29186c521b6038c526812f089b0074977444b82de2e0449683b087e7012c52642658d9a029415240878e8a0994399808684cb12cc319869b04ca45741e283f3077e116c2268324816f112c22c80b687e7241425985e10d76018c950852707e6076413186b4878b45740c384b30d760f141ad86b50f1a) (q (ReplayFast.packedGroup 6 0x76e0a9819703b61a3410eceed128e093a0edc1970d0a00343c4857100ce08e20a9c1970d1e065c34681db032e1a1425e8153001a0f6c1ee87871dda148c10e9387008e2a3c93c421d832e1a1425e8eed0a46251c00683db066e076c0a983dd0f0e0cd41f99279083e118c00d81fd043a32bc12341db832e1a340a981970d0a12f422c86f7066e00343c4877d0f0e1d247768951128e148c3b4822d061a1d0419981db0c7e177c3558b6509e512f60cb868f02a6065c00687890d0a019c11c845c82a7065c34781970d0a1a3425e8337032e00341ea83db07ba3bb435386890a1a054c9c38689080208f41218601241e410c8bb91e304f217da0a9c6890a1a100462d846f00520e8c00a81528d4f316c03140af815e007423746018d12214c133450d87d61f2c21e84aa897b00343c48570895720a461d80070f9639fc80e85b110922002251cf17032d0cde33c819682a7099c5108fd723fa054c8534197832e0cda24ec015173e00546f38cbf1a663aa463b446b99960e763cb87a5199d0cde24e833703fe1a4c3d4847283f312f40fc845c866f0edc1ce833285b71f2c41483eb0956087a0fcc4630e620832062c065048d003600682db1e4a1d2419b84a3018a1b143218444818b0cdc3478f25001a17a43a4833703be1a9c0ff81f90376128c862868d0802005461d80c508d5128e19b868f001a3c942f48749066e077c00a87a9187610040dd84a30d8a07c4291864301822014723860089473c94353800d066207f40fc85e90e7e0c3c251850c88d71174344826108d51a9e5d8800c866f065c19b839d06610cde24e869303fe0cda333d1cb22ee09dc821450da58627da251c5e921fa0e2c212881087e318a432a8dbb0c890f8e31d820d841a12c21d1c63b0ccd087e653821f07e2304c63f433d9a823584501432f8b7e412a0b5cd250f36378a006c16b10560032174c79520fd078e3da8cc282d7078c0b5800c84cf0cf41f18d9c83c70e8c346868507463c94200800d0e92078c0f8852304ce1b143ba80c1002a180461d93871009078e2868f2509460e8c347868908ba02bc20082e9002a1ae461d833d2086078c86286a683c70cf47918749065e1cfc39a81e30d4d0ba617483e58e0a3ec2174c689001a3c94251845d07461d240ef85dd0dbe143405786ff080205141f283371e3e10f482191fd047a089411b8fd7234e478c017840f05d10f96344882907d60fb41f2843d21323c8236fc67907451ae600a8fb08d4f472c2f9cc3f0b7f3d543cd8b7b01163372133c4a30a1a16fc3538337108a07dc31d82668b9b18343e9457b8f4a347a1d1c00d076e1dc439a83a287db30ec2d283eb9c6236cc1f583ed182114360fe833688d7483c8e7857b067a0f8c28642678d7e1a6c13386b087c710e421e8d80867b10ec21e8d74840b48c42e6413f8a3a1afc937400d801a04ee348837881931cec35c923a801b17cc76e80c9001a07e410283e2801b0cc439a8771066e07f40ff872716be0cdc19881fd061a07dc393813f027600343708015144104fe0ff8689080204fc006800708d6098490792010dbe089421e833d152104fe187813f08d711ac34946438eea1bc21f2c6290c86042c21e886518860f9466843e387c60eda393cf250947128c19846078c0e3f6a102c1f90cf20812370c63b1dba109433346df95da1f0c54946678d76199c358444b9b9231dc2258dac833b36d46c38ddf1b5a06745a6444b969a112c65f469d96d6375c34e46dd8d720b32258c4b10d351a8e4fc90d318b504ee883813a8cb34aec2d188228c672bac21e8ada8c0f486423d920e8aa71dcc31a8cb30aa600aa2fbc9b71716169c53845f5804e118a2f9c909066d17366b68d3b0a22358a285c50b08c116fe04084b11089099e165826685d30ab4174458fa2da40a413b9188867b163c19e912121fd0cf61a0833d2205163e6e191aa85d3036c17493f100b515ee6d284391b0515e62fa85f7050635922b5c53f11d5150e0e688d5240915063cb8c768a1b326c1268b8689ef10f47a58c6c899f14346c2444d887a40f45a041378ece04dc31944458c2e3c6a1a4c8df11e6247c8158b6a802b005440042a58bd61d1c28740159ef21e8400a427380fe01ec15240ff8d8a113200ac4cf002a03fc1398349088a3c1427b834508b7179c3a486c50a46208422d8401037e1e2c86d880d20ed13de1398f05069210dc1a244cf802a05ac1a4c3450d0a133c13986c501fe005427b8349089b179c2918821037e113486d44f7899e00540dd8348899f1a1407f803904e61b1400a876b07023c1429181bf05ea1c5c28c829f03d21e543828eb50862273a139c3450f4203fc782801503761d7c4a8868504e50e06363807f00f60e02139c7950ed63c7c68f8ca919be3c847ad84410a76128446e88e504e64ab445084cf1b110e065b482a286f71dd472f43498ed61e7c7dc89a116e6085c5ef40ff8f4203fa0b5c39f02d50cfe19f85a50b322f9219fcbd90b1e2f5a164ccaf0e2d03fe1a286850e0a1dac1db879501fe33f41ca833e81ff03fc7c4415d86920b2207fc15d1e0a1d4400a85e50ad615c429b842f01fe0dec181854113ae093a1bdc375137626b412740ff8e0a1d442f285710f2a10bc3b5891f11ba238c95689210ede31845c883b701fe17942b585371eee17c4790837b0dc2) (ReplayFast.packedGroup 6 0x1ad431d84b6806700cc0b48002806701641a28679000e3b7411180030612001c0b981ef0066064401080230c7e1af441841918dee09fa019c00303de05cc1118345000e093c3b386c50612148c0198191024a177c95c93b68067251c2f386c50d1e00ca127c00303de0d140b986c50612001c3b5824f183a06443478e61047a1962127c1ef068a05cc36282230006001c3478303049e00ca181c789257900ce3b383090e924af4525827f06061df40fe8e17150600ca181c76706121d2495e827f0efa385c16f427f8e924af4525877d0aaa4282127c01703b507be1a281730006001c0f78df70d8a088c7828947049e09b40e0422d845a054a0f7c34502e61b14111800303de09fc136814f038109fe47f822304fd07be1a281730d8a088c0018c1d03aa3c142f380e58d1e03940f7826d85ee09b2072c0a701ca09b213fc76b0f3e1e844fa8a1518ce120430541738ed605cc13f82ef92a23bb213fc2230006001c0b98df7068a1dac77687050f2a1e8439185e50b5a204c5658cdf16fa333c60788e7108216d413f41cb8a92054a0b9c003029e05ca088c7950f4204420b9c00305de088c0b9876b1eaa1c143ca87a11e3e2b2c66f84ad157d05ce0e590f702e50bbe111876b11fe182c38287950f423c7c714839519f90b6e16d87330f6204cc0b242db86120dac18a80cf02fe1ec215dc22505250a6629192a108890a4e0fe81f70ee60c243a487670dba0dbc1b5863b0272033c850426b886e3bb2126c225183a1aec95e878903b6066c099831521de0da43988df91bda076435940c98192054a111c345000e3b743478238843f000c0038a4a841b148c77641db804602040659101025e147c231419b85260834015407180e236ba0c6c02b096a0d6a0a9d1432579044655f85a919dd01c639d90fc80d71e743d140078726000e0ed868500d6000c00683a118761e84006800300d60e8461d87cb03b619e43ca839f000e337c3478689087612aa003cc390006323c0ce806b0f96076c135800d074230ec00a8679105218a480e839f06ea148c0038d0b254210bc34784ab0d11001e61d800700e23c7c4a88153043e1dbc29f883e80e316a429d8e9080d709ac001840103b600341cf83a100e2066c03586c705a21fac347818d0f360a646a88dac80d7066c03881db04d6000c200800d073e0e841ba8223197e2be46ef8c77173e01ac2f4818d0b821b1461f849d1bce361c434886b10ba23dc29087b7125236d424d838b1b9101ae00683a118ee0e7c57c8003197e0dd45a6806b187e12746f3886910d6217447b85210f6e36d424d824d07163c82035c00d073e0e8457c8b4d173e31dc0018cbf03b60dd40358d870116093479082bb02222e4478f42bb85c60002035c6bb15f22d3463b83750a46179c1268f21096601aa126c3f502de04441d88f1f10d2254442e85211b6906360c6812484471e6c038419b8f4201c6135800303b600341cf83a105b62af468e8c37191a0c0c0cd82bb05a21fac34782491a1233b434483af0b4e01c20cdc26b03b6088c3b986bb024a066a111c00d07420b6c68e8b7b186e000c64683031a66076c695862b049a088c36d86791a49066e16d800d07422c9468e8003191a34cc61b839f157a076c13583750cf2349431482ef1e420c34434886d10ba20542908cfb12a23c045c18ced02ce16fc088819a861b32346998c371a3a2af48db83b10492059c780836119f63374290885b11be042c347868885df0c0c699875706ea05bc1d8886910ba23f4290853b19f60b764a88f1e85b709ac00181db001a0e7c1d08375002a1dcc35d81250f2a347c61c8751164e323c55f86791a4e0b6c43483b102ce05bc7908f0119fa205c2ce863085b730e43a88abf123a238442e876f1cfe205c2d4842f059f0d4c78f429988962be2136ce3f0531000e006823b000509ae00683a11dd9076e00683a1076d067664783031871065e2208e2b1e85054e61d80070b3a087a06bcaf9033a2e7a057c2dd1b0501ae09780e324f100360cb868f032e1a14006819702a6128c3c3878907ba0f6c0ed80af270e019403580d703df148c9378a8f025d035e0ed845d015e090c11e8153001a0f6c1ee9387032e128c346826d0f120f5416d814508020c74199830f0312035c344826703de1e841e541ef88020fbc7aa40af832e128c19b800d0f120f741ed81db0f0e02bc29181ef0d4e09ac38b8e3f025e107c37e8463059e07f47e9426b801a065c251878907ba0f6c05785230f0e0bbc17b9337025d07be1ed83d5047102be19b800d0f120f541ee83db032e054c0ed84a30d1a0b6c344814508020c7422e80af061a005413391fd20863f5c37c87c90f9a2074431839103de103c8f141ef846e08ac1359177234e199c0f7430d801a0f541ed8197066e08e2136c00d07ba0f5420083db0f0e065c0a984a307d61e240ed868d05b6051419b826d270e1174344823d048608e400a8267208645dc8f182790619035e821917723c64544853827901ad0fae22d89470747148c0df82c983b20b22136c6890dfe11740578239002a258413380290046410c7eb826d195e1be406a91cb23c61f3c155827526550c362df8b9e85b71a241f58c3b07da1f2c3ca8015087a20043d086790ea2323c41482db060618a443f853b1e420e2c25a85cc8473316c23780290745))) (q (ReplayFast.packedGroup 6 0x9b63a58f488443072c3b58f05034a0eda0ffc6090a8907f62958cfc83df288c5cc81ff1c4a3a120e5cf050376031a04fc09f039504460888f0503de07f417986c7007206fc0dd81fb018e0a7c28c82da83f708f46af41ef8c821dac47f86930222000c1ba81ef03030864822902d068e08820aecc03070a349a088c0030ed62eac204800303ce21ec0884151802e008c2319100822323fc0fd876b0c820dd434986c705e60abc1648f0505b60c0c1128215042205fc32086c705b60bcc001826d080a0544051806308c6108408881810ed61e8478f860b1c5205744d943038bce148c17986c702fe09b4184872f0e4a3f64140836902660c0c0af82468607179c181831a86130c243c689908613148c17986c706120a04123815f06d10c2618a85e70a461b1c18d828112fa1ce439683038fba176c93c42c980fe005c011807b010246e423184f4855f000c47f81fb03020a663b587950f420a6466f41fb90f623fc3b586410d26031c78281a59e362e4430b41118bce43f4068406980fe0aba027c09f03f601a422a804e801f0d143b5820d02220d140ce801505e6119451986bf001e1abc2ef4111868a04442918f0482230d1478280150d7e1dcc0ce81110a1206f40d2411180060b243b5819d002a3c141d381110d7e0c0c78e90d6860700541a2868f07c60b6633c846e85933c140dd819c834b1afc0d289a301020b2204dc6bf24f21ac434d809b0a310b3625985e2833b06743ca822d8ed6000c21841d58d7e0e8a0cec003068a1dac776822d018e005435f87730ed6179c05d82cd05b240740ea87ef00720b6c3688f210f2a1e84693819d19fa18a42b542db8a463cba16cc5230d7e1bb479742cd87ae097c7ec90e90e5a3f0a05dc9470a46179c35f84b3017613cc04e829503b21c5a116c7950cf208b205bc54b016e4a82107c6d1069102ee36685e109661564394820f0dde07643838762812712cc05d82c10e76024a0a7c43d029d0aee33c8d2682f732548ac40c780b2031c382412b837e05ec09b873d02550a4e01c83e0818f0a4c78280c712a21dac1db868f0ed60edc150c67908e5031e3d08795018e1dac3b688cd00061dac14ccf1f1a4e18a40fb8148851311042b2417ba13a05ec4da40c78526000c063876b0f2a07543a38ec30f420edc7768ca90bca3f645be872305123a1482e88e50492228477f8b911eca1cec790849b0fc2128471442898ed610ec1bc860a83ab1e543d081d4818f1e841448ec305321dac3ca8c8f1a5a0bfc8278b7d076e3bb4363868f0542182c33c8951018e10ec32f8c611d1d0a663d08795191e2c9c6778d2d1eb6267c88542898f421dcc14486c105320a863ca876b076e3bb4284868f05e600e433c860b18c233f4693843b0112042a14cc79503ab1dac67783b703aa1a3c2d2860a85131e541f0829905421dac5ea82ff119a0a22150c7730f3e01ac64186bb0a110a663ca8bd516fa33bc0fb84411d410a4e3ca8fa08513349c9088b7c845b1dac3d088011d6a349c1168b7c84ff000c761403d855a00f2043c321010d09ae2b9870e849b18ec25840878ee6021a093c02f024d024e1e28092837316940dc422d83da181210fc4b7017508764cf8e8480fb01f404085d683ff1e743d082a1253a33e20fec00303cd07e629f911683ef106c5ea41ef8f3a0e1a0f3c76b175507563b58eb51e3e06e4654418183020e1419f41d1873240b41188d5e839717b400c8f26838b059c80641b982321c646e9876e833706e437c417f837e07620b4c65d252a0a220a9c8791a9216a4566414f8b4a3b5209cc1b30cad04ae94a864e81cb1d040f3923a81af1efc5f981d0819f49fc16c40c991924902042c08518aa1d6463440858eb61d746d84033803a11d2003c5ef0255000e001867d119a000e0018dc5000d00362929278800f0edc006826b000e00343a4800302d20c241db80850192033c342821f03ee07f4019800306120e4c19840338d8a1df43c4855503b600ca067c00301920e4c15d8a4a81930324042800d076e000c0b48393257a292c34281fd1dda1e2436280e481931dcc042800d076e000c184839302d21d24525868503ee07f434781f9049a0a640e24085810a000c1c981ca810b0edc006821d0006087c0648393257a089400681f7010a1bdc31f877d06121d24335873302a503260018393149607dc0fe80c8810b07fc22b40338f121e1c166802b03363b9c2118084801b00cc003c007029e0032019c033000e3b72019c0330d220de4019c007001a371400381ef00661d2400683090cc615443ba92bd14961e240fb81ff019e15547738752819f003495e8789112e292c0fe876706121d241498557042a04e42018a848067001c00681ef0066075495e8a4b0f1207dc1129165019e174c30a823d05b5033e0bf80cf1fdd00ce1168007001a05a4019827f01ae093c22e826114963e2c197427f800e00341848a94845b07bc3718007045a003211cc6870081088e30b858283df001c00683970446001c0068169149607fc01983b703de1a3c8628f8b08ba093c9fd8238849f099c2b142399c523c8479f84a1209217cc8e841ef800e0034111803302d207bc116422384461a441bc8223800e00346e28007001a05a411c83b683df29244ac89bf12f228044dc8a24832f110467841918c5214ec0cb41738d66) (q (ReplayFast.packedGroup 6 0x9e413a916d2312013417b402f81960334a33918d01d23efc01791a105d203c48cf84c1098a13248ce919b1fce1a5402f91a509fa0ac438182ab0dca1f1c44886e70f323ab2155c0e904a73efc8d0812782aa423202fc4c100be03c48cf84c5233a13248cd841f059244947f3869501960334a33918d01d23efc17f9189055609d4181825326f2049a181c3a90756217c8cc405f81e2467c8d1805f0c36468217fc4c10992446c20f919a85ef193410142b9a63a1b4a02fc05f01a7038c814405f81e2467c8d184fb05d2034c06680cb01d2519c7df918d005e017c4bd87d10992229c8cd82b906ca4692174c0f1233e468423f80e91f7d0b561019188859b1c1c76241a9833e403a05fc1a9049202fa103c20715862ca40878bd6837f0cd40684147828e066a0c6c2570545061e0c3818c832317c427f86f28017000c78d86270bd2031c005403d80661652005c68d001607a434786270bba17a42c18f1b007a19041278eb5032228045978d791aea14ec08c85651f4622cc6c1885702fe29f419641919d6a160c78d868f007a1904127800b03d2189c2f4819123e23d520c8c191037e0a2438e8f4f0c8d06fe6a381bf11ce215c196832b00660bf462641bf8466042c6d286ed1b3d064645788b311c6215c44e403d9d6a160c00581e90d1e189c2ee85e91e361a141278b431b72367429d81190aca22cc42b832d065600cc17e8c6480171a14385868f1e36160c01e86270bd21a3433c82e905aa160c78d868f049e11748f680df22fa189c2f485dd03223bac94a82cd0046487c02b8051216201e443b8145037e1a643d984190c0e1f1c154800a85d31a34127845d23d63bac01190af10ee1a6477b840d24190b5678d85830c4e17a42ee868f0d1a19e40c8847f059b189c34785e91e363bac00e88930c4e1e143478eeb003a009c01180290bba3c6c94a81810b06093c22e8789054e0b341a88fb3170a3602166c6270b063c6c347824f08ba1e24074806f0f1a05fc0af9071237a0c148a58fcd1876199c86e403d8d1e189c2ee85e90b063c6c37f870b0d0a11743468679049e48948bf922323de064423f8fe10462139c94a91af209a00f4910419197c2359c69d8b2b1a8e356c6b4811903210b262e884b6855f11dc23942998d8e127a14bc0031d69091e2dd8610844716f4469400d9d8a00343094153909a0d4c0a94221a02e0f4a10cc2ad1d55085603d808109e5083e362851f0d06080c229804909de164c2ef420580660df2101c1d70006080204dc3d90eea1afc25982cd052e1cac39d861f013507ee29185e70d8a083c38b41e783da22aa0eac34f08d9074628e844e83031974239412b89f2130c4874123803217d207fd30d26020a8a062cd1d0f361a5c6ef403381fe1a1406280330e090316062868501ff0dd473483b6818b00cc062868d1f61031601983751cd20d7205bc70709e502263ca869680cb1c1c84d40338006019401980891281022e22a856e806700cc044c761146d00ce019806501120edc33c868f000607447cf80ff155210f475a879b1cfe2af447285a71cf102267768951024600cc001806503aa3bb42f287471f3e1d540c081d1076e3f640f3808902561b6c75a81ed07e1022600185e50e8e3f640ea86410d76077c86b868f106a022429180b70445022600181d103ce18a47cf8a7d0112022c75a82d50189060603283110eee0dd43b2821923921cec77f412380ca00cc466800303aa074431481231f3e0edc5c881810bf614fc75a879b0d1e0bfc55e8aa90b3615da044c0030d1e2aa4085843b0f3602242cd8abc83cf2dec7dd8b528247048c64641d597e22b841c18cfa83a32bbc6928383180106065fa8ae507063422095cc0515ea0e0c69540ff95ba33b41c18be880cb01940198e710db10196738837900ca07440f3406580ca39c41bc4065830203fc7928e7100ca00cc320837503ce0754127812a83ab00e40e582f30d8e0b6c0ea919703f60a7a095c0ff03ce3c9409b837500ca06041018e71000604ac75a8f211c5214ec1028fa482571b1c09541e7806639c4871803300ca08541018e71000610f40b58eb503de079c314831f0b1a40da10ac679030103fe73880031d6a00cc0328f25030219e47388641040605ac86e862903da079c09b80ff1e42093c29d864711ca22c42b282058232260a0f3c1ef03ce113417440ff837603fa101ce711e3d07f629c858d136507be8e68cfa83cf35c42268db4834b42b4822402d809200b20bdc82727d613d2088cd87088236b2062c1ed0405019608883750302019436a81cb034901961ba811103021a3c2f2895100ca2e44062821503cd0316179868f0c823bfc2a780c480cb04440c0803306ea019410a817a83cf185c51d80d082f706fc06840658c8239c400185e51dfe2e442b885370e7615347f7842f02f6118403282471fa61c5438882f70cf2189c2f884071e7e05ac7148f210f8a39fa062c5e51dfe15c42a6831b018a11820c0ce71076d05761028dd1099e35b2088ce711dd900ce407800303ce000c3b68375022200cc782815d037606043b583b7053203fe0ea80fe83970c4c108905e82bb3a2c95d80c68067000c3b6822103960444782887b02ba182c3478033085e07ba0aec2af10f61e843ca843d03fa0572157c79504421c6a019c51d0376459427780331f55) (ReplayFast.packedGroup 6 0x135c94a8425104e12542978e810c860d2c01c82e2809b46848ce8081211a3efc0188051007600bc026919f08fe186c27d805d0f8e1f343e88891117a229c28a84c100b6466c2af85b30ae627e494a91650d2a2e44328865d234a034415491630c06055450488da80b74684026919f0c363efc23f84fb00764234018805d0fa2229c28a84c10f9a22f475686ff1c5e2e442448302809b46847df804d00b600bc162405ba11a00c401d802f0982135c2689029233611f411a82b8809b18648d0908d1f7e00c401d805b0f9a22f4026919b08fa157c2d98573058d013601b802f08d100de7df803722da00ec01786ff0e2a148c384918d234a036c15887b30f9e1eec9b282e5205209c40f24037892600bc026864d00be148c01b845d00ce325478a405f8c9a0134249808f08ba019c02f408f805e11a48ce8493211a00ec7658ecd0982138427284e32052023c0c98195224a498c41b83e9047e0eec8d182a9233213fc0da8426811f0354846803100760e3202fcc95108500de270852f0bca1172008c08f231a00dc7df801100be013401d864d01961b0c138827505a9023e11b805f811e00de846803701ee437c02f8010811f023c7df803b07f5023e0be8083005e50dc2c740378022030c8468037010600ec017808f02ba0bfc7df82b90dca1b0c26087c904e229cc08e811b0ab60c74184817d0b1e0afc17c43098c9a15a2181c4c11996117441385110ae601642db42ff8022023c17bc0470916209c62d80d31d1603a63398b5e81a7107c7639294811f4684008919f01b2423401b803b233a131404787d70fb61fb4453811d01a63efc074859f24ea090c1b2918d0e064692074c0110076423401b919f2342467426280d31f7e011c2ad80d9011e1f6c45384f90106145420e848b08de118c22f867d0d92268c50540d388fe0ae2008d19f2336004423c91a08023467c8cd803b211a46843fd87d70fda03642af881f0022034a061d19f01b2423401b803b234203a48cd84790abe1fec06987d70022030a074c6ff233e423401b841d05ee467426284f901d211dc16c42f7883a468437f919f211a00dc01d815d05ee468c30d84fb01d23ab42608fbf252a011c2458ec685ef057420e808d1f7e122c134c67918b50236040908d006e00ec37282b909824a5416485bb011a449202fc15f00bd05f67df916d00763c248c6415d88ee107c4138c5b02ba17241348a5905ee3efa0aec477104e316c20f830302ba05f426c82fe860711dc20f8c5b104e00bc18192950b960c248cf840b0a5e19bc4a8845c8613141423b80cb14b2011c22f430388ee209c62d841f09a2136406582ff94b20bde0238e9285d301cc846803b005e03dc0d98e1d05520fa20becfbf04d211dc0ae84d10195057662d8827005e4a547808ef302fa11748cf867100b219bc0ae426988ee209c01791a108fe467c92a84d10ba23c04297408da11a065407c87c70f9203f46e68179211a065401781ad233220643c8808c82ab21d40aa419b8982131422f804b205104ae6c9941d02550556846919b233e468423c855f0c3200ec0cd8fbf1b2605543e687d1117a229c2dc812b0ed646748b286771b51066e17481bb092209a486f919b233e468423c908d0abe209c69e919d0aea130c8d18d350c42066a174d19b233e468423c908d0abe00ec2488ac284d3466c8cf80f524f604f68cd919f234211e4846855f0c3200ec7df8d9302aa1f44453812b233a19fc8b240f5a34211e4846855f0076064c0dd813d158603d440f83f704d10b9e23e91a0811b4624046918c8197032c8cf42cba34a0ac48c642b98dca03541d642ab8dfe1c54384918d234a0ac49b240619f7e00ec03042698f9a364c2488fbe84a727b456342078ae611b20aac03b1b261f4445387cd117a16cc095857302a9075e30d860f2345066e2778779270d0556413919c8297364c26184131cd61f22098d16d00763efc38a918d024f09e40cd403b84a600ec8cf8145094a04c431285710076467c24c812723420514017806f211a0064001814b040e437c2d8813d0f5221da093c03b233e0514252919b026242343368155005e0f248b691a10296437c0378019027a1ea400e855f024e40a47658ecd12c2090c173918d150e09e42fb8b7e82ab00ec24c919e826342348d0814b0d96437a01dc03b024f051412984911c8d017e0178e3a807700ec8cd908d028a00bc71d805f1f7d03a606c8ea7011d032e7df809188fe468201dd02901b2051401784c9007611dc23d8fbf047a01bc121916d003a463413c80911dd61f648d287bb05623d6201dd029099200ec2178505024e055406580e90102467427784130886000c4c28115211903a67df84c900760364074813112f61f444538e7c8197049c7df90291116032a0aac1271f7e463481482b909921f5c44a88a5099a024425d827104ea45b48d2918903ae164c1658269233a1a543744127a052049c00e804522da13242488243231a02443ed88a709763bac8d24127828a00bc9a640e989fa350c8d240d389920e3a065c7d10da5017e0aa91a0805f034c0748fbf2342049c02f919b005e032c0669467231a03a47df91a105d203c48cf86e5105e1f1c3e8827104f209d443e88a722da462451387df234a1a5435786fb2339017e01780cb019a519c8c680e91f7e0ba4155882f04e2)))) (q (q (ReplayFast.packedGroup 6 0x104c021919f098646842af84790886221c1fb8881264e25942dd803b011a2b0c69a815f09de437c07b86ad103e468c0c983ff0c2502368cd8013233a010c8cf91a108f2423401f855f12ca16ec2618a6f232a19b40eb8d368087123c021848724be011c07480539d1625443f34043a342123c009908d0076466c2af808d0086437c0af92730afe391c336838b2052298c6fd81952249010e046908d2342466c2af848f00263b2c766823d22da014c814804309ce4e1c0b88003232a33a414783d70526125c2368181234609344f685751b15014e84680f700a6004c8ce8413007e01e405587b90f5a1eec3fb808e8157004c8ce8413098e42342af803f015a111c07b803b03d6047c3f480ab0fe102b68468889110202ae3dd9327011f1ab48d182ab106d0236009848f005e3b2c766808d037614bc07685ef0d8a3b2427a408d885242348d0919b0abe123c01d802f00de2b0c00e846f0cfa19cc4b08add0b4618cc3cb815280cf004c8ce908d007600c406e812b00ba466c3e888a70a2a1304262861d2051013601d802f1d963b3402f883709ca1384655804d2052035429991250342071a02fc6230a5d016e02d852f0152173c564405b89d204a461e404d8e2a1c241654049a8d6091c354401380be40a402680430026466c26d848b01a5004e02d8193084a004c8928049234606bc84680f900be40a48d0803b085e157c40f84290fd21fcc99380fd117e1ab40bc90df0b7612dc26b919f08f2186c2d985730bf603d46cc405b80be40a402680430092468c8d0908d007600bc05484d709b646548cf919b08f2186c2af805b0b6615cc2ba815524e6437a02dd08d11724c9c356808e809b01248d1805f2052126c026805a8093017c814802f00ce135c26d8049014a02340e081650b0a04f430a408fa4f6437a046c06700be40a402480a509b6135c0099125084a466c8d0919f08f2130403a802f0382057c86f8053035612441218eeb231a07cc8d24049a11a017c814806709b6466c26b919f232a137c2608013224a03e40178ecb1d9a01241a580a6809342348d0855f007e11e401d801d008601247df916d1b261f244418a73089225b40f68a6b16fe059433f8b6680cf4234009912501f2017c81491a1007600bc033919b011a02b405580e1032600747df881f056e12dc3f480b50b763412046c0672336017c814803b005e09c4046801d0086012425c8fbf22da1a5499b82a904b246240e7825110664c746c9805b80b6467a046c06723360dcc8468013224a03e402f9029234200ec0178ecb1d9a02a40c9881f0fd203f40d3808d27f6060c21685bb02f202d40d581ad0ca6437c8cc8fbf06861fd2046c3df1d963352033c05f205200bc76581e50b923f9c33283df19a9004e02f9029234202040178067233e02348d185d101a238d4154919b08f2004c0c9887125ee006401381070152029c2d587e3098209c43c682c3234a463427e87031095004e033919f2342017c814808d2346174471a919b08f242342af803f005e0204068803b011e437c07b881f0fd21fcc9bc888b252a0f042608443002602c40cf92f681631a5415483a904c609548c4408f811a468c02f9029033e44aa046c05f2052067c046805f2052126c033919f009a468430d85f1211a139c26d84dd233646542af86271661023602f90290936019c8cf804d0086468430d84fb0102423401d802f0326139c26084db233600fc2af8479011a14544529335279222ec3568443089216e486f8411033a12fc28b8d3f07f90236033919f2342017c81481930936013427384db233611e4846803f09824e1c30d84fb02ce00ec05980b101be46340658287175a437c8c4916d0aea073c09c85470bfd01367df80dd0099019e02f9029093600bc7658ecd09ae019c8d1808d0326139c0548f111f7e013400e80db09724634360829524c6071a046c08d0b962e44766802f00be40a426b91a1211a023c0548f1101ce006400e919b018e062425c855f16660f5c3608c98811f017c0cf9028811b017c814819f2245019e26b85d105920534891801d034602ac360861f0c25017e24d805f0186468c0178fbf234202040339125017200440c9912b02ca06fa033c42501aa42340ca82b7011a05748cd405fa342423401d802f1d963b3421282f72336157c06c848f24a6496402f8067011e15cc86f8101224a23c463d85ae82034a4c31a8081227a04040ff82632585036617b808323424234765919f0022064c0ca91250196437c08480d92346384c1e085d1027e184a06cc0d909f615d41744109884a209c943810110e2086c0c54101884a4a1c62d88270102009400c8109020e16242a983c0819744ac9398101237a189a047c15f2342423401d802f1d963b344138c5b00de0f242c0804722da000c339867d0ada466c2d1855f158629fc56b8479111e07b48cf84d514d6056c9314067a11a46847668ecb005e017c268919b0abe13542698425250e316c41380830936154403391a30436023c29a80c324c6057c38088a281873efc06a804c811f42348d0919b0abe3a2c28d86750cde168c19e8861001e351c23e815f1f7d019e2dd908d007616142e890df224a06ac2ea405f884a4a1c62d882713f24a54298852f07ce18d474086a30c863c0430685dd0e820f1c38087d280b700bc7658ecd091a) (q (ReplayFast.packedGroup 6 0x1b0431e80ae815701fc05540af84ba02aa056c95107363bb2055c4b70d6d02a6360877304f5027e1938b608137036c1569291043102662b880471e29024e660826b1b69024610e8f9680971174231804b08a1023e05380a900721f92046c8090b320dfa043c227143102165c88b3a80fb00cc200407192763012004c35500120502033c5a717f10166395805880cb0f7c04f4061806610c200dc76b0035017e078805e80bb0e640e5405b806608b202cc7370bf9014e01985a0809b06e45fc40498066085a021c3d705da0632016c1150291006e01d800e8027179c28740119c523cfc2508f20801718840058716801b0044362801b001a17843ba8f25030a0f6404d8058801b006c3ba85e10d8a01340088043096600340438203041e004c7e2802c80871784362801100361dd402686850d1a010c18b8eed0332456428d40438eea178436280110036013434280130092014c2d580590f0608dc34686790856033c021805c80b31e2c396890680a70044342805900361dd42f086c5009a004c33c868f046e0894016824b0a963f1433482030776014c38482d30e0d00b6362802d16aa13b2024c01b00221dd42f086c5009a1a14009892f045200b433c8052805b1b1428f8b55005a13d200dc6850092003400d40598d8a178402c400d8d8a1784259807106c2082434d86b5030e1cec37781d90e0e174c04c800c80b3005c37181da80a71b142798b95025d006e33c801b00221b142f0805909e613b40258b95025e25c439585e2803701243628081095e24bc2e8805d00a6006c18b821304423104657805a80bb0204362873507a632bc33c8c4100b71c5c02cc68d0419014e024892f0ba2016433c805280b31e0c396928c80a73b9c3ba85e10d8a0134497842b095e020424d85670e820c4480b868d00a61834776405380a611645684053802a1a34042816b0d8a014c2918caf0e2e1b44714862f0d3a23d4476865480a70054346868f0b16319c2cb89a1142a27d427b81fd166d012602480530d1a19e4021c4b30d8a0c14021405380fe32ba026c7491cc501262f080110d8a01242b387750f160efc2eb804d092e04ba026c6c5009217843ba878b077e19a42a58733077a149c34782de80931b142f080491d8a13d433c925e80931cac2f180490a46149c0e340498e56178c00885e10d8a038c09740118d8a17843ba83d7134e04141c082f300220a9c14f809d04ae146438387168023004436285e107ae1dd43c589a7020a0e04831804904ae0a34166404985e61cb41eb83810d8a0a8c170809d0f1a010e1068716802301241eb86c50bc21dd42e880110f160f5c39682f31ca24a3440c809d0a4e010a008c049095e174404085e107ae1b14012801906320c94946881905ea095c04e82a700ca00642f08775134e1a3c00840498bc201f402485e10eea0f5c3628f630ba50126049892e80870f5c36282a3054e426c12d90bc807f051401dc003040900de0198434805f17bc1ef80a5017e0992009c029003a0802008c50b16a9001600280110912466a008d08d2342157c01d803f1f7e004c8ce8005006211dc0a5848d233d001601f8fbf000a466c1738011000a466c01f8013233a423401d802f234229bc2af8ac302ca161c01b84c10086130c297919e808713043b881bb018e351a01bc01100760014537908d233646842af8ac3007e059409a8013233a00dc8d184ff08263efc01884431102222c43e87d1094e043437285bb224a3ae48144037802200148cd803f1f7e423401d85850afa05948d0856d0abe11f456140118022467c02180372026468a021c005233600fc1738fbe806f423401f8fbf006201840f18013233a13fc01b846d004e00148cd841300761f1c43e84a7021a16ec2fd9125031615e40dd8acc806f00448cf846d003a00148cd8013233a00bc7658ecd0982131c02d90288023004c8ce8005233600fc7df803b08f6364c09587c70f92186443e80490d520a0c8d14005883a081c0028043002200dc8cf8013233a0d948d28501083a00fc7df91a108fe01348d1861b1a6e019c95d819a809b00dc8cf803f1f7e468423f80050086004420e8013233a00ec01785850afa059456081c31dde066a002c043007e3efc01b919f01ba004c8ce8365234a140420e908d006200ec01784c1234211fc02e87d1114e12ec28a918d0c36468c2c2846f02ca50dc0028252808700dc8cf803f1f7e02440f1401190ea010c01b8013211a0e2c4a8804d205249e4008864b03260654091818b224901364a880430bce3b2c766804b09d62d7c1a58ecd1f5600e40964043806e467c1b291a5083a004c8ce846d0aba0e2c4a887a90336117402c81690cde02bc6c24037807e00bc021852f006e14c2021cecd1d9600bc0219029090e004c8ce8365234a140484684c109c2138c02690df067616048d180530ba605b404685350c32498c0479125034237ea047c0f9032a088a046c03f026101367668ecb005e010c8148013233a0d948d28501007e3efc04691a30c460132046c03f1f7e03548468031007606cc17490b7224a1fdc0ca91f880871394025805a807f00fc245841d005e011c037815f21be081c84680f700264674021919f09f201e401d8365047a090c8d2916d231a0ac406f87031c3a06dc0d891891032466201fc491211a466c01f8013233a) (ReplayFast.packedGroup 6 0x1d1c62880d10e8a00c422e80539e6e00fe0ab8e5c8063314403f80170e861d1c3a4852300a63c1c3a387430e9201fc628852300a6149c01e80d1007e036c2608f371cca071c2728031082a064c1d68e3c81a301ec03ac7450e861d1c3a48074818b09e40a340a78d1e314201ec03d1bdd01fe03f8e1900fe3d34628807b002e31443bf871700fe11ec1b28f3680ff01fc6288e15002e1dfc38b868f019e02261b2920a80ff01fc040c1571bdd01fe628847f00f71a3c067406d95ee04546d5403d82ae386201bd0e11441008e07888188043005c701847d1df500067268543000100760678747018a263a00bc22b003a005c12082430cf2381c6fe8033002e035406787450e861d1c3a48037011200f421e8e0f02461e742a08033002e01b41a081431be5007606a806d08e5005e06a878100da1dfc010817b1cee209c276801705d60072010c06d01aa1d143a3845d046e09041158181082e008c789803f16ee0082011c7450e8e035422e80cf082e482c23d8f4c80433cd475b8ed11e7a037457d401d80da0354236801d01e61e043a187470efe09041158715082e05640bd80a70042051401f82611e390086079874305f203440dd8a20802f03543a287470e92008403f8017004601ec23180df0402020407180e11c6d038e06a87470e8a1dfc3c08151019e1d0c1278795142610e450240e19d6e09dc772408181be1d1c06a87450efe01fc39480810d6e033c036896f12e625ac0fe896881bf1dfc3c1823704e503663ca805a81ab0354120807881ab1a3c3a48743006e1e5c03040d382ae392a036c06d0cf23142036c06d18a1034639487250e5a1dfc16180d080db090c3a1806d0076090470387150d1e3c64067847f1e390346868836b002901b638a8241046e15cc0688eb100da392a068c74301a20bcc3a28749132a32ba068c0d10d1e1c2c394877f002a316c35840d184561cb484e40cf8d120e743468cca819705fc16d40c58b4a2fe204fc79f013d012e5aa804a801b0034309892e81873d1c5fe40bf91a2288a05ec795194102e63ca87a10f3e345c01980b90f4209b4046876e81731e843ca80bd12a202e467740bd868a00cc3ca87a10ede1d3415d40b98b4a0dfa05aced300e701cc3d640b380e6266a03cc0791e3902be790868d219101e60ab8e5680ef0af40fb4075811210f401e407380e61e84039879513d501ce03980b30d1a02f2039c07300ea1e944ba868d016501ce05980af00f21e9405a80c300e601dc4b188c11f1d02d605a868d134902d63468e71127d01e60578079016601cc03b803f021e1e9483080c2815f000c06280b280f302bc03c8003128901e6057894d00f201d40578943016601cc03b86850cea254c3bd896303da18a441d40798f4a255a03ac0b9015e01d403c8073016a28a44ad80bf142214ec2ff40bf9e6602d451a80af12b602e4514807500f201cc2f28a59142e14fc2ff40b59e6602d43cd89d0816b02d4342879b017b25dc4f140b58172032c05e8f33016a033c3cd807500f201cc4ea80bf01a5033e059874300ea01e403985c7118e227c0678cd50bca1e6c4ea8af3138d033e03a80790b8e232c43783db07ae1e6c4c089ef135502d636080b3015e02d403a80790f36271472283d70072033c4e5886d1192171a05ec07500f202f447c88c901a21c4c2e3879b01a7271c4a889ca81a302e4065c79b139902f6059807900ee02f406886a10d4a20b433a877a817b1a1405e89dd0f4a291205ec07900ee1a944f940b9819602e406580bd132e0b444bb8a52817b032c05c80d3019627041eb831d016602bc05a80bd1efd034e06580af12b62e44065807500e6284406a886d102a202c06940d5819627bc069c003132d032e79980cb0d8202cc3a180af016a01d4039879b129a27442ee881b020626ac4c089ef10da20544058b91138d032e06580d18f362772065c0cb12ee034406980d91e66035206cc07500ee26f41d989e281ab01d403b80d507662744168898081ab25fc1688a1881a7034406589ef0f3626aa068c97700f201dc43588f70faa1a943bd80b30ce619d451c40cf815e02d44d589c513a227bc2e1898081971e6c1eb80b3015e02d44bb89e309e2177406540af815e02ce4f3879b14a902be05780b281973ccc4e840b39e6602ca05fc7130882306a05ccf33146902ce4e8879b146902be05783df0dd602e400180b2817301e40398775077202fc05c8e38817f4c541dc40af80e601dc05783b911323792057c003017a02fc057867b1a9e1d0c1a581a106ee45943809294817f02bc34580bd019602bc0de85e9037619ec3bd874300ea01cc03b8d4f1c4e0d2c0d080bf03a2406c0008519022a409450886d7141d032e05789810f4a1a2c4c940af815e2604062c7a50d1a264a057c0b303760f6405783d9017e00fc03a807300ee031414d89c712ce26bc4f781e110d607b441e827d0185031633e847281871a343438a38815f02bc4c0879b132d02be05f803f022a02bc4d5879b138102fe0398077127224cc49b89ef10d620f44b1827d127a1a1449f40b99c924b1205ad2f9077102ce05e8d4e815f27644f740658e76153c2a5854d015e087c032802a80931dac001879f009100fe1ba803f0f521a34348867d055e11aa058c6c52751021e0438b60811302240624085821e3bbc04240af8052))) (q (ReplayFast.packedGroup 6 0x237c4278070800f00ec00380151e0a0036000819c800f001c1a240098f42001417840078172246c16b868f019e001c0698016800f00ec00280c707be01d2002c03b001e09fc18e88ff019e01a4002877707ae001c1a2805b001a00c401a400780760a94002c0050bc21dd401d86cd015e202400780b9123623fc06782d7168200145c880c2800b01a413f800f0172246c4618867109e246419c84c10076005c002802f000e034429f862b0c5a1e543d08b4902de4aa41da81130b8a17e40da82b507f212a4a358872800f001c00780ad1011001e00780b91236213c13f8005044e219c01d802f05ae23fc0678017029e19041a6810f0f2a2b7c0048d8e800b003c05c891b00d2237c002842f123e007a002c025000e1bdc01d800f00d20014056808d003217ac3668ed722023fac2a780a30056007c315873f0e76003c01d80ad0172246c013879d04221e7c652916b03f62862013c53704fe0c7400780b91236213c48c803b0e9e1ef4191879f010e491c06a806a804b003c05c891b00d2237c49d801f8f2a32ea00cc82300a1001e00780b912360b5c47f80cf002e053c05e400580d223fc01d86cd0c8200140128019004e007c23180071c8e03ac0378feb019a09bc8dc4007803e003c47f8069000a009c01d86410032118c0038399026608c418a92f721dd007e002801f004a17ac04c400580ae23fc067800f017224844468641000a10bc02380450052118c056808d0905011600780b91236237c48f82d711fe033c00b814f00d200ec7b080b91242223436680ad0bd61bdc046802b090a141410a4005801e02e448d82d711fe033c00b814f00d209fc42788df00761b3400281e9008a07d449d830701423272002c03b017602940c7800f067202e448d884f04fe23fc06780691c8e0e64121801700e6077400281d300ba023402a83290602023a02ac399000a033c19c9203229e03e402a405d83ba0e6402e81a4811f480c02ac055086610fc05a82ad23c101ce00788ff1c8e0e6401d809d014a028c05c891b019e09fc42788df067209c4047808d0462001402a81d300e6471c84991bf226a10cc21f82ad01f202d2039c05501ae0acc3df891f104a233c21f8b8f00e64ebc0ba914e817709fc18e88ff019e02ec2f785e70bd600d205dc03b11fe01a4366800f0172246c16b80cf002e053c3b58feb0dee3c7a034c00f0172246c13f806903d20d9a050c5eb22024512034c76b076e00ec36682f300d202840658f04814300ec17984651e0a148c05d88850d9a028206ac51b052a07ea01dc03b068903463a781f8807703447b5800301aa00ec019836d1d8500ee06a876b002a3c140dd87730d7600ec0928ec306da3daa06ac641123602e4347801a81a3034413f81ed1ed50346001819d0172246c42788df00661dac322871f064e3ad2038c36300e100263ca80091e0a04dc05c891b05ae1e840688951019e005c68f80d3829e030a068d1d30013102400440c58872033a05fc5e900860eda05bc31d03760812059c0fb00eb1b1c03a401380263bb2057c0390079029e0f6832c8113029c044868d19f100be18381e9005d029e4988cfa81131e5c67e400180022d5a040c00103a901fe0008cd480f7000407240798002190a03ac00106f5019e0008e9880bf00041a1405b800207c2029c00103bd01460008a86809b00041a5404b8002435a021c0011fb100fe0009262807b00043c540358ed6268402689f080371e8400d8b9101b2033c38280c30b4a00d4007856105e100d63a587511871006e0678705002e006c06185a5029e22c4491879500b630e43a8876e80371c14782819d0376000c00080cf0e0a3c140ce801516ae3c144a890110ed600ec428876f1236213c46f801b006a042c05f8679078500d66128bc11f2e2db2018c6c7014a010c2f783d1016d008621d807a803b10f406740179e4202bc34690c6802700040094009833a1c12000c0010922007403c80cf0012005a00ec2450001005e03a8052801300043a2874723d10006053801d019e008462880170efe000404487168003002402f801d019e00843a3815708fa005c72e8e5309ca49740b691370ca2000406840218102007670c8009002e1d143a3801d1e0e3cdc22e8e77083a0cec2608e3d16aa3a0c73280c51d7d007600b8f0718a209a400480cf08f63d34628801d0e123d5c7a28501082610bc3c0877f09ea036c01085851d060ac401a80751e3a08ec1178ebf1db207341858497033e3a7a010c2a118a1007602f80098042019c05380cf006200f403f8c510e8a1d1c00e86190a4614b422e803f0e12036c02887250e563d5c1588503054215cc2c4816100123cac0da8793041602ca00ec0a718a20a840108c5100fe00f4053801d0e1200c40258f570562019c16c84250322009c39280510dfe1e043c187470e921cac2c4823b1d7e05849c18f2b1cca06d43c98389050a06a471e404b819e00fe23e803e803b0084053807f18a21bfc00b87810e8a1e0c3a3877f08ba139420e84c102a22d5402580d1003a38f407782a928b103460698ebe8043029c067807f0a0a314400b87450f061d1c783802108ba10740b68deb0a46012c00e40679ea6005c78580a7019e00f403f8c510e8a1d1c23e8f3908ba13940b684c10a4639040338ec0806300c403c406780ce049a018cc510d1e) (q (ReplayFast.packedGroup 6 0xbc002800b0c5200cc061802d19b500ce003800b000a04ec018835905fa00bc009879b1b5601b40124029800a00a2018c797005e001409d800b006208e42bd4031800e030c00e8e7f11ca22c473a8028805f001409d802b009e00a2015c007018500a60098b9c8033006402a402780320242012c0191229008e00c87f8801b091400640218476003200fc2410019006e117800c8027004c006401986ea003200bc7971a4d001e09d8009000d0036006813b001211ca000c681000100566e2800080270e9400040118ce20002007c79b1bc100363d48000800f001c81c8b7108e1002e0028a2c801319f400040078002179450640058d1a00061bc8eed000240e477f854d08d900061db800b0026000c75a8f1f0f360014342806111660f9442b8009188e00040038031001e029a004ceed001200bc72d910b130600da005c0130006030c00d898700160094004802f0a721d5434283e5000a22a495687af222e18a4315803b1c521bb434f867721a6126c01a82491e5a32b4026878f0a0d00167768009005e001494e800d1ea9002e06180010022022429c801f0006261c009868507ca001c0f680771e9e002c2b240139e3e1a141f2868f003900362c88048800b04640224001876e000477680230085000600c8167002a38a41db800500820f941eb8777001a0a441248013005618ac4928eed000223e444d80270191003600c816700820f9400a8e29076e015c00b800d002600240138f1f00560a249579240802f0edc1eb8777002d003603b879b001900661db800507ae0f3c12483cd05f6395402083e5002a38a431587771dda0004009889b008e009c01584a1177100561db800500ae18dc52781d905ea0054145401791363bb200ac25f05c20c641eb83cf0582025c8c28039202d004600483b6801b003c4ff400980020042003ceed001217a41ec804b001a001c00b40098006012c00683e5002a02dc1db805903da00642f4805707b2014c714800913fe00cc31c8115009100262f480531c5206ec01080370c72382400487210cda071467840178bd2015c1ec803d005200fc39f892b002d00fe01483d9219900f6015803d07ca0004017403d9c5212841f280570bd201641ec87771e5a2314470803d0d9e00fc0108232801b015c35f800c80b300c402bc0bf1dd9011629c8564801f005408c800e801300240224055814e267c0f3404f8b4e033a00bc5d9002d01362598016807312d400b4029830a005a011c5dd002d004634283e480030edc77680291c52013400b804f0056004416e8039000208cc47288a1099614143158a3f116223749568eed1bea43ac01185f1032a3ed2027c0291c52013400b8039000208cc46e92ad1dda0de432086c50bce148c31385f112a23c7c6fa849b00c610741b8404d80523bb44108eed0716126c30685dd00720004714823311ca22844d8802a805300e4776837900522e0c015838b09361aec03c85510c1a3c042ee80cf1476189c0bb870107d2141425f892704c6434c01d40399dda0de4067842f087a0b3a014c02905de3c7a014c0170d76000477680031d6a00a408c8f55016e012c32488e710ae0c1c623802480533d3c875800b8c8e22cc38f8f5e80033bb41bc80cf0c82002c3b983b70d7600fc018803912a2000403c805b1e3e3d5400b8029052e04648758679115e045c01d400b876e38a40f48eed06f2033c01f80310d8e00e403c801705e60a7c15382490106002c015805b24ce02c2024c1bb006d00fe0f68296804714ec0cb400b8c561284492843b08cd0016179800b08020014005802307320482002c00b007e0f7c289870d0092008c0b1819300161b1c002801707be4c3407f925b146605cc9fd819f12060132024c00b007e03c40e4939b00cd002e0058eec80473bb4011800b007f1b1c140400b8eee002a011c03f0a46008c11e829d0532139a01fc6c70092019c005804f0a5214b401f81c107b600e423986610cb60164040805f02c9013e36380490502002e36383d7008600fc00540498eee01f44034005800a02ca008c0050021011e0028092808b0014042403b800a05aa01ac005185900ce00281108063001486e402f800a07ba015c0051e7d00a60028266804f00148424025800a323200fc00516f5006e0028d32803300146c34015800a302a007c0051699003600280951fa23ec2002c3450d0a0012004c54b002d001e02983b6800b1c1401d8005006601240068014800b0014063801b0172246c46f8007001e001401d8019001224ec324842f003d002601d8009004a1b1c4f2400983d2009c00d80b9123623cc46f8007001e152c00b873f0e761cdc3998009007618ac7e08925019e0924027923b042201ea013c00f000e00ec01286c7000a006469440258076003c39b827b000d007e3d0866d116d00662a5854d0e76006200dc007001e152c2a6873b000a00ec00a819d00331b040558064801f007c00c803b000a003c06383df000e190400d801501161b04794825d05d60a7a00fc007000a031c2f6803b07be02e448d88df00fe007c36382f30a7a47049fd80c1158a1eaa00fc0071a520d5c4c5891e803300ec002800f018e1dac37a835e801f07a4007803b000e02a40f48007033a02e448d88df0c9210bc6bd819d0172246c46f86450e3e213c001809e801f000c00a80b91236) (ReplayFast.packedGroup 3 0x9d8003001a00140008011000e003c6914007800a004400687a5002d00160048005001a002c3cd800680170054002879b0026002c0068dd918d600645784007800e3682002c009000a003400b4005801a00140048d228033045402782fd004900360038239002a002c09d8005001a007c00d8021005e00c4014802318c6312c08a801d0032427c8448f8501364242011c007005200c4006802f1046001409d823900160bf4016802b0186346c00e802700462de40288b2280570bf43cd8ddd00560454012c01d004900b6003800b05fa00a4018802f000a04ec11c802d1b3635fc08a80c5004900b600380290062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41810 : (runProg 6 (evenMask 217) (s41810,get4 s41810 0) p41810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h103 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s41810 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6893 u74 74),(R u1 Z4 1)⟩,⟨Z915,Z4548,(R Z7737 u108 108),Z915⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5410,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2418,Z5984,Z2418,Z2418⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3632,(R Z7063 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4790,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5513 u96 96),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 Z2703 116),Z6216,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3822,Z7259,(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z4940,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1993 7),(R Z5626 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2887 64),Z6512,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z631,(R Z4263 u96 96),Z7552,Z631⟩,⟨Z1404,Z5256,Z1404,Z1404⟩,⟨(R u99 Z2230 99),Z5741,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3205 126),(R Z6742 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z6926,(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z4639,Z7805,(R u84 Z998 84)⟩,⟨(R u65 Z1694 65),(R Z5430 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2484 80),(R Z6030 u74 74),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z291,Z3677,(R Z7128 u74 74),Z291⟩,⟨Z1125,Z4818,Z1125,Z1125⟩,⟨Z1879,(R Z5550 u127 127),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6280 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z493,Z3862,Z7320,Z493⟩,⟨Z1291,(R Z4986 u96 96),Z1291,Z1291⟩,⟨Z2069,(R Z5643 u96 96),Z2069,Z2069⟩,⟨(R u57 Z2947 57),Z6568,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4324,(R Z7593 u108 108),(R u80 Z681 80)⟩,⟨(R u84 Z1435 84),Z5313,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2254,(R Z5782 u127 127),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6766,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R Z6997 u108 108),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4707 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1729,Z5452,Z1729,Z1729⟩,⟨Z2560,Z6090,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z311 7),Z3733,(R (R Z7169 u74 74) u108 108),(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),Z4838,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,(R Z5588 u96 96),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6390,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4044,Z7344,(R (R Z544 u67 67) u79 79)⟩,⟨Z1349,(R Z5041 u127 127),Z1349,Z1349⟩,⟨(R u57 Z2097 57),Z5666,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),Z6654,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),(R Z4419 u127 127),Z7637,(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨Z1484,(R Z5341 u96 96),Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),Z5833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3581,(R Z7041 u74 74),(R Z165 u20 20)⟩,⟨Z1060,Z4739,Z1060,Z1060⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6148 u74 74),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3778,Z7221,(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z4874,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1961,(R Z5608 u96 96),Z1961,Z1961⟩,⟨Z2839,Z6452,Z2839,Z2839⟩⟩,⟨⟨(R u80 Z578 80),(R Z4203 u96 96),(R Z7384 u108 108),(R u80 Z578 80)⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨(R (R Z2157 u46 46) u58 58),Z5689,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4457 u96 96),(R Z7693 u108 108),(R u65 Z853 65)⟩,⟨(R Z1547 u96 96),Z5361,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2382 126),(R Z5867 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z6860,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R Z6898 u74 74),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),Z4563,(R Z7763 u108 108),(R Z938 u20 20)⟩,⟨Z1611,(R Z5416 u127 127),Z1611,Z1611⟩,⟨Z2426,Z5992,Z2426,Z2426⟩⟩,⟨⟨Z266,Z3639,(R (R Z7091 u74 74) u108 108),Z266⟩,⟨Z1106,Z4797,Z1106,Z1106⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5517 u96 96),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6232,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3830,Z7271,(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z4964,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,(R Z5630 u96 96),Z2033,Z2033⟩,⟨(R u116 Z2910 116),(R Z6520 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z646 u79 79),Z4276,Z7568,(R Z646 u79 79)⟩,⟨Z1413,Z5274,Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z5754,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3209 126),Z6748,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z6961,(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z4647 u127 127),(R Z7833 u108 108),(R u84 Z1002 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5434 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2509 57),Z6048,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3707,(R Z7139 u74 74),Z295⟩,⟨Z1129,(R Z4826 u96 96),Z1129,Z1129⟩,⟨Z1894,Z5561,Z1894,Z1894⟩,⟨Z2755,Z6352,Z2755,Z2755⟩⟩,⟨⟨Z514,Z3868,Z7324,Z514⟩,⟨(R (R Z1311 u30 30) u58 58),Z4992,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2073,(R Z5647 u96 96),Z2073,Z2073⟩,⟨(R u121 Z2951 121),Z6584,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z703 u74 74),(R Z4369 u96 96),Z7599,(R Z703 u74 74)⟩,⟨Z1447,Z5319,Z1447,Z1447⟩,⟨Z2258,Z5786,Z2258,Z2258⟩,⟨Z3317,Z6771,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,Z7010,(R u65 Z67 65)⟩,⟨Z1023,Z4716,Z1023,Z1023⟩,⟨Z1738,Z5466,Z1738,Z1738⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6108 u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3739,Z7179,(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4846,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,(R Z5592 u96 96),Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z6408,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z549,Z4064,(R Z7349 u108 108),Z549⟩,⟨Z1361,(R Z5053 u127 127),Z1361,Z1361⟩,⟨(R u121 Z2112 121),(R Z5671 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6664,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),(R Z4432 u96 96),Z7646,(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨Z1494,(R Z5345 u96 96),Z1494,Z1494⟩,⟨Z2323,(R Z5837 u127 127),Z2323,Z2323⟩,⟨Z3352,(R Z6825 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3593,(R Z7045 u74 74),(R u84 Z183 84)⟩,⟨Z1072,Z4772,Z1072,Z1072⟩,⟨(R u99 Z1799 99),Z5501,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2656 99),(R Z6168 u74 74),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3784,Z7227,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1207 u20 20),Z4887,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1966,(R Z5613 u96 96),Z1966,Z1966⟩,⟨Z2850,Z6470,Z2850,Z2850⟩⟩,⟨⟨Z602,Z4216,(R Z7392 u108 108),Z602⟩,⟨Z1388,(R Z5234 u127 127),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5700,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3069 u127 127),Z6725,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z864,(R Z4464 u96 96),Z7706,Z864⟩,⟨Z1556,Z5380,Z1556,Z1556⟩,⟨(R u126 Z2390 126),(R Z5872 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z6873,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,Z6906,(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z4587 u127 127),Z7782,(R u84 Z945 84)⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),Z6006,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩⟩,⟨⟨Z270,Z3661,(R (R Z7103 u74 74) u108 108),Z270⟩,⟨Z1112,Z4803,Z1112,Z1112⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5531 u127 127),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6252,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z453,Z3839,(R Z7287 u108 108),Z453⟩,⟨(R u121 Z1274 121),Z4971,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z5634 u96 96),Z2044,Z2044⟩,⟨(R u116 Z2917 116),Z6536,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z651 u79 79),Z4299,Z7582,(R Z651 u79 79)⟩,⟨(R Z1420 u20 20),Z5290,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2246,(R Z5767 u127 127),Z2246,Z2246⟩,⟨(R u64 Z3221 64),Z6753,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z6976,(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4663,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1713,(R Z5438 u96 96),Z1713,Z1713⟩,⟨(R u57 Z2521 57),Z6062,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3713,(R (R Z7148 u74 74) u108 108),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z4830 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1903,Z5570,Z1903,Z1903⟩,⟨Z2766,Z6362,Z2766,Z2766⟩⟩,⟨⟨Z519,Z3976,Z7331,Z519⟩,⟨(R Z1337 u74 74),Z5014,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2079 u103 103),(R (R Z5651 u96 96) u127 127),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2955 121),Z6600,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4392,Z7611,(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5325,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2262,Z5809,Z2262,Z2262⟩,⟨Z3321,Z6778,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R Z7023 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4725 u127 127),Z1046,Z1046⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨Z2613,(R Z6124 u74 74),Z2613,Z2613⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),Z3753,Z7185,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103)⟩,⟨(R u71 Z1175 71),Z4856,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,(R Z5598 u96 96),Z1951,Z1951⟩,⟨Z2825,Z6418,Z2825,Z2825⟩⟩,⟨⟨Z556,Z4084,Z7362,Z556⟩,⟨Z1370,Z5204,Z1370,Z1370⟩,⟨(R u121 Z2121 121),Z5677,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6688,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4443 u96 96),Z7661,(R u1 Z823 1)⟩,⟨Z1498,(R Z5349 u96 96),Z1498,Z1498⟩,⟨Z2336,Z5850,Z2336,Z2336⟩,⟨Z3359,Z6838,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z194,Z3606,(R Z7052 u74 74),Z194⟩,⟨Z1076,Z4782,Z1076,Z1076⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5505 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 Z2694 116),Z6184,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3801,(R Z7234 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1220 84),(R Z4897 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1973,(R Z5617 u96 96),Z1973,Z1973⟩,⟨Z2864,Z6484,Z2864,Z2864⟩⟩,⟨⟨Z611,Z4239,Z7506,Z611⟩,⟨Z1392,(R Z5239 u96 96),Z1392,Z1392⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5707 u127 127),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6731 u74 74),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z887 u20 20),Z4491,Z7718,(R Z887 u20 20)⟩,⟨Z1566,Z5388,Z1566,Z1566⟩,⟨Z2401,(R Z5960 u74 74),Z2401,Z2401⟩,⟨Z3418,(R Z6884 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z6919,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z4623,(R Z7787 u108 108),(R u84 Z952 84)⟩,⟨(R u1 Z1678 1),Z5426,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,(R Z6014 u108 108),Z2454,Z2454⟩⟩,⟨⟨Z286,Z3668,(R Z7117 u74 74),Z286⟩,⟨Z1119,Z4811,Z1119,Z1119⟩,⟨(R u116 Z1863 116),Z5543,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2735,Z6270,Z2735,Z2735⟩⟩,⟨⟨Z459,Z3858,Z7314,Z459⟩,⟨(R u121 Z1280 121),(R Z4981 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,(R Z5638 u96 96),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z6550,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4312 u127 127),Z7588,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u84 Z1428 84),Z5308,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2250,(R Z5773 u127 127),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6759,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z6987,(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z4683,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1723,(R (R Z5442 u96 96) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6080,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3725,(R Z7162 u74 74),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z4834 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1920 u103 103),Z5581,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,Z6378,Z2771,Z2771⟩⟩,⟨⟨Z535,(R Z3999 u96 96),Z7335,Z535⟩,⟨Z1341,(R Z5028 u127 127),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z5660,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6618,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 Z795 80),Z4408,Z7622,(R u80 Z795 80)⟩,⟨Z1475,Z5336,Z1475,Z1475⟩,⟨Z2268,Z5826,Z2268,Z2268⟩,⟨Z3325,(R Z6802 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z156,Z3572,(R Z7033 u108 108),Z156⟩,⟨Z1053,Z4734,Z1053,Z1053⟩,⟨Z1756,Z5484,Z1756,Z1756⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6132 u74 74),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3757,(R Z7211 u108 108),(R u7 Z338 7)⟩,⟨Z1196,Z4864,Z1196,Z1196⟩,⟨Z1955,(R Z5603 u96 96),Z1955,Z1955⟩,⟨Z2831,(R Z6434 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z566,Z4116,Z7367,Z566⟩,⟨Z1377,Z5214,Z1377,Z1377⟩,⟨(R u121 Z2128 121),Z5683,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R Z6700 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4451 u96 96),Z7677,(R u65 Z845 65)⟩,⟨(R u126 Z1536 126),Z5354,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2346,(R Z5856 u127 127),Z2346,Z2346⟩,⟨Z3378,Z6850,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,(R Z7057 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4786 u96 96),Z1088,Z1088⟩,⟨Z1829,(R Z5509 u96 96),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6196,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3808,Z7243,(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),(R Z4903 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u7 Z1981 7),(R Z5622 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6500,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z621,Z4248,Z7533,Z621⟩,⟨Z1397,(R Z5244 u96 96),Z1397,Z1397⟩,⟨(R Z2213 u35 35),Z5730,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3197 126),(R Z6737 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u84 Z901 84),Z4531,(R Z7723 u108 108),(R u84 Z901 84)⟩,⟨Z1578,Z5400,Z1578,Z1578⟩,⟨Z2412,Z5974,Z2412,Z2412⟩,⟨Z3425,(R Z6889 u74 74),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z6895 u74 74),(R u1 Z5 1)⟩,⟨Z917,(R Z4551 u127 127),(R Z7744 u108 108),Z917⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5411 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2420,Z5986,Z2420,Z2420⟩⟩,⟨⟨Z247,Z3633,(R (R Z7064 u74 74) u108 108),Z247⟩,⟨Z1103,Z4791,Z1103,Z1103⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5514 u96 96),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 Z2704 116),(R Z6218 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R Z7261 u108 108),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z4950,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),(R Z5627 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6514,Z2888,Z2888⟩⟩,⟨⟨Z632,Z4271,(R Z7553 u108 108),Z632⟩,⟨Z1406,Z5260,Z1406,Z1406⟩,⟨(R u99 Z2232 99),Z5748,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3206 126),(R Z6743 u74 74),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z6928 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z4643,Z7809,(R u84 Z999 84)⟩,⟨(R u65 Z1695 65),(R Z5431 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2489 80),(R Z6032 u74 74),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z292,Z3689,(R Z7131 u74 74),Z292⟩,⟨Z1126,Z4822,Z1126,Z1126⟩,⟨Z1885,Z5551,Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6284,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z499,Z3863,Z7321,Z499⟩,⟨Z1296,(R Z4988 u96 96),Z1296,Z1296⟩,⟨Z2070,(R Z5644 u96 96),Z2070,Z2070⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z686,Z4332,Z7594,Z686⟩,⟨Z1436,(R Z5314 u96 96),Z1436,Z1436⟩,⟨Z2255,Z5783,Z2255,Z2255⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6767,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7001,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4709,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6092,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3735,Z7175,(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z4839,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,(R Z5589 u96 96),Z1925,Z1925⟩,⟨(R u126 Z2809 126),Z6392,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4055,Z7345,(R (R Z545 u67 67) u79 79)⟩,⟨Z1350,Z5045,Z1350,Z1350⟩,⟨(R u57 Z2099 57),Z5668,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6656,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4420 u127 127),Z7638,(R u80 (R Z806 u79 79) 80)⟩,⟨Z1485,(R Z5342 u96 96),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5834 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,Z6818,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3585,(R Z7042 u74 74),(R Z166 u20 20)⟩,⟨Z1064,Z4741,Z1064,Z1064⟩,⟨Z1762,Z5496,Z1762,Z1762⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6152 u74 74),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3780,Z7222,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1204 u20 20),(R Z4875 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z1962,(R Z5609 u96 96),Z1962,Z1962⟩,⟨Z2842,Z6460,Z2842,Z2842⟩⟩,⟨⟨(R u80 Z589 80),Z4207,Z7385,(R u80 Z589 80)⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R (R Z2159 u46 46) u58 58),Z5691,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4459 u96 96),Z7697,(R u65 Z854 65)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R Z5868 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z6869,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R Z6900 u74 74),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z4567,Z7770,(R Z940 u20 20)⟩,⟨(R u64 Z1613 64),(R Z5417 u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2427,Z5994,Z2427,Z2427⟩⟩,⟨⟨Z267,Z3641,(R Z7094 u74 74),Z267⟩,⟨Z1107,(R Z4798 u127 127),Z1107,Z1107⟩,⟨(R u99 Z1848 99),(R Z5518 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2709 116),Z6240,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R Z436 u74 74),Z3833,Z7278,(R Z436 u74 74)⟩,⟨(R u121 Z1268 121),(R Z4965 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,(R (R Z5631 u96 96) u127 127),Z2036,Z2036⟩,⟨(R u116 Z2911 116),Z6522,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z647 u79 79),Z4283,Z7572,(R Z647 u79 79)⟩,⟨(R Z1415 u20 20),Z5275,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2243,Z5757,Z2243,Z2243⟩,⟨(R (R u126 Z3210 126) u128 128),Z6750,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3505,Z6965,(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4648 u127 127),(R Z7837 u108 108),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1703 65),(R Z5435 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z296,Z3708,(R (R Z7141 u74 74) u108 108),Z296⟩,⟨(R u7 Z1132 7),(R Z4827 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1895,Z5562,Z1895,Z1895⟩,⟨Z2757,Z6356,Z2757,Z2757⟩⟩,⟨⟨Z515,Z3875,Z7326,Z515⟩,⟨(R (R Z1313 u30 30) u58 58),Z5000,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2074,(R Z5648 u96 96),Z2074,Z2074⟩,⟨(R u121 Z2952 121),(R Z6586 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4371 u96 96),(R Z7601 u108 108),(R u7 Z716 7)⟩,⟨Z1461,Z5320,Z1461,Z1461⟩,⟨Z2259,(R Z5787 u127 127),Z2259,Z2259⟩,⟨Z3318,Z6773,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R Z7012 u108 108),(R u65 Z68 65)⟩,⟨Z1025,(R Z4719 u127 127),Z1025,Z1025⟩,⟨Z1743,Z5470,Z1743,Z1743⟩,⟨(R u116 Z2598 116),(R Z6114 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3741,Z7180,(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z4847,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5595 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6410,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z550,Z4068,Z7353,Z550⟩,⟨Z1363,(R Z5055 u127 127),Z1363,Z1363⟩,⟨(R u121 Z2115 121),Z5672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z811,(R Z4435 u96 96),Z7652,Z811⟩,⟨Z1495,(R Z5346 u96 96),Z1495,Z1495⟩,⟨Z2330,Z5841,Z2330,Z2330⟩,⟨Z3353,Z6828,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3594,(R Z7047 u74 74),(R u84 Z184 84)⟩,⟨Z1073,Z4774,Z1073,Z1073⟩,⟨(R u99 Z1805 99),(R Z5502 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2658 99),Z6172,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z366 71),Z3786,Z7230,(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z4891,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1969,(R Z5614 u96 96),Z1969,Z1969⟩,⟨Z2851,Z6472,Z2851,Z2851⟩⟩,⟨⟨Z603,Z4220,(R Z7394 u108 108),Z603⟩,⟨Z1389,(R Z5235 u96 96),Z1389,Z1389⟩,⟨(R (R Z2185 u74 74) u108 108),Z5703,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3071,Z6726,Z3071,Z3071⟩⟩,⟨⟨Z873,(R (R Z4467 u96 96) u127 127),Z7707,Z873⟩,⟨Z1557,(R Z5381 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2391 126),Z5954,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z6877,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,Z6911,(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z4588 u127 127),(R Z7783 u108 108),(R u84 Z947 84)⟩,⟨(R u1 Z1666 1),Z5422,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6008,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z271,Z3663,(R Z7108 u74 74),Z271⟩,⟨Z1114,Z4807,Z1114,Z1114⟩,⟨(R u116 Z1856 116),Z5532,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2713 116),Z6256,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z454,Z3840,(R Z7289 u108 108),Z454⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R Z5635 u96 96),Z2047,Z2047⟩,⟨Z2920,Z6538,Z2920,Z2920⟩⟩,⟨⟨Z652,Z4303,Z7583,Z652⟩,⟨(R u84 Z1422 84),(R Z5291 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,Z5768,Z2247,Z2247⟩,⟨Z3231,Z6754,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z6978 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z4668,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1715,(R Z5439 u96 96),Z1715,Z1715⟩,⟨(R u121 Z2538 121),Z6064,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3715,(R Z7158 u74 74),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R Z4831 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1905,(R Z5571 u127 127),Z1905,Z1905⟩,⟨Z2767,Z6364,Z2767,Z2767⟩⟩,⟨⟨Z522,Z3983,Z7332,Z522⟩,⟨(R Z1338 u74 74),Z5019,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2080 u103 103),(R (R Z5652 u96 96) u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2956 121),Z6608,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4396,Z7618,(R u7 Z723 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5326 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2264,(R Z5810 u127 127),Z2264,Z2264⟩,⟨Z3322,Z6798,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,Z7024,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z4727 u127 127),Z1047,Z1047⟩,⟨Z1751,Z5476,Z1751,Z1751⟩,⟨Z2626,(R Z6126 u74 74),Z2626,Z2626⟩⟩,⟨⟨Z334,Z3754,Z7187,Z334⟩,⟨Z1177,Z4857,Z1177,Z1177⟩,⟨Z1952,(R Z5599 u96 96),Z1952,Z1952⟩,⟨Z2826,Z6426,Z2826,Z2826⟩⟩,⟨⟨Z560,Z4099,Z7364,Z560⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z5678,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z6690 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4445 u96 96),Z7673,(R u1 Z825 1)⟩,⟨Z1499,(R Z5350 u96 96),Z1499,Z1499⟩,⟨Z2342,(R Z5851 u127 127),Z2342,Z2342⟩,⟨Z3372,Z6842,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3608,(R Z7054 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4783 u127 127),Z1077,Z1077⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5506,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6188,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3803,Z7237,(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),Z4898,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1974,(R Z5618 u96 96),Z1974,Z1974⟩,⟨(R (R Z2872 u103 103) u127 127),Z6492,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z615,Z4240,Z7516,Z615⟩,⟨Z1393,(R Z5240 u96 96),Z1393,Z1393⟩,⟨Z2189,Z5714,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6732 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z888 u20 20),Z4499,(R Z7719 u108 108),(R Z888 u20 20)⟩,⟨Z1569,Z5393,Z1569,Z1569⟩,⟨Z2402,Z5962,Z2402,Z2402⟩,⟨Z3420,(R Z6885 u74 74),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6920,(R u65 Z22 65)⟩,⟨Z961,Z4633,(R Z7791 u108 108),Z961⟩,⟨(R Z1680 u35 35),Z5427,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2459,(R Z6016 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z288,Z3670,(R Z7122 u74 74),Z288⟩,⟨Z1121,(R Z4812 u127 127),Z1121,Z1121⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨Z2738,Z6272,Z2738,Z2738⟩⟩,⟨⟨Z461,Z3859,Z7315,Z461⟩,⟨Z1282,(R Z4983 u96 96),Z1282,Z1282⟩,⟨Z2055,(R Z5640 u96 96),Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z6552,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4313,Z7589,(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),(R Z5309 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2251,Z5776,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6760 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,(R Z6988 u108 108),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4688,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1724,Z5444,Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6084,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3727,(R (R Z7163 u74 74) u108 108),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z4835 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1921 u103 103),(R Z5583 u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 Z2800 126),Z6380,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4012,Z7337,(R (R Z540 u67 67) u79 79)⟩,⟨Z1343,Z5034,Z1343,Z1343⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z797 80),Z4409,(R Z7627 u108 108),(R u80 Z797 80)⟩,⟨Z1476,Z5338,Z1476,Z1476⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨Z3326,Z6805,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3574,(R Z7037 u74 74),(R Z162 u20 20)⟩,⟨Z1054,Z4735,Z1054,Z1054⟩,⟨Z1757,Z5485,Z1757,Z1757⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z6136 u74 74),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,Z7215,(R u7 Z340 7)⟩,⟨Z1197,Z4865,Z1197,Z1197⟩,⟨Z1957,(R Z5605 u96 96),Z1957,Z1957⟩,⟨Z2836,(R Z6436 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R Z569 u16 16),(R Z4119 u127 127),Z7371,(R Z569 u16 16)⟩,⟨Z1378,Z5218,Z1378,Z1378⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z6708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4453 u96 96),(R Z7678 u108 108),(R u65 Z847 65)⟩,⟨(R u126 Z1544 126),Z5355,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨Z3380,(R Z6852 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3613,(R Z7059 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4787,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1831,(R Z5510 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2700 116),Z6200,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R Z7244 u108 108),(R u1 Z398 1)⟩,⟨Z1235,(R Z4936 u127 127),Z1235,Z1235⟩,⟨(R u7 Z1986 7),(R Z5623 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6502,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z623,(R Z4251 u127 127),Z7540,Z623⟩,⟨Z1398,(R Z5245 u96 96),Z1398,Z1398⟩,⟨(R Z2214 u35 35),(R Z5731 u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3198 126),(R Z6738 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u84 Z902 84),Z4539,(R Z7727 u108 108),(R u84 Z902 84)⟩,⟨Z1579,Z5401,Z1579,Z1579⟩,⟨Z2413,Z5976,Z2413,Z2413⟩,⟨Z3427,(R Z6890 u74 74),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z6896 u74 74),(R u1 Z6 1)⟩,⟨Z932,(R Z4552 u127 127),Z7754,Z932⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5414 u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2423,Z5988,Z2423,Z2423⟩⟩,⟨⟨Z259,Z3635,(R Z7067 u74 74),Z259⟩,⟨Z1104,Z4795,Z1104,Z1104⟩,⟨(R Z1844 u52 52),(R Z5515 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6220 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3824,Z7262,(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z4951 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,(R Z5628 u96 96),Z2030,Z2030⟩,⟨(R u64 Z2898 64),Z6516,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z635,Z4272,Z7556,Z635⟩,⟨Z1407,Z5266,Z1407,Z1407⟩,⟨(R u99 Z2233 99),Z5750,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3207 126),(R (R Z6744 u74 74) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6931,(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4644,(R Z7812 u108 108),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5432 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u80 Z2495 80),Z6036,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z293,Z3691,(R (R Z7133 u74 74) u108 108),Z293⟩,⟨Z1127,Z4824,Z1127,Z1127⟩,⟨Z1888,Z5556,Z1888,Z1888⟩,⟨(R Z2745 u61 61),Z6292,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z503,Z3864,Z7322,Z503⟩,⟨Z1302,(R Z4989 u96 96),Z1302,Z1302⟩,⟨Z2071,(R Z5645 u96 96),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6578,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4359,Z7596,(R u80 Z692 80)⟩,⟨(R u84 Z1440 84),Z5317,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2256,Z5784,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6768,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7003,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4711,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1735,Z5456,Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6100,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3737,Z7176,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z4842,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,(R Z5590 u96 96),Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z546,Z4059,Z7347,Z546⟩,⟨Z1355,(R Z5046 u127 127),Z1355,Z1355⟩,⟨(R u57 Z2100 57),Z5669,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6658 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),(R Z4427 u96 96),(R Z7639 u108 108),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨Z1487,(R Z5343 u96 96),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z5835,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3589,(R Z7043 u74 74),(R u84 Z181 84)⟩,⟨Z1067,Z4749,Z1067,Z1067⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨(R u99 Z2651 99),(R (R Z6154 u74 74) u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3782,(R Z7223 u108 108),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z4881,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,(R Z5610 u96 96),Z1963,Z1963⟩,⟨Z2848,Z6462,Z2848,Z2848⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4211,Z7387,(R (R Z596 u74 74) u108 108)⟩,⟨Z1386,Z5227,Z1386,Z1386⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5692 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4460 u96 96),Z7699,(R u65 Z856 65)⟩,⟨Z1554,Z5373,Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z5870 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z6870 u108 108),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3447,Z6904,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),Z4575,Z7771,(R Z942 u20 20)⟩,⟨(R u64 Z1615 64),(R Z5418 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2428,Z5996,Z2428,Z2428⟩⟩,⟨⟨Z268,Z3656,(R Z7097 u74 74),Z268⟩,⟨Z1108,Z4799,Z1108,Z1108⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z5519 u96 96),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6244,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z443,Z3835,(R Z7279 u108 108),Z443⟩,⟨(R u121 Z1270 121),(R Z4966 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,(R Z5632 u96 96),Z2041,Z2041⟩,⟨Z2914,Z6524,Z2914,Z2914⟩⟩,⟨⟨(R Z649 u79 79),Z4284,Z7578,(R Z649 u79 79)⟩,⟨(R Z1418 u20 20),(R Z5284 u127 127),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨(R u64 Z3219 64),Z6751,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z6966,Z35⟩,⟨(R u84 Z1004 84),Z4651,(R Z7839 u108 108),(R u84 Z1004 84)⟩,⟨(R u65 Z1704 65),(R Z5436 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6056,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z297,Z3710,(R Z7146 u74 74),Z297⟩,⟨(R u7 Z1135 7),(R Z4828 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1897,Z5563,Z1897,Z1897⟩,⟨Z2758,Z6358,Z2758,Z2758⟩⟩,⟨⟨Z517,Z3881,Z7327,Z517⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5001 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2076,(R (R Z5649 u96 96) u127 127),Z2076,Z2076⟩,⟨(R u121 Z2953 121),(R Z6588 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4372 u96 96),Z7606,(R u7 Z719 7)⟩,⟨Z1464,Z5323,Z1464,Z1464⟩,⟨Z2260,(R Z5788 u127 127),Z2260,Z2260⟩,⟨Z3319,Z6774,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7013,(R u65 Z71 65)⟩,⟨Z1032,(R Z4720 u127 127),Z1032,Z1032⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨(R u116 Z2602 116),(R Z6118 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3750,Z7182,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z4848 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5596 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6412,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z554,(R Z4071 u96 96),Z7356,Z554⟩,⟨Z1364,(R Z5056 u127 127),Z1364,Z1364⟩,⟨(R u121 Z2117 121),Z5673,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z6674 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4439 u96 96),Z7654,(R u1 Z814 1)⟩,⟨Z1496,(R Z5347 u96 96),Z1496,Z1496⟩,⟨Z2332,Z5847,Z2332,Z2332⟩,⟨Z3355,Z6833,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3595,(R Z7048 u74 74),(R u84 Z187 84)⟩,⟨Z1074,Z4776,Z1074,Z1074⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5503,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R u99 Z2659 99),Z6178,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z367 71),Z3787,Z7232,(R u71 Z367 71)⟩,⟨Z1212,Z4892,Z1212,Z1212⟩,⟨Z1971,(R Z5615 u96 96),Z1971,Z1971⟩,⟨Z2852,Z6476,Z2852,Z2852⟩⟩,⟨⟨Z606,Z4227,Z7491,Z606⟩,⟨Z1390,(R Z5236 u96 96),Z1390,Z1390⟩,⟨(R (R Z2186 u74 74) u108 108),Z5705,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u64 Z3090 64),(R Z6727 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z882,(R (R Z4468 u96 96) u127 127),(R Z7708 u108 108),Z882⟩,⟨Z1560,Z5382,Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z5956,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,(R Z6878 u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z6913 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z4607,Z7784,(R u84 Z948 84)⟩,⟨(R u1 Z1668 1),Z5423,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6010,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z272,Z3665,(R Z7112 u74 74),Z272⟩,⟨Z1116,Z4809,Z1116,Z1116⟩,⟨Z1857,Z5534,Z1857,Z1857⟩,⟨Z2719,Z6260,Z2719,Z2719⟩⟩,⟨⟨Z456,Z3841,Z7307,Z456⟩,⟨(R u121 Z1277 121),(R Z4978 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z5636 u96 96),Z2052,Z2052⟩,⟨(R u116 Z2923 116),Z6546,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z657,Z4308,(R Z7584 u108 108),Z657⟩,⟨Z1423,Z5296,Z1423,Z1423⟩,⟨Z2248,Z5770,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6756,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,Z6979,(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R Z4671 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1717,(R Z5440 u96 96),Z1717,Z1717⟩,⟨(R u121 Z2544 121),Z6068,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3716,(R (R Z7159 u74 74) u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z4832 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,(R Z5576 u127 127),Z1914,Z1914⟩,⟨Z2769,Z6368,Z2769,Z2769⟩⟩,⟨⟨Z523,Z3988,Z7333,Z523⟩,⟨(R Z1339 u74 74),(R Z5020 u127 127),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2081 u103 103),Z5653,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2957 121),Z6610,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4405,(R Z7619 u108 108),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5327 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2266,(R Z5816 u127 127),Z2266,Z2266⟩,⟨Z3323,Z6800,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,Z7026,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4731 u127 127),Z1049,Z1049⟩,⟨Z1753,Z5479,Z1753,Z1753⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6128 u74 74),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3755,Z7202,(R u7 Z335 7)⟩,⟨Z1182,Z4861,Z1182,Z1182⟩,⟨Z1953,(R Z5600 u96 96),Z1953,Z1953⟩,⟨Z2827,Z6428,Z2827,Z2827⟩⟩,⟨⟨Z561,Z4108,Z7365,Z561⟩,⟨Z1373,Z5208,Z1373,Z1373⟩,⟨(R u121 Z2125 121),(R Z5679 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R Z6692 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4447 u96 96),(R Z7674 u108 108),(R u65 Z840 65)⟩,⟨(R u126 Z1533 126),(R (R Z5351 u96 96) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2344,(R Z5852 u127 127),Z2344,Z2344⟩,⟨Z3373,(R Z6844 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,(R Z7055 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4784,Z1079,Z1079⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5507 u127 127),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u116 Z2697 116),Z6192,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z387,Z3805,Z7240,Z387⟩,⟨Z1224,Z4899,Z1224,Z1224⟩,⟨Z1975,(R Z5619 u96 96),Z1975,Z1975⟩,⟨(R Z2873 u127 127),Z6494,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z618,Z4243,Z7525,Z618⟩,⟨Z1394,(R Z5242 u96 96),Z1394,Z1394⟩,⟨Z2196,Z5715,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6735 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4515,Z7720,(R u84 Z891 84)⟩,⟨Z1574,Z5395,Z1574,Z1574⟩,⟨Z2404,Z5964,Z2404,Z2404⟩,⟨Z3422,(R Z6887 u74 74),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6921,(R u65 Z23 65)⟩,⟨(R Z969 u67 67),Z4635,Z7803,(R Z969 u67 67)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5428,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u64 Z2462 64),Z6020,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z289,Z3671,(R Z7123 u74 74),Z289⟩,⟨Z1123,(R Z4813 u96 96),Z1123,Z1123⟩,⟨Z1873,Z5547,Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),Z6276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z3860,(R Z7316 u108 108),Z462⟩,⟨Z1288,(R Z4984 u96 96),Z1288,Z1288⟩,⟨Z2067,(R Z5641 u96 96),Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R Z6554 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4316,Z7591,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1430,(R Z5311 u127 127),Z1430,Z1430⟩,⟨Z2252,Z5777,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6763,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z6992,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4691 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1726,Z5445,Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z6086 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3729,(R Z7166 u74 74),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z4836 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,(R Z5585 u127 127),Z1922,Z1922⟩,⟨(R u126 Z2803 126),Z6382,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4027,Z7338,(R (R Z541 u67 67) u79 79)⟩,⟨Z1346,(R Z5035 u127 127),Z1346,Z1346⟩,⟨(R u57 Z2091 57),Z5663,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z799 80),Z4411,(R Z7629 u108 108),(R u80 Z799 80)⟩,⟨Z1478,(R Z5339 u127 127),Z1478,Z1478⟩,⟨Z2310,Z5829,Z2310,Z2310⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z163,Z3575,(R Z7039 u74 74),Z163⟩,⟨Z1056,Z4737,Z1056,Z1056⟩,⟨Z1759,Z5486,Z1759,Z1759⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6138 u74 74),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3775,Z7216,(R u7 Z341 7)⟩,⟨Z1198,Z4866,Z1198,Z1198⟩,⟨Z1959,(R Z5606 u96 96),Z1959,Z1959⟩,⟨Z2837,Z6440,Z2837,Z2837⟩⟩,⟨⟨(R Z571 u16 16),(R Z4120 u127 127),Z7376,(R Z571 u16 16)⟩,⟨Z1379,(R Z5221 u127 127),Z1379,Z1379⟩,⟨Z2140,(R Z5686 u127 127),Z2140,Z2140⟩,⟨(R u57 Z3034 57),(R Z6713 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4455 u96 96),(R Z7682 u108 108),(R u65 Z849 65)⟩,⟨(R u126 Z1545 126),Z5356,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),(R Z5861 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3620,(R Z7060 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4788,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1833,(R Z5511 u96 96),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6210,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u1 Z404 1),Z3818,Z7251,(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),Z4937,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),(R (R Z5624 u96 96) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6504,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z624,(R Z4252 u127 127),(R Z7542 u108 108),Z624⟩,⟨Z1400,(R (R Z5246 u96 96) u127 127),Z1400,Z1400⟩,⟨(R u99 Z2226 99),Z5736,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3199 126),(R Z6739 u74 74),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u84 Z904 84),Z4543,Z7733,(R u84 Z904 84)⟩,⟨Z1590,(R Z5402 u127 127),Z1590,Z1590⟩,⟨Z2415,Z5978,Z2415,Z2415⟩,⟨Z3428,(R Z6891 u74 74),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R (R Z6897 u74 74) u108 108),(R u1 Z7 1)⟩,⟨Z935,Z4560,(R Z7755 u108 108),Z935⟩,⟨(R (R Z1605 u79 79) u127 127),Z5415,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2425,Z5990,Z2425,Z2425⟩⟩,⟨⟨Z263,Z3637,(R Z7089 u74 74),Z263⟩,⟨Z1105,Z4796,Z1105,Z1105⟩,⟨(R u99 Z1845 99),(R Z5516 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6224,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3825,Z7266,(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R Z4953 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2031,(R Z5629 u96 96),Z2031,Z2031⟩,⟨(R u116 Z2905 116),(R Z6518 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z644,Z4275,(R Z7561 u108 108),Z644⟩,⟨Z1410,Z5271,Z1410,Z1410⟩,⟨(R u99 Z2235 99),(R Z5752 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3208 126),(R Z6747 u74 74),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z6953,(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z4645 u127 127),(R Z7814 u108 108),(R u84 Z1001 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5433 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6040,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z294,Z3696,(R Z7137 u74 74),Z294⟩,⟨Z1128,(R Z4825 u127 127),Z1128,Z1128⟩,⟨Z1893,(R Z5558 u127 127),Z1893,Z1893⟩,⟨Z2749,Z6350,Z2749,Z2749⟩⟩,⟨⟨Z505,Z3866,Z7323,Z505⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4990 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2072,(R (R Z5646 u96 96) u127 127),Z2072,Z2072⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4368 u127 127),Z7597,(R u80 Z693 80)⟩,⟨(R Z1443 u96 96),Z5318,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2257,(R Z5785 u127 127),Z2257,Z2257⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6770,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R Z7005 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z4715,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1737,(R Z5463 u127 127),Z1737,Z1737⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6104 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3738,Z7177,(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4845,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,(R Z5591 u96 96),Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z548,Z4060,Z7348,Z548⟩,⟨Z1358,(R Z5050 u127 127),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z5670,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6660 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R Z4431 u96 96),Z7644,(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨Z1490,(R Z5344 u96 96),Z1490,Z1490⟩,⟨(R Z2321 u61 61),(R Z5836 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3591,(R Z7044 u74 74),Z182⟩,⟨Z1070,(R Z4750 u127 127),Z1070,Z1070⟩,⟨Z1764,(R Z5498 u127 127),Z1764,Z1764⟩,⟨(R u99 Z2655 99),(R Z6160 u74 74),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z364 71),Z3783,Z7226,(R u71 Z364 71)⟩,⟨Z1206,(R Z4882 u127 127),Z1206,Z1206⟩,⟨Z1965,(R Z5611 u96 96),Z1965,Z1965⟩,⟨Z2849,Z6464,Z2849,Z2849⟩⟩,⟨⟨Z599,Z4215,Z7391,Z599⟩,⟨Z1387,Z5231,Z1387,Z1387⟩,⟨(R (R Z2162 u46 46) u58 58),Z5696,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z859,(R Z4463 u96 96),(R Z7701 u108 108),Z859⟩,⟨Z1555,Z5375,Z1555,Z1555⟩,⟨(R u126 Z2388 126),(R Z5871 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z6871,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,Z6905,(R u1 Z15 1)⟩,⟨Z943,Z4579,(R Z7772 u108 108),Z943⟩,⟨(R u64 Z1624 64),Z5420,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5998,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨Z269,Z3658,(R Z7101 u74 74),Z269⟩,⟨Z1110,(R Z4800 u96 96),Z1110,Z1110⟩,⟨(R u99 Z1851 99),(R (R Z5520 u96 96) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6248,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z452,Z3837,Z7282,Z452⟩,⟨(R u121 Z1271 121),Z4969,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R Z5633 u96 96),Z2042,Z2042⟩,⟨(R u116 Z2916 116),Z6532,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z650,Z4291,Z7580,Z650⟩,⟨(R Z1419 u20 20),Z5288,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2245,(R Z5760 u127 127),Z2245,Z2245⟩,⟨(R u64 Z3220 64),Z6752,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R Z6967 u108 108),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4659,(R Z7850 u108 108),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1712,(R Z5437 u96 96),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6060,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z298,Z3712,(R Z7147 u74 74),Z298⟩,⟨(R u7 Z1137 7),(R Z4829 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,(R Z5565 u127 127),Z1902,Z1902⟩,⟨Z2761,Z6360,Z2761,Z2761⟩⟩,⟨⟨Z518,(R Z3922 u96 96),(R Z7328 u108 108),Z518⟩,⟨Z1336,Z5010,Z1336,Z1336⟩,⟨(R Z2078 u103 103),(R Z5650 u96 96),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2954 121),Z6592,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4383,Z7609,(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5324,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2261,Z5800,Z2261,Z2261⟩,⟨Z3320,(R Z6775 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3564,Z7022,(R Z87 u74 74)⟩,⟨Z1044,Z4724,Z1044,Z1044⟩,⟨Z1749,(R Z5472 u127 127),Z1749,Z1749⟩,⟨Z2611,(R Z6120 u74 74),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z325 71),Z3752,(R Z7184 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z4849,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5597 u96 96) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2821,Z6416,Z2821,Z2821⟩⟩,⟨⟨Z555,(R Z4072 u96 96),(R Z7358 u108 108),Z555⟩,⟨Z1367,Z5193,Z1367,Z1367⟩,⟨(R u121 Z2119 121),Z5676,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6680,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4440 u96 96),(R Z7656 u108 108),(R u1 Z817 1)⟩,⟨Z1497,(R Z5348 u96 96),Z1497,Z1497⟩,⟨Z2334,Z5848,Z2334,Z2334⟩,⟨Z3357,(R Z6835 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3596,(R (R Z7049 u74 74) u108 108),(R Z189 u67 67)⟩,⟨Z1075,Z4780,Z1075,Z1075⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5504,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u116 Z2693 116),Z6180,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3789,Z7233,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1215 84),Z4896,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1972,(R (R Z5616 u96 96) u127 127),Z1972,Z1972⟩,⟨Z2855,(R Z6480 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z609,Z4232,Z7495,Z609⟩,⟨Z1391,(R Z5238 u96 96),Z1391,Z1391⟩,⟨(R Z2187 u74 74),(R Z5706 u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6730,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z885 u20 20),Z4471,Z7709,(R Z885 u20 20)⟩,⟨Z1565,Z5387,Z1565,Z1565⟩,⟨(R u126 Z2394 126),(R Z5958 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,(R Z6880 u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z6916,(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z4619 u127 127),Z7786,(R u84 Z950 84)⟩,⟨(R u1 Z1677 1),Z5425,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6012,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z285,Z3666,(R (R Z7114 u74 74) u108 108),Z285⟩,⟨Z1118,Z4810,Z1118,Z1118⟩,⟨(R u116 Z1860 116),Z5538,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2732,Z6264,Z2732,Z2732⟩⟩,⟨⟨Z458,Z3854,Z7308,Z458⟩,⟨(R u121 Z1279 121),(R Z4979 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R (R Z5637 u96 96) u127 127),Z2053,Z2053⟩,⟨(R Z2928 u128 128),Z6548,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4311 u127 127),Z7587,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1424,(R Z5297 u127 127),Z1424,Z1424⟩,⟨Z2249,Z5772,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6758,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z6986,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4679,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1720,(R Z5441 u96 96),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6070,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3722,(R Z7160 u74 74),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4833 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1919 u103 103),(R Z5580 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2770,Z6370,Z2770,Z2770⟩⟩,⟨⟨Z529,Z3995,Z7334,Z529⟩,⟨(R Z1340 u74 74),Z5027,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u121 Z2959 121),(R Z6614 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z728 u16 16),Z4407,Z7620,(R Z728 u16 16)⟩,⟨Z1474,Z5330,Z1474,Z1474⟩,⟨Z2267,Z5821,Z2267,Z2267⟩,⟨Z3324,Z6801,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3570,(R Z7031 u108 108),Z141⟩,⟨Z1051,(R Z4732 u127 127),Z1051,Z1051⟩,⟨Z1755,(R Z5480 u127 127),Z1755,Z1755⟩,⟨(R Z2635 u52 52),(R Z6130 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3756,Z7209,(R u7 Z337 7)⟩,⟨Z1184,Z4862,Z1184,Z1184⟩,⟨Z1954,(R Z5601 u96 96),Z1954,Z1954⟩,⟨Z2830,Z6432,Z2830,Z2830⟩⟩,⟨⟨Z562,Z4111,(R Z7366 u108 108),Z562⟩,⟨Z1375,(R Z5209 u96 96),Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z6698 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4448 u96 96),Z7675,(R u65 Z843 65)⟩,⟨(R u126 Z1535 126),Z5353,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R Z7056 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4785,Z1082,Z1082⟩,⟨Z1818,(R Z5508 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2698 116),Z6194,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,Z7242,(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),(R Z4902 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1976,(R Z5621 u96 96),Z1976,Z1976⟩,⟨(R Z2874 u103 103),Z6496,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z620,Z4247,Z7531,Z620⟩,⟨Z1395,(R Z5243 u96 96),Z1395,Z1395⟩,⟨(R Z2210 u35 35),(R Z5716 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6736 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u84 Z892 84),Z4523,Z7722,(R u84 Z892 84)⟩,⟨Z1577,(R Z5396 u127 127),Z1577,Z1577⟩,⟨Z2407,Z5968,Z2407,Z2407⟩,⟨Z3424,(R Z6888 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z6923,(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z4636,(R Z7804 u108 108),(R u84 Z997 84)⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6028,Z2482,Z2482⟩⟩,⟨⟨Z290,Z3675,(R (R Z7124 u74 74) u108 108),Z290⟩,⟨Z1124,Z4816,Z1124,Z1124⟩,⟨Z1876,Z5549,Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6278 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z464,Z3861,Z7319,Z464⟩,⟨Z1290,(R Z4985 u96 96),Z1290,Z1290⟩,⟨Z2068,(R (R Z5642 u96 96) u127 127),Z2068,Z2068⟩,⟨(R u57 Z2946 57),Z6560,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4320 u96 96),Z7592,(R u80 Z680 80)⟩,⟨(R u84 Z1434 84),(R Z5312 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6765,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,Z6995,(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),Z4693,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1728,Z5447,Z1728,Z1728⟩,⟨Z2556,(R Z6088 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z310 7),Z3732,(R (R Z7167 u74 74) u108 108),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R (R Z4837 u96 96) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1923 u103 103),(R Z5586 u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 Z2806 126),(R Z6386 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4039,(R Z7339 u108 108),(R Z543 u67 67)⟩,⟨Z1347,Z5040,Z1347,Z1347⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z802 80),Z4416,Z7633,(R u80 Z802 80)⟩,⟨Z1481,(R Z5340 u96 96),Z1481,Z1481⟩,⟨(R (R Z2316 u46 46) u61 61),Z5832,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z6808,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3579,(R Z7040 u74 74),(R Z164 u20 20)⟩,⟨Z1058,(R Z4738 u96 96),Z1058,Z1058⟩,⟨Z1760,(R Z5487 u127 127),Z1760,Z1760⟩,⟨(R u116 Z2646 116),(R Z6146 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3776,Z7217,(R u7 Z344 7)⟩,⟨Z1202,(R Z4867 u127 127),Z1202,Z1202⟩,⟨Z1960,(R (R Z5607 u96 96) u127 127),Z1960,Z1960⟩,⟨Z2838,Z6448,Z2838,Z2838⟩⟩,⟨⟨(R u80 Z577 80),Z4197,Z7383,(R u80 Z577 80)⟩,⟨Z1381,(R Z5222 u96 96),Z1381,Z1381⟩,⟨Z2151,Z5687,Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z6714,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4456 u96 96),Z7691,(R u65 Z851 65)⟩,⟨(R u126 Z1546 126),Z5360,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R Z5862 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3627,(R Z7062 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4789,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1836,(R Z5512 u96 96),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6212,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u1 Z405 1),Z3821,(R Z7253 u108 108),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z4939 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1992 7),(R Z5625 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6510,Z2878,Z2878⟩⟩,⟨⟨Z625,Z4259,Z7543,Z625⟩,⟨Z1401,Z5248,Z1401,Z1401⟩,⟨Z2228,Z5740,Z2228,Z2228⟩,⟨(R u126 Z3204 126),(R Z6740 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u84 Z905 84),Z4547,Z7735,(R u84 Z905 84)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5407 u127 127),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2417,Z5980,Z2417,Z2417⟩,⟨Z3430,(R Z6892 u74 74),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41810 ok41810)
