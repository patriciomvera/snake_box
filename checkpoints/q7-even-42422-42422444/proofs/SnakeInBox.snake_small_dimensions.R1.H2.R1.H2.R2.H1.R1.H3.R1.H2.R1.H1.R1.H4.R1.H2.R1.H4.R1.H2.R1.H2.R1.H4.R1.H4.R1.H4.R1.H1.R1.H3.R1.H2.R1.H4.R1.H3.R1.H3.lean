import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s34886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 475147) (lf 7010483408616565243930) (lf 57349)) (node (lf 88858040197222780681601030) (lf 139654620758136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 1035944469373550644) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7305658325498614562824) (lf 2023651) (lf 2023651))) (node (node (lf 9740205152082650513412) (lf 139646432772107) (lf 7305658340891777351716) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 1035940071326973980) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1053952271081603130) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 1117018059967332363) (lf 7231952432688632627242) (lf 1319057)) (node (lf 17114325167) (lf 119852807700520) (lf 17114325167) (lf 17114325167)) (node (lf 1558295504352788506) (lf 8265096220299510841420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 675621315348185108) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 12214288438) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 963880277192015916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3162463) (lf 7453367392674450538516) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204357) (lf 15033524320) (lf 8191102050933888303130) (lf 1204357)) (node (lf 31338833174537) (lf 100059182366748) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679561) (lf 1144039658134208564) (lf 1679561) (lf 1679561)) (node (lf 7986798647) (lf 7453313342881852227592) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 136348770959412) (lf 7010591500505180471332) (lf 1155085)) (node (lf 34638307680295) (lf 1144031961552699420) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 1144039658134208570) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 720652913575460876) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 14362001436) (lf 909831583300042800) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1117004865827602472) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 9150566961834990714964) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 7010483405318030360596) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 15435874362) (lf 14966841503) (lf 14966841503)) (node (lf 1646791) (lf 1008923970718318636) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219142) (lf 7010429355525432049672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 7010456384819777716246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 100064886702108) (lf 738678303040503840) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 119852807651356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 9150485880549023481910) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264353848) (lf 8191327221019652587528) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 647185) (lf 963880280748900424) (lf 7010528451209908797478) (lf 647185)) (node (lf 105015642742935) (lf 100059182366760) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 8486457146985404858440) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 828739301008605196) (lf 3440925) (lf 3440925))) (node (node (lf 10256777044238822162438) (lf 14630469672) (lf 7305793459875714990136) (lf 10256777044238822162438)) (node (lf 97926681115943860034904130) (lf 1035951066443415592) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140202699612375) (lf 8634085150467459645526) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490121) (lf 6272640663966070390804) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 126457528238156) (lf 6644097059) (lf 6644097059)) (node (lf 50033081294923) (lf 900819985864507444) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876169) (lf 7969669054559328321544) (lf 1876169) (lf 1876169)) (node (lf 3506547) (lf 7453223278585886048278) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221798021) (lf 9328607272) (lf 909815090625511456) (lf 13221798021)) (node (lf 4228243499) (lf 123151745237020) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 8486511180285328752694) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 666609718046916620) (lf 1040505) (lf 1040505))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 7453340380972290916390) (lf 1433759)) (node (lf 16711622839) (lf 117653515960360) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 8412724213885960978504) (lf 136903762043081) (lf 136903762043081)) (node (lf 3457321) (lf 7453376395475658784780) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 15435874348) (lf 7453376422963449479230) (lf 85232590957989897410068490)) (node (lf 8412670172895966150788) (lf 123151745187884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179297) (lf 9372063002007264231514) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490133) (lf 828743699055116308) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478159274122) (lf 963880277192015924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 7305631303900850290696) (lf 69826438324327) (lf 69826438324327)) (node (lf 112159246352395) (lf 999881586956959766) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548869) (lf 13691314252) (lf 7969714100451206758426) (lf 548869)) (node (lf 127005338427555) (lf 3892641820) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695947) (lf 1026938369496236084) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 747672312316477448) (lf 1859763) (lf 1859763))) (node (node (lf 900799099506311300) (lf 119852807585799) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 12282388643) (lf 981901273039798300) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 963886874261880890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449))) (node (node (lf 3422724115) (lf 1117021358502264843) (lf 7453340383171314171946) (lf 3422724115)) (node (lf 1564857) (lf 918844280247222312) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 9150566957436944203852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 693635709696950292) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1053952271081603116) (lf 1646665) (lf 1646665)) (node (lf 195719848542276) (lf 630578717843881992) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342687) (lf 7453376399873705295892) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 15436144742) (lf 7969759136447480545306) (lf 1335431)) (node (lf 31339370061833) (lf 117653515894812) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679505) (lf 900819985864540214) (lf 1679505) (lf 1679505)) (node (lf 16712130775) (lf 7231979435594699227144) (lf 16712130775) (lf 16712130775))) (node (node (lf 42334217805837) (lf 981884783653765174) (lf 7969822192339821985828) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1144034160575987740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 7822338331533634011208) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7305649320498383061004) (lf 3162391) (lf 3162391))) (node (node (lf 10182981046450943836164) (lf 15435874332) (lf 999906875724562480) (lf 10182981046450943836164)) (node (lf 14161600707) (lf 1008922871206674472) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 9150593983432754987092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 116561655005256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512009) (lf 1008926169741606956) (lf 13490512009) (lf 13490512009)) (node (lf 15504007335) (lf 7969660047360073564168) (lf 15504007335) (lf 15504007335)) (node (lf 3506539) (lf 8191048005539336503318) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 123154631229468) (lf 7453223284083444187168) (lf 4630618117)) (node (lf 128654337392778) (lf 136347495333916) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 8265096208204882935862) (lf 14295916691) (lf 14295916691)) (node (lf 136905708208312) (lf 5903624713299868942348) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 81605370723245044590002182) (lf 954875280517398604) (lf 891803990382477350) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 117653515894824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 8043744296414825070664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 972854491231944716) (lf 3244321) (lf 3244321))) (node (node (lf 118209782145171) (lf 15704342568) (lf 882806689416904760) (lf 118209782145171)) (node (lf 117111747289283) (lf 1053967664244621352) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 9371981935014948159574) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260747) (lf 7231871355800711905300) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 981884780365135924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6125012661583527231496) (lf 1925227) (lf 1925227)) (node (lf 3408249) (lf 7305658333195195957270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 117656804573224) (lf 7969822190140798730272) (lf 188423)) (node (lf 7449600047) (lf 918844280247222300) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 8486529194683838267446) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 6272568601973985820684) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 1008923973604081750) (lf 7969876236634862157862) (lf 1187857)) (node (lf 1414164371814629418) (lf 136347495333928) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 9371954905720602493000) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260715) (lf 5682272796012252938260) (lf 3260715) (lf 3260715))) (node (node (lf 119857170497674) (lf 475188) (lf 972881980499361854) (lf 119857170497674)) (node (lf 56629748359235) (lf 139646432870444) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 909808493555744788) (lf 3424599) (lf 3424599))) (node (node (lf 11074289796) (lf 136354072559706) (lf 11074289796) (lf 11074289796)) (node (lf 1495237412451287052) (lf 1035937872303685684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503584176538450182222) (lf 6272631650169745866760) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 229387) (lf 8191183113528157863958) (lf 229387) (lf 229387))))) (node (node (node (node (lf 286731) (lf 14362402902) (lf 6789140494130157486106) (lf 286731)) (node (lf 1035927981061849222) (lf 119852807553052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1035947767908483124) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 828737101985349640) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 136347495268363) (lf 7969759141945038684196) (lf 106507)) (node (lf 1387139475112869924) (lf 1053958868151468060) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748119) (lf 1008923970718318650) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 327708) (lf 8191264189316566958122) (lf 10403094675)) (node (lf 12752191648) (lf 1008916274136809512) (lf 12752191648) (lf 12752191648)) (node (lf 120410617757850) (lf 9150621000632472748108) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277113) (lf 7305604288900155785236) (lf 3277113) (lf 3277113))) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 1117004865827602476) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848296484) (lf 7969624018563054534664) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 7969903248337021779988) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 16644104312) (lf 7305739400187512029210) (lf 1597579)) (node (lf 25841543503907) (lf 128649974349852) (lf 25841543503907) (lf 25841543503907)) (node (lf 1008919579920498832) (lf 7527172402059630149686) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114783927) (lf 7305793433487435923464) (lf 17114783927) (lf 17114783927))) (node (node (lf 81000834017453136398098442) (lf 1144014370239397942) (lf 7305793448880598712356) (lf 81000834017453136398098442)) (node (lf 105015777091751) (lf 1117015860944044060) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 8412634141893413404744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 7231871351402665394188) (lf 3293463) (lf 3293463))) (node (node (lf 116558232961156) (lf 360488) (lf 972888576092618800) (lf 116558232961156)) (node (lf 1613893) (lf 1144030862041055272) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 9371981933915436531796) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439))) (node (node (lf 15100813471) (lf 125357748158536) (lf 15100813471) (lf 15100813471)) (node (lf 14564270277) (lf 1144034160575987756) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 5903633718300100444168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 7231844335302459260950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 139647305891868) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 26941055082509) (lf 954863182198259740) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 9371900852629469298742) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 666609713886167052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433745) (lf 1117004865827602443) (lf 91266847473702) (lf 1433745)) (node (lf 9076653869361651826838) (lf 126450682658856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 9150548940839411433544) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227941) (lf 7453313345080875483148) (lf 3227941) (lf 3227941))) (node (node (lf 963870385950048390) (lf 12214255660) (lf 891813888671662136) (lf 963870385950048390)) (node (lf 125908377215173) (lf 1117021358502264872) (lf 125908377215173) (lf 125908377215173)) (node (lf 9371954918371161129118) (lf 8412724223781565628506) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440973) (lf 8191102047635353419796) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 109955995090996) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 7010456377123196321800) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539321) (lf 6789167513528898502678) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 123154631229480) (lf 7969876233336327274528) (lf 1237127)) (node (lf 104465350082726) (lf 1008916274136809500) (lf 104465350082726) (lf 104465350082726)) (node (lf 117112082825364) (lf 9372062982216054931510) (lf 117112082825364) (lf 117112082825364)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 1144031962425442390) (lf 7969903258232626429990) (lf 2214731785)) (node (lf 34638576148527) (lf 954863182198259752) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117012018962530504) (lf 9371972920119112007752) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3457325) (lf 675621311187435540) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 14362001460) (lf 909835983762571334) (lf 15944730714125)) (node (lf 56630151012419) (lf 1026920777309929516) (lf 56630151012419) (lf 56630151012419)) (node (lf 6913024035) (lf 9371999954911015813216) (lf 6913024035) (lf 6913024035)) (node (lf 3277145) (lf 7305739396888977145876) (lf 3277145) (lf 3277145))) (node (node (lf 125355399856260) (lf 136354475212896) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980293) (lf 963882476215304244) (lf 13758980293) (lf 13758980293)) (node (lf 110621361574202983892762670) (lf 7305649318299359805448) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1105964) (lf 7969849206241004863510) (lf 1105964) (lf 1105964))))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 6272640667264605274138) (lf 548899)) (node (lf 31338833174565) (lf 128649974317084) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695949) (lf 1035951066443415604) (lf 1695949) (lf 1695949)) (node (lf 8523800679) (lf 74774173057032) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 112159514787892) (lf 891802890870849572) (lf 1155211)) (node (lf 1499191) (lf 1008923970718318620) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1026943867054456890) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211535) (lf 7305631306099873546252) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 475164) (lf 891813885987192880) (lf 12013723795)) (node (lf 5033746499) (lf 1117002666804314152) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 8486466160781729382484) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473723) (lf 6051252713483388846100) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 14227767354) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 1026937269984591916) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 6051198663690790535176) (lf 15369543845) (lf 15369543845)) (node (lf 3359079) (lf 972858890755178516) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 17046683659) (lf 7453340374375221149722) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 109955995041820) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933443) (lf 8265042165009354391606) (lf 5704933443) (lf 5704933443)) (node (lf 9372063017957162926262) (lf 7969885227341442498568) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112159850864778) (lf 139646432919563) (lf 8191246171619522560036) (lf 112159850864778)) (node (lf 135802102669479) (lf 1117021358502264860) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 6789167508031340363788) (lf 3244315) (lf 3244315))) (node (node (lf 14228299908) (lf 13422362664) (lf 118754638495792) (lf 14228299908)) (node (lf 46734412161093) (lf 1053962166686400552) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862871) (lf 8412697199984778100822) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293511) (lf 7305649324896429572116) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 139651399532616) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 1144037459110920236) (lf 14564270217) (lf 14564270217)) (node (lf 2040039) (lf 6789077433839769534472) (lf 2040039) (lf 2040039)) (node (lf 3359091) (lf 6125057705276382412822) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 100064618266664) (lf 7305676353091263610912) (lf 11074117765)) (node (lf 3288719399) (lf 1035927976698888220) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 9150548930943806783542) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114775742) (lf 7305577262904345001996) (lf 17114775742) (lf 17114775742))) (node (node (lf 1695883) (lf 981901276328181844) (lf 7453313359374526644262) (lf 1695883)) (node (lf 66524279136309) (lf 100059182432296) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 8486484168583169130568) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260711) (lf 7231979437793722482700) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 14362001452) (lf 999900279728750648) (lf 50031738724379)) (node (lf 8412670172896167502018) (lf 112155286732844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018337) (lf 9150612001129799385178) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375445) (lf 7231889370199221420052) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 136347495383092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772434602) (lf 6051252706886319079432) (lf 15772434602) (lf 15772434602)) (node (lf 3383707) (lf 882787994900496406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 128651921014824) (lf 6272640672762163413028) (lf 40134926016521)) (node (lf 11215841098488869093392) (lf 1117002666804314140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 981894675969933370) (lf 48934106587159) (lf 48934106587159)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 1144034161448697946) (lf 828755793683021866) (lf 10805715085)) (node (lf 96114251522628260181950494) (lf 1053942375476805672) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909840411) (lf 9150639012831959007304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 7305586274501646270484) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 15435874356) (lf 8191327257303536304202) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 136347495383084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 9372063008604333998182) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 7453340371076686266388) (lf 3440987) (lf 3440987))) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 1144026463994478644) (lf 112713499443340) (lf 112713499443340)) (node (lf 811091) (lf 6272640657369000624136) (lf 811091) (lf 811091)) (node (lf 1138740) (lf 6051252716781923729434) (lf 1138740) (lf 1138740)))))) (node (node (node (node (node (lf 90117) (lf 1138746) (lf 7231844337501482516506) (lf 90117)) (node (lf 88859811084653856798556166) (lf 2953117724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1117009263874179124) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7453232278088559411208) (lf 2023635) (lf 2023635))) (node (node (lf 9740205152083120300038) (lf 116557292929068) (lf 7453232293481722200100) (lf 9740205152083120300038)) (node (lf 3959857203) (lf 1117004865827602460) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1117002666804314170) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7231817308207136849932) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 7453313361573549899818) (lf 1204243)) (node (lf 17114325151) (lf 125351036928040) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 9371900864724097204300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 6051225691885624573972) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 1008916274136809516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442787) (lf 5903588682303826657288) (lf 15772442787) (lf 15772442787)) (node (lf 3211615) (lf 7969876226739257507860) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335429) (lf 15301927012) (lf 6789167515727921758234) (lf 1335429)) (node (lf 31339370061861) (lf 109955994976284) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758963857) (lf 1144040757645852724) (lf 13758963857) (lf 13758963857)) (node (lf 7986667575) (lf 7969822176946659196936) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143965709) (lf 139646432870411) (lf 7231952429390097743908) (lf 42333143965709)) (node (lf 34638307581975) (lf 1008926169741606940) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1117019159478976570) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 6125057699778824273932) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 14630469660) (lf 891820483057057840) (lf 1220629)) (node (lf 14161584323) (lf 1144026463994478632) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 7231844334202947633172) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 16643981370) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 1026938369496236076) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 7231790284410349322248) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 7305604289999667413014) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 112159514787868) (lf 6789140497428692369440) (lf 4630585349)) (node (lf 95668988559498) (lf 123151745187868) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 9371846809433940754486) (lf 14430150867) (lf 14430150867)) (node (lf 16712130777) (lf 972852293685411848) (lf 16712130777) (lf 16712130777))) (node (node (lf 253963) (lf 981894679258415176) (lf 7231889380094826070054) (lf 253963)) (node (lf 135802505322663) (lf 3892674600) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 8634031099575349706824) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 882782497342357516) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044239291965446) (lf 15033172008) (lf 7453367412465659838520) (lf 10256777044239291965446)) (node (lf 97926090784102505085681668) (lf 1053965465221333032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 9150593984532266614870) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162443) (lf 747678905225494548) (lf 3162443) (lf 3162443))) (node (node (lf 6644129827) (lf 136353133035596) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 918834384642424884) (lf 50032947060803) (lf 50032947060803)) (node (lf 16711983305) (lf 8191029983444245594120) (lf 16711983305) (lf 16711983305)) (node (lf 3539315) (lf 8191093041535610290198) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7231862348606289805445) (lf 109960223064104) (lf 999887084515098656) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 125351036928028) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 8634085132875273601078) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040481) (lf 5682272791614206427148) (lf 1040481) (lf 1040481))) (node (node (lf 1695903) (lf 1117009265149542484) (lf 7969849215037097885734) (lf 1695903)) (node (lf 16644513974) (lf 119852807651368) (lf 16644513974) (lf 16644513974)) (node (lf 123709622493385) (lf 8486511190180933402696) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 7969885229540465754124) (lf 3162411) (lf 3162411))) (node (node (lf 86871821664394) (lf 16643981356) (lf 7969885257028256448574) (lf 86871821664394)) (node (lf 8412670172896167501956) (lf 125351036878892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101321377) (lf 8486529217773582450784) (lf 15101321377) (lf 15101321377)) (node (lf 3539285) (lf 855765297221992468) (lf 3539285) (lf 3539285))) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 981894675969933364) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 7453205256490795139080) (lf 61030076833871) (lf 61030076833871)) (node (lf 117656804573195) (lf 7305739397988488773654) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 155655) (lf 14228185172) (lf 6125057707475405668378) (lf 155655)) (node (lf 127005875298467) (lf 109955994943516) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695943) (lf 1117010363385823284) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 765686706665242632) (lf 1728691) (lf 1728691))) (node (node (lf 109960357789828) (lf 119856096297004) (lf 7231889378995314442276) (lf 109960357789828)) (node (lf 12282388627) (lf 1008922871206674460) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 1008922871206674490) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 693631315811188748) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 1117021359777448042) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 1564833) (lf 954873077803057192) (lf 1564833) (lf 1564833)) (node (lf 122060489244874) (lf 8412724216084984234060) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359031) (lf 6789095454835348815892) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1117002666804314156) (lf 48933166964805) (lf 48933166964805)) (node (lf 195719848542244) (lf 6789032397843495747592) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 7969885233938512265236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 15435874315) (lf 891797393312710682) (lf 1597575)) (node (lf 10920724719606218145828) (lf 119852807585820) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1843401) (lf 954863182198292534) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 7305766411889671651336) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 1008906381418037302) (lf 8191183121224739258404) (lf 80999653353768227677749252)) (node (lf 93696104703966975552176150) (lf 1026943867054456860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 7896125307828606435400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))) (node (node (lf 10182981059645083369476) (lf 15704342556) (lf 909835981346619440) (lf 10182981059645083369476)) (node (lf 15235342531) (lf 1026937269984591912) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 9371954912317672259668) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195205) (lf 8191075026037589147668) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884652048) (lf 117661166649416) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270277) (lf 1035947767908483116) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 8191020976244990836744) (lf 16577781959) (lf 16577781959)) (node (lf 3539307) (lf 6125039690877872898070) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 128652189450268) (lf 747685502295261216) (lf 2483200005)) (node (lf 26941055131685) (lf 139646432870428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 8412670160794827784246) (lf 14698602707) (lf 14698602707)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 1187979) (lf 963882479772155980) (lf 909818389160394790) (lf 1187979)) (node (lf 9076653869361651925158) (lf 119852807585832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 8265105225299742343240) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 7010591487311040937996) (lf 3277089) (lf 3277089))) (node (node (lf 118209782210711) (lf 16643981352) (lf 7453376419664914595896) (lf 118209782210711)) (node (lf 125908377182403) (lf 1144039658134208552) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918371161194702) (lf 9150639020528540401750) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293515) (lf 7305658332095684329492) (lf 3293515) (lf 3293515))) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1008906378532012084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 6272586614173472079880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7453232285785140805654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 119855827861544) (lf 8191183119025716002848) (lf 319495)) (node (lf 11745452199) (lf 954873077803057180) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708356) (lf 9150620988537844842550) (lf 118761551708356) (lf 118761551708356)) (node (lf 3187075) (lf 675616913140924428) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 8191237165519779430438) (lf 1140957193)) (node (lf 1414164371814629402) (lf 139646432870440) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9150593986187843240136) (lf 8486529204579442917448) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309867) (lf 5903633724897170210836) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 13422362676) (lf 8191327254005001420868) (lf 981871590588432522)) (node (lf 47834058006599) (lf 900819985864507436) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040483) (lf 8634112177562782056544) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 972858889278455828) (lf 3490135) (lf 3490135))) (node (node (lf 15302172834) (lf 139652607492186) (lf 15302172834) (lf 15302172834)) (node (lf 182524098199564) (lf 1117002666804314164) (lf 182524098199564) (lf 182524098199564)) (node (lf 13503516619794991923246) (lf 738665108900970504) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1138716) (lf 828744802190688278) (lf 1138716) (lf 1138716))))) (node (node (node (node (lf 548875) (lf 14362001419) (lf 7305649328194964455450) (lf 548875)) (node (lf 1035927981531652230) (lf 123151745089564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 1117012562409111604) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 891787497708060680) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 136348770959404) (lf 828752495148138532) (lf 221195)) (node (lf 1387139475112869908) (lf 1117009263874179100) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881991) (lf 1026938369496236090) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 6789122472035066576908) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 360476) (lf 909820590599782442) (lf 12013707411)) (node (lf 1597507) (lf 1026930672914726952) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 9150639015030982262860) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (node (lf 1477229061188665412) (lf 963886874261880876) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15369789637) (lf 5534689829625983565832) (lf 15369789637) (lf 15369789637)) (node (lf 3457381) (lf 8191264177221939052564) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 16643981323) (lf 7453313352777456877594) (lf 1335443)) (node (lf 32438747504683) (lf 136347495268380) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 7822320307239519846454) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7969876220142187741192) (lf 16577781975) (lf 16577781975))) (node (node (lf 79174300680324) (lf 109960491499578) (lf 7969876235535350530084) (lf 79174300680324)) (node (lf 105015777091735) (lf 1144037459110920220) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 8486421118188385828936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231))) (node (node (lf 14228299922) (lf 426024) (lf 999910174259494960) (lf 14228299922)) (node (lf 46734143692867) (lf 1026938369496236072) (lf 46734143692867) (lf 46734143692867)) (node (lf 140202833862875) (lf 9150639019429028773972) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211591) (lf 738671705970737172) (lf 3211591) (lf 3211591))) (node (node (lf 15100813457) (lf 126457259802696) (lf 15100813457) (lf 15100813457)) (node (lf 119310502109321) (lf 1026943867054456876) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108012517094375590) (lf 6051207670890045292552) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309935) (lf 7305631311597431685142) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 2953117707) (lf 7453232291282698944544) (lf 11074084997)) (node (lf 1351104630041640972) (lf 963870381587218460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 8265105215404137693238) (lf 14698569875) (lf 14698569875)) (node (lf 14093884494345342271550) (lf 6789068428839538032652) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 7010591501604692099110) (lf 1695889)) (node (lf 9076653868811560468630) (lf 128649974349864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 9371909869724328706120) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162407) (lf 7969822179145682452492) (lf 3162407) (lf 3162407))) (node (node (lf 963870386419851398) (lf 13422362668) (lf 7969903268128231079992) (lf 963870386419851398)) (node (lf 125908377247941) (lf 1144050653250650152) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918370892693662) (lf 8634085152666482901082) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457357) (lf 747678909386244116) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 123151745237044) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 7305604282303086018568) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 7010528442413815775254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 125351036780555) (lf 8191237162221244547104) (lf 1368199)) (node (lf 26941189365801) (lf 1026930672914726940) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761551593620) (lf 918844280247222330) (lf 118761551593620) (lf 118761551593620)) (node (lf 3285391) (lf 7969669056758351577100) (lf 3285391) (lf 3285391))) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 8191264187117543702566) (lf 3288473609)) (node (lf 69823216705591) (lf 1008906378532012072) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454570696) (lf 8634112164368642523208) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522861) (lf 6789077440436839301140) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 14630469684) (lf 8191327255104513048646) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 109955995090988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 7453313349478921994260) (lf 3342681) (lf 3342681))) (node (node (lf 15302172804) (lf 139653010145376) (lf 15302172804) (lf 15302172804)) (node (lf 13758980237) (lf 1008918473160097844) (lf 13758980237) (lf 13758980237)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947)) (node (lf 360459) (lf 8191210135125922136086) (lf 360459) (lf 360459))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 6789149501329412243482) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 136347495235612) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101190345) (lf 1117015860944044084) (lf 15101190345) (lf 15101190345)) (node (lf 8523800663) (lf 7010591485112017682440) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 123154631229492) (lf 909817289648767012) (lf 1269899)) (node (lf 34638441930791) (lf 1026938369496236060) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 1035951066443415610) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244303) (lf 7453205258689818394636) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 13422362652) (lf 909828284765110320) (lf 14161207443)) (node (lf 5570617411) (lf 1144024264971190312) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701915) (lf 8634040113371674230868) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 6125039689778361270292) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 14362001466) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125765) (lf 1035944469373550636) (lf 119310502125765) (lf 119310502125765)) (node (lf 125909249589412) (lf 6124985639985762959368) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408231) (lf 5903651740395191353366) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 17046790270) (lf 7969849208440028119066) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 112155286732828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 8412616117599299239990) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 112159649513604) (lf 139647305891898) (lf 8191327236412815376420) (lf 112159649513604)) (node (lf 105015642841255) (lf 1144042956669141020) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 8043735289215570313288) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 7010528436916257636364) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 13690830888) (lf 7305766438277950718008) (lf 1237015)) (node (lf 55530505183301) (lf 1117012562409111592) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 9150566962934502342742) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 7453223277486374420500) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 1646729) (lf 1144039658134208556) (lf 1646729) (lf 1646729)) (node (lf 1892553) (lf 7231799291609604079624) (lf 1892553) (lf 1892553)) (node (lf 3391859) (lf 6272631657866327261206) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 7453250305681208459296) (lf 13221601413)) (node (lf 4228259887) (lf 1116992771199516700) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 8265123229802647207990) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204243140798) (lf 7453151215494289850380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302663) (lf 1008922873824018516) (lf 7969822193439333613606) (lf 1302663)) (node (lf 66524279136297) (lf 109955995041832) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043093) (lf 8634058121173113978952) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309863) (lf 7453340366678639755276) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 14630469676) (lf 7305793463174249873470) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 116553870114860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338081) (lf 8634112174264247173210) (lf 6510338081) (lf 6510338081)) (node (lf 3391829) (lf 7305676346494193844244) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 139646432919604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772237994) (lf 6125039683181291503624) (lf 15772237994) (lf 15772237994)) (node (lf 3408255) (lf 891795194289455126) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061023700435124228) (lf 128652189450280) (lf 747687701318516772) (lf 9740061023700435124228)) (node (lf 1369121227842879504) (lf 1144024264971190300) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775721031) (lf 1008916274136809530) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 6272586616372495335436) (lf 3514795) (lf 3514795))) (node (node (lf 1187981) (lf 1026943867054456843) (lf 909820588183650346) (lf 1187981)) (node (lf 12819292335) (lf 1116992771199516712) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275530) (lf 9371999941716876279880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 7453160227091591118868) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 15704342580) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 139646432919596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 9372063010803357253738) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 7969849205141493235732) (lf 3473755) (lf 3473755))) (node (node (lf 30239724199971) (lf 139653412798566) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 963886874261880884) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 747672308155727880) (lf 811059) (lf 811059)) (node (lf 12214919222) (lf 6125039693076896153626) (lf 12214919222) (lf 12214919222)))))) (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 7305631313796454940698) (lf 155653)) (node (lf 88859811120685952419553286) (lf 3489988636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1144030862041055284) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7969741112153366380552) (lf 2023603) (lf 2023603))) (node (node (lf 79174032212100) (lf 117656804573228) (lf 7969741127546529169444) (lf 79174032212100)) (node (lf 3959873587) (lf 1144026463994478620) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1144024264971190330) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227913) (lf 7305604284502109274124) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 7969822195638356869162) (lf 1543675923)) (node (lf 140200551833759) (lf 128649974464552) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 8265105227498765598796) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 6125012668180596998164) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 112162400469046) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 1026930672914726956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8634112179769926238370) (lf 6051162634893771505672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 8191237155624174780436) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 15301640203) (lf 7010528444612839030810) (lf 1597573)) (node (lf 26940786647049) (lf 112155286667292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1843405) (lf 1117021358502264884) (lf 1843405) (lf 1843405)) (node (lf 17114800375) (lf 8191183105831576469512) (lf 17114800375) (lf 17114800375))) (node (node (lf 24740957888517) (lf 918834388870463542) (lf 7305739405685070168100) (lf 24740957888517)) (node (lf 65425170161703) (lf 1035947767908483100) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 1117021358502264890) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 6789140486433576091660) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 15033171996) (lf 909834881834975280) (lf 46732801187861)) (node (lf 15235326147) (lf 963886874261880872) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 8486511196778003169364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 7305631310497920057364) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777233) (lf 17046683706) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564270279) (lf 1117010363385823276) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 7305577260705321746440) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 7453178242589612261398) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 117657073008668) (lf 7010501426313609642016) (lf 1409392645)) (node (lf 1053937981793255562) (lf 125351036878876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 8265060179407863906358) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 5534689831825006821388) (lf 16712130745) (lf 16712130745))) (node (node (lf 385055) (lf 1008916277022687304) (lf 7453250308979743342630) (lf 385055)) (node (lf 135802505322647) (lf 109955994976296) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 9150539933640156676168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 891789696731316236) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546408279781031942) (lf 15301640232) (lf 7969876246530466807864) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 1117015860944044072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 8634103164865969160278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195211) (lf 6789149498030877360148) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 139651667968076) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 954863182198259764) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040009) (lf 5903651732698609958920) (lf 2040009) (lf 2040009)) (node (lf 3252619) (lf 747680004737122326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 112159514787880) (lf 7305739403486046912544) (lf 1105927)) (node (lf 4228243495) (lf 136347495383068) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 9150593966940080570422) (lf 119311307530389) (lf 119311307530389)) (node (lf 991329) (lf 5903633720499123699724) (lf 991329) (lf 991329))) (node (node (lf 1695919) (lf 1144030862913814612) (lf 7305793449980110340134) (lf 1695919)) (node (lf 34638576050203) (lf 123151745187880) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 8634085142770878251080) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 909804097925365772) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 17046683692) (lf 8191246185913173721150) (lf 981871590588432522)) (node (lf 1630279) (lf 126450682724396) (lf 1630279) (lf 1630279)) (node (lf 15101272225) (lf 8634103170363527299168) (lf 15101272225) (lf 15101272225)) (node (lf 3359063) (lf 882786895388868628) (lf 3359063) (lf 3359063))) (node (node (lf 88255274414891845003001860) (lf 123159932829786) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 1008916274136809524) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 7969714090555602108424) (lf 61030076833839) (lf 61030076833839)) (node (lf 229383) (lf 7453313350578433622038) (lf 229383) (lf 229383))))) (node (node (node (node (lf 286727) (lf 14227767307) (lf 6272631660065350516762) (lf 286727)) (node (lf 819750800901554310) (lf 112155286634524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1827023) (lf 1008926169741606964) (lf 1827023) (lf 1827023)) (node (lf 135255098540210) (lf 6789167505832317108232) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 109960827576454) (lf 125353386082348) (lf 7305676355290286866468) (lf 109960827576454)) (node (lf 100067571941522) (lf 1026937269984591900) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610110882003) (lf 1026937269984591930) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765))) (node (node (lf 3422740499) (lf 1144042957541720170) (lf 7453376411968333201450) (lf 3422740499)) (node (lf 12819308705) (lf 963880277192015912) (lf 12819308705) (lf 12819308705)) (node (lf 122060489244826) (lf 8486511192379956658252) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408183) (lf 7010456383720266088468) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1144024264971190316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 7305541231908302716936) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 8191246162823429537812) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 15436177510) (lf 909811792090628122) (lf 1204363)) (node (lf 10920724715757726105608) (lf 123151745122332) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15101141137) (lf 963870381587251254) (lf 15101141137) (lf 15101141137)) (node (lf 17114783975) (lf 7453340364479616499720) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000833945388945089052676) (lf 1026920777309929483) (lf 828752498772082724) (lf 81000833945388945089052676)) (node (lf 101717107957927) (lf 1035951066443415580) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 8043699260418551283784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927))) (node (node (lf 10182981059645553156100) (lf 16643981340) (lf 972886377069330480) (lf 10182981059645553156100)) (node (lf 14161633475) (lf 1035944469373550632) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 9371972926716181774420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 720657311621971988) (lf 3227973) (lf 3227973))) (node (node (lf 1297089471455674384) (lf 119860189937736) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1646789) (lf 1053962166686400556) (lf 1646789) (lf 1646789)) (node (lf 15503777959) (lf 666607519023661064) (lf 15503777959) (lf 15503777959)) (node (lf 3162479) (lf 720658406972850198) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 136347495137291) (lf 6789149504627947126816) (lf 4630683653)) (node (lf 26941055131661) (lf 900819985864507420) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 8486457137089800208438) (lf 14430134467) (lf 14430134467)) (node (lf 8523735103) (lf 6124985642184786214924) (lf 8523735103) (lf 8523735103))) (node (node (lf 1187975) (lf 981896878281670732) (lf 972868784883105830) (lf 1187975)) (node (lf 9076653869361651925142) (lf 123151745122344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 8486466154184659615816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293473) (lf 7231952416195958210572) (lf 3293473) (lf 3293473))) (node (node (lf 819742003734659206) (lf 17046683688) (lf 7969885253729721565240) (lf 819742003734659206)) (node (lf 117111747322053) (lf 1117019159478976552) (lf 117111747322053) (lf 117111747322053)) (node (lf 8265145767599913156766) (lf 9371999949413457674326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342667) (lf 7453232284685629177876) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1026920777309929524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 693629112627183624) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 7969741119849947774998) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 119856096297000) (lf 7453340377673756033056) (lf 581639)) (node (lf 12819226795) (lf 963880277192015900) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 9371981917422762115126) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195139) (lf 6789077436038792790028) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 1053959969877868630) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 1414162721943142426) (lf 100059450884136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008925627905638600) (lf 8634103157169387765832) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326251) (lf 6051207677487115059220) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236565) (lf 13690830900) (lf 972885279034245188) (lf 18143888236565)) (node (lf 56630151028807) (lf 954863182198259756) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 9371981940512506298464) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 999880487445331988) (lf 3178841) (lf 3178841))) (node (node (lf 125355399856260) (lf 125359358771296) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495237412451287052) (lf 1144024264971190324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503584176538449985582) (lf 6789140484234552836104) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 1105960) (lf 7305766419586253045782) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 7453223280784909303834) (lf 286739)) (node (lf 8486322024707295297670) (lf 125351036780572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214409) (lf 1144034160575987764) (lf 13893214409) (lf 13893214409)) (node (lf 8121147479) (lf 909801896485978120) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 139647305891884) (lf 855774093315014692) (lf 352267)) (node (lf 1387137825643986964) (lf 1144030862041055260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 1117010363385823290) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 7010483400919983849484) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 426012) (lf 855785088431358000) (lf 14161191059)) (node (lf 4765294659) (lf 1035937872303685672) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7969687075554907602964) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (node (lf 12101460469257547055112) (lf 981901273039798316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369789605) (lf 5682263782215928414216) (lf 15369789605) (lf 15369789605)) (node (lf 3506533) (lf 909808495971876884) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 16644137080) (lf 7969822186842263846938) (lf 1597587)) (node (lf 58827831877675) (lf 139646432804892) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 882780301137838088) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 125351036928011) (lf 8191237164420267802660) (lf 918813498284261508)) (node (lf 135802505339063) (lf 1117019159478976540) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 8633995070778330677320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 7453232280287582666764) (lf 3162395) (lf 3162395))) (node (node (lf 116558232961156) (lf 12214255656) (lf 111058056986672) (lf 116558232961156)) (node (lf 46734412128323) (lf 1117010363385823272) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195679) (lf 9371999948313946046548) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 6789140490831622602772) (lf 3227975) (lf 3227975))) (node (node (lf 123156108132496) (lf 128656283091016) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490495625) (lf 1035951066443415596) (lf 13490495625) (lf 13490495625)) (node (lf 1892581) (lf 6124994647185017716744) (lf 1892581) (lf 1892581)) (node (lf 3342703) (lf 7453205264187376533526) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 9328492584) (lf 7969741125347505913888) (lf 13221568645)) (node (lf 1433647) (lf 1008906378532012060) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 8412679167994082541622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310257855) (lf 7010429357724455305228) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302667) (lf 1144026464867303500) (lf 7231952430489609371686) (lf 1302667)) (node (lf 1515577) (lf 136347495268392) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987481672) (lf 8265123239698251857992) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211559) (lf 8191183108030599725068) (lf 3211559) (lf 3211559))) (node (node (lf 7896026205551422750854) (lf 13690830892) (lf 8191264197013148352568) (lf 7896026205551422750854)) (node (lf 125907840311429) (lf 100059182432300) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371950412022486253726) (lf 9150593986731289870426) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490125) (lf 765693303735009300) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 139652204838996) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 125351036928052) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 7453178234893030866952) (lf 129207851638955) (lf 129207851638955)) (node (lf 3219847) (lf 7453250300183650320406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 125353654517800) (lf 7453376406470775062560) (lf 1630343)) (node (lf 26941055115281) (lf 1035937872303685660) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 954873077803057210) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8191029985643268849676) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1053962168901124186) (lf 8191327237512327004198) (lf 3288604689)) (node (lf 11732412989545260630046) (lf 1026920777309929512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117015867454554312) (lf 9150620998433449492552) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178801) (lf 7010438369321756573716) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635348) (lf 15033172020) (lf 972886378545872966) (lf 1279039888305635348)) (node (lf 98531217785703672605851654) (lf 116553870164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 9150639028225121796196) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 7969822183543728963604) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1026932871938015284) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7969732104954111623176) (lf 974931) (lf 974931)) (node (lf 1138732) (lf 8191246163922941165590) (lf 1138732) (lf 1138732))))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 7453232287984164061210) (lf 1106053)) (node (lf 31339370061863) (lf 139646432772124) (lf 31339370061863) (lf 31339370061863)) (node (lf 1843407) (lf 1144037459110920244) (lf 1843407) (lf 1843407)) (node (lf 8523800631) (lf 7231952413996934955016) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 125351036878859) (lf 972867685371478052) (lf 1400971)) (node (lf 34638441930775) (lf 1053959967663112220) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 1053965465221333050) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 7969714092754625363980) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 13690830876) (lf 972878680487821360) (lf 12013756563)) (node (lf 6644359235) (lf 954875276826345512) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701911) (lf 9150548947436481200212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 6272613642368306118676) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 15033172026) (lf 12819095703) (lf 12819095703)) (node (lf 13490512069) (lf 1053958868151468076) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 666607514862911496) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 6051225692985136201750) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 9060024348) (lf 7969876230037792391194) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 116553870114844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 8486403093894271664182) (lf 6107619411) (lf 6107619411)) (node (lf 8121147481) (lf 7969903241739952013320) (lf 8121147481) (lf 8121147481))) (node (node (lf 253969) (lf 954873077803057159) (lf 765703199339659302) (lf 253969)) (node (lf 105015642841239) (lf 1144050653250650140) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 8265096218100487585864) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 14227767336) (lf 7969849224932702535736) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 1144034160575987752) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862863) (lf 8412724221582542372950) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408201) (lf 7969732111551181389844) (lf 3408201) (lf 3408201))) (node (node (lf 2886000675) (lf 117661435084876) (lf 2886000675) (lf 2886000675)) (node (lf 14564270217) (lf 1117021358502264876) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 7305586267904576503816) (lf 16711999689) (lf 16711999689)) (node (lf 3424627) (lf 738672805482364950) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 100064886702120) (lf 882793492458635296) (lf 11074183301)) (node (lf 7449485359) (lf 109955995090972) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 9150566945342316298294) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114579134) (lf 7969660049559096819724) (lf 17114579134) (lf 17114579134))) (node (node (lf 1433735) (lf 1008922874092453972) (lf 8191183122324250886182) (lf 1433735)) (node (lf 66524279119913) (lf 112155286732840) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509769) (lf 9150566955237920948296) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326247) (lf 7969849200743446724620) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 15033172012) (lf 7453367415764194721854) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 117653515960364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288929) (lf 9150621008329054142554) (lf 6510288929) (lf 6510288929)) (node (lf 3424597) (lf 7453250299084138692628) (lf 3424597) (lf 3424597))) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 918844280247222324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 720650710391455752) (lf 129207784521898) (lf 129207784521898)) (node (lf 3178881) (lf 909809593067372566) (lf 3178881) (lf 3178881)))) (node (node (node (lf 9740205138888510980100) (lf 136347495235595) (lf 6789149506826970382372) (lf 9740205138888510980100)) (node (lf 1369121227842846736) (lf 963882476215304220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232775720983) (lf 1026930672914726970) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 693631311650439180) (lf 3547567) (lf 3547567))) (node (node (lf 10805715081) (lf 1053965467436007520) (lf 972870983906361386) (lf 10805715081)) (node (lf 12819292319) (lf 109955995090984) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224275482) (lf 9372062992111659581512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 16643981364) (lf 2214846487) (lf 2214846487)) (node (lf 127008023060679) (lf 918844280247222316) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 8191210134026410508308) (lf 3490139) (lf 3490139))) (node (node (lf 56628540137507) (lf 136355146301546) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 1008922871206674484) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 6789149491433807593480) (lf 679987) (lf 679987)) (node (lf 12214951990) (lf 6272613645666841002010) (lf 12214951990) (lf 12214951990)))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 7453205266386399789082) (lf 286725)) (node (lf 88859811120685952352403462) (lf 100059182333980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1008923970718318644) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 900799099506311300) (lf 117657073008684) (lf 6789167521225479897124) (lf 900799099506311300)) (node (lf 3959840803) (lf 963886874261880860) (lf 3959840803) (lf 3959840803)) (node (lf 65426780905495) (lf 1117004865827602490) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 8191183124523274141738) (lf 1812111379)) (node (lf 1144019320927797406) (lf 136347495383080) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245001371) (lf 9150548943038434689100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 6272586620770541846548) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1035937872303685676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 882786898207604756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 15301959780) (lf 7453250302382673575962) (lf 1204359)) (node (lf 31338833158153) (lf 116553870049308) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101173905) (lf 1144050653250650164) (lf 15101173905) (lf 15101173905)) (node (lf 16712130791) (lf 828737105609293832) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143932933) (lf 963870384875814966) (lf 7453313358275015016484) (lf 42333143932933)) (node (lf 93696104730989123407855654) (lf 1117012562409111580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 1144050653250650170) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227925) (lf 7231862344203410636812) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931262867980292) (lf 15301640220) (lf 972885277557686320) (lf 10182836931262867980292)) (node (lf 13624729795) (lf 981901273039798312) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 8634085149367948017748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935))) (node (node (lf 1297054836638056464) (lf 112163608428616) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 119310502125705) (lf 1144031961552699436) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007367) (lf 7453151213295266594824) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 7969687076654419230742) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 119856096296988) (lf 7305649331493499338784) (lf 2483134469)) (node (lf 128654538793098) (lf 126450682724380) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 7896161326730020814902) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 5682263784414951669772) (lf 16711884985) (lf 16711884985))) (node (node (lf 647199) (lf 1117002668079775816) (lf 828753594659766310) (lf 647199)) (node (lf 135801968320663) (lf 112155286667304) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 9371900862525073948744) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 909804095509233676) (lf 3211553) (lf 3211553))) (node (node (lf 100615985488019) (lf 15435874344) (lf 8191237175415384080440) (lf 100615985488019)) (node (lf 117111478853827) (lf 1144037459110920232) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202699612319) (lf 9150621006130030886998) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244363) (lf 7010510426915794632724) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 963870381587218484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750920) (lf 6051225685288554807304) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375481) (lf 6789149499130388987926) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 116557292929064) (lf 7453313356075991760928) (lf 73735)) (node (lf 7449468967) (lf 139646432919580) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 9371954895824997842998) (lf 117112149942421) (lf 117112149942421)) (node (lf 211114689232992) (lf 6124994649384040972300) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 7600842271574581133446) (lf 981902375839809622) (lf 7453367402570055188518) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 126450682724392) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 9150593976835685220424) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244331) (lf 8191327223218675843084) (lf 3244331) (lf 3244331))) (node (node (lf 119857371897994) (lf 12214255668) (lf 8191327250706466537534) (lf 119857371897994)) (node (lf 47833655337027) (lf 136347495333932) (lf 47833655337027) (lf 47833655337027)) (node (lf 123709958062240) (lf 9150612004428334268512) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408215) (lf 891794094777827348) (lf 3408215) (lf 3408215))) (node (node (lf 88255274414894044026257412) (lf 125358956118106) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 182524098199620) (lf 1026930672914726964) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324303) (lf 6125057697579801018376) (lf 69826438324303) (lf 69826438324303)) (node (lf 1105948) (lf 7969822184643240591382) (lf 1105948) (lf 1105948))))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 738675004505620506) (lf 155659)) (node (lf 1035923583015338118) (lf 117653515862044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1026940568519524404) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 109960827576452) (lf 128651921014828) (lf 7453250307880231714852) (lf 109960827576452)) (node (lf 31339638464533) (lf 1035944469373550620) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1144030862041055290) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 1144050654123114616) (lf 7969903260431649685546) (lf 10134659219)) (node (lf 1515681) (lf 981894675969933352) (lf 1515681) (lf 1515681)) (node (lf 122060489179290) (lf 9371954907919625748556) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522871) (lf 7231817312605183361044) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 954875276826345516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 7453115184498247565320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 891794097462362132) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 15704612970) (lf 972862187813339162) (lf 1335435)) (node (lf 1400875) (lf 125351036813340) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 1008906378532044854) (lf 1843345) (lf 1843345)) (node (lf 17114783959) (lf 7969849198544423469064) (lf 17114783959) (lf 17114783959))) (node (node (lf 81000834017446539126980612) (lf 1053942377691824182) (lf 7453340379872779288612) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 1053965465221333020) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 8265060189303468556360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 6789149493632830849036) (lf 3277079) (lf 3277079))) (node (node (lf 10000416900) (lf 17046683676) (lf 999907975236206640) (lf 10000416900)) (node (lf 15235375299) (lf 1117009263874179112) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342661) (lf 6125057704176870785044) (lf 3342661) (lf 3342661))) (node (node (lf 1297089471455658000) (lf 123158724870216) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13490495625) (lf 1117012562409111596) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 5682272789415183171592) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260783) (lf 6789122477532624715798) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9463472261) (lf 136348770959388) (lf 7231871362397781671968) (lf 9463472261)) (node (lf 24741897609229) (lf 918834384642424860) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 9150539923744552026166) (lf 14430134419) (lf 14430134419)) (node (lf 8523604031) (lf 6272559594774731063308) (lf 8523604031) (lf 8523604031))) (node (node (lf 1302673) (lf 1053954472319729740) (lf 999890383049981990) (lf 1302673)) (node (lf 9076626847213796245654) (lf 125351036813352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498068) (lf 8634040106774604464200) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195173) (lf 7305739392490930634764) (lf 3195173) (lf 3195173))) (node (node (lf 963857191810515078) (lf 426028) (lf 8191246182614638837816) (lf 963857191810515078)) (node (lf 125907840344261) (lf 1144040757645852712) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371954918371161194654) (lf 9372062999808240975958) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391821) (lf 7969741118750436147220) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 1035927976698888244) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098538) (lf 6789095448238279049224) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 8191102048734865047574) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 123154362794024) (lf 7305793446681575456800) (lf 1122439)) (node (lf 12819226791) (lf 981894675969933340) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 9150639002936354357302) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 7231799293808627335180) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 1117010364661170262) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 1564735) (lf 900819985864507432) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 9150611991234194735176) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375405) (lf 6272568606372032331796) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 14227767348) (lf 8191264204709729747014) (lf 18143888236557)) (node (lf 56630687899719) (lf 1008906378532012076) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3227993) (lf 81371242823700) (lf 3227993) (lf 3227993))) (node (node (lf 125355399856260) (lf 128657893703776) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524098150412) (lf 954875276826345524) (lf 182524098150412) (lf 182524098150412)) (node (lf 13503584176538181550126) (lf 7231862342004387381256) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1138728) (lf 7453340372176197894166) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 548883) (lf 14630838362) (lf 8191093043734633545754) (lf 548883)) (node (lf 26940786663461) (lf 126450682626076) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190349) (lf 1026943867054456884) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 972852292208689160) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 100064886702132) (lf 882795691481890852) (lf 614411)) (node (lf 1387139475112755220) (lf 981902372551442460) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804250415303) (lf 1117012562409111610) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162383) (lf 7231844329804901122060) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 12214255644) (lf 882806686598234160) (lf 10403111059)) (node (lf 5033730115) (lf 1053952271081603112) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 8265105231896812109908) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 8191048004439824875540) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 13422362682) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061188648968) (lf 1008922871206674476) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 8191327227616722354196) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 17046757502) (lf 8191183115727181119514) (lf 1597603)) (node (lf 58827831894059) (lf 100059182432284) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 8043681236124437119030) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7453376393276635529224) (lf 16577650871) (lf 16577650871))) (node (node (lf 918813498284261508) (lf 136347495383051) (lf 7969885242734605287460) (lf 918813498284261508)) (node (lf 101717107859607) (lf 1144040757645852700) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 9150503904843137646664) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7969741114352389636108) (lf 3195163) (lf 3195163))) (node (node (lf 116558232961156) (lf 475176) (lf 999917870841004080) (lf 116558232961156)) (node (lf 55531042021443) (lf 1026940568519524392) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 9372062998708729348180) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 7231862348601457147924) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 1777865) (lf 1053965465221333036) (lf 1777865) (lf 1777865)) (node (lf 16711999717) (lf 675614714117668872) (lf 16711999717) (lf 16711999717)) (node (lf 3482023) (lf 8191075027137100775446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 9328558120) (lf 8191102054232423186464) (lf 10000375941)) (node (lf 3288719403) (lf 1026920777309929500) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8486466144289054965814) (lf 1744981) (lf 1744981)) (node (lf 17114775774) (lf 7231790286609372577804) (lf 17114775774) (lf 17114775774))) (node (node (lf 1433739) (lf 963886877818667092) (lf 7305739406784581795878) (lf 1433739)) (node (lf 31339772813353) (lf 139646432804904) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 8412697192288196706376) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 828739304632549388) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 14227767340) (lf 8191327247407931654200) (lf 1269787)) (node (lf 125908377182341) (lf 109955995041836) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 9371954915616207143002) (lf 1843297) (lf 1843297)) (node (lf 3539277) (lf 6789167512429386874900) (lf 3539277) (lf 3539277))) (node (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 128649974464564) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772434634) (lf 7969687068957837836296) (lf 15772434634) (lf 15772434634)) (node (lf 3416479) (lf 828744798566744086) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 126452897726504) (lf 972865487824945184) (lf 1122313)) (node (lf 11215841098488869093392) (lf 1053952271081603100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 963880277192015930) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 6051225687487578062860) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 972868786359828518) (lf 9731940489)) (node (lf 11732696719070832476190) (lf 1035927976698888232) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1794139) (lf 9371981927318366765128) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7231799298206673846292) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 15301640244) (lf 999907976310145094) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 123151745237036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789635) (lf 9372063007504822370404) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 7305766418486741418004) (lf 3391835) (lf 3391835))) (node (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931085) (lf 1117004865827602484) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899)) (node (lf 1105972) (lf 972859990266806294) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1138821) (lf 15033171979) (lf 7969741122048971030554) (lf 1138821)) (node (lf 26940786663433) (lf 3490021404) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101173961) (lf 1035953265466703924) (lf 15101173961) (lf 15101173961)) (node (lf 7986798679) (lf 7305739390291907379208) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 136347495333899) (lf 999889283538354212) (lf 1663115)) (node (lf 31339772698647) (lf 1117010363385823260) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 1144037459110920250) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293455) (lf 8191075021639542636556) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 14227767324) (lf 101162452189232) (lf 14161240211)) (node (lf 13356277955) (lf 1026932871938015272) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 9371909876321398472788) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162431) (lf 6789122476433113088020) (lf 3162431) (lf 3162431))) (node (node (lf 14966579351) (lf 15301640250) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 1144030862041055276) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 6789068426640514777096) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 6125012669280108625942) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 9328459804) (lf 6125057710773940551712) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 117653515960348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 8633977046484216512566) (lf 6107586627) (lf 6107586627)) (node (lf 8120901689) (lf 8191264170624869285896) (lf 8120901689) (lf 8120901689))) (node (node (lf 385041) (lf 954873081494143048) (lf 6789167522324991524902) (lf 385041)) (node (lf 100617327796375) (lf 3490021416) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 8412670170690432434248) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326235) (lf 7969759128750899150860) (lf 3326235) (lf 3326235))) (node (node (lf 10256777031044682629126) (lf 14362001448) (lf 855785091652632632) (lf 10256777031044682629126)) (node (lf 55531042086981) (lf 1026943867054456872) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 8486511197877514797142) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457353) (lf 8191093040436098662420) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 125358016593996) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1144050653250650156) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 7453160220494521352200) (lf 2040037) (lf 2040037)) (node (lf 3473779) (lf 7231862349700968775702) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221666949) (lf 9060171816) (lf 891800691847594016) (lf 13221666949)) (node (lf 3154468903) (lf 119852807700508) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 8412724203990356328502) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204243140798) (lf 8191020978444014092300) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 828753598283710502) (lf 1695879)) (node (lf 1405189058262908968) (lf 116553870114856) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 136904298930391) (lf 9371927884122838220872) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 7969876222341210996748) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897477251082) (lf 15301640236) (lf 7969876249829001691198) (lf 85232590957989897477251082)) (node (lf 8412670170696942895236) (lf 119852807651372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321433) (lf 9150639022727563657306) (lf 15101321433) (lf 15101321433)) (node (lf 3473749) (lf 7969759133148945661972) (lf 3473749) (lf 3473749))) (node (node (lf 55528894308389) (lf 128657222615126) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058123378647646346) (lf 954873077803057204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207784521898) (lf 6789122469836043321352) (lf 129207784521898) (lf 129207784521898)) (node (lf 1105931) (lf 972859988790083606) (lf 1105931) (lf 1105931)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959400) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1008918473160097820) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1035937872303685690) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 6789095450437302304780) (lf 3383707) (lf 3383707))) (node (node (lf 1187977) (lf 1117015861950873696) (lf 7010591503803715354666) (lf 1187977)) (node (lf 17114325175) (lf 116553870164008) (lf 17114325175) (lf 17114325175)) (node (lf 1558297154224209946) (lf 7896161338824648720460) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 8191029990041315360788) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 17046683700) (lf 4228128799) (lf 4228128799)) (node (lf 7896134315035445444742) (lf 954873077803057196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 7305793440084505690132) (lf 3539291) (lf 3539291))) (node (node (lf 56628540203047) (lf 139653681234026) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 1026937269984591924) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 7231871349203642138632) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1105978) (lf 6789122479731647971354) (lf 1105978) (lf 1105978)))))))
set_option maxRecDepth 524288 in
private def p34886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7604f83dca5eb019c06486970fa61a0403f8007242d4bce328852ca5e305643f5524f8192493c09f473581921a5c34d87d30f8a1a0439a807d00120dca1f0c09f07c14bbe94381aca5db10342aa52eb8546489a974c241002a056a973c03d015d1a7e064869f25cb1e1c3d985eea5c74a1437351bf843e46fc90a52e181921a6c942807ea5bf16b41c246a18d42032296ec067027d4b6e2e583cca5a3033c06a92d0a5b30a64106529f8d2e032290bd217040546fe8df827c8f771f5c3dd85fe8db74a7c36d52d780ba04ba96ac0670436010403d52d385ca0bd2968c3f701694b3e078821f04b2489a930c6510bdd489e03392610f0e1b6c1008015000e489a930c0670d121ac4930524da49a0812391c7b10e4548b6064922d03594b3692886b8a463006c06492310cd94b2e3c386eaa59301c40cf8495029d1cb63e2872ca433043c90c473b8e4e1cea963c66114f54b168fc9294a4d749ac06452c380b24b060e381e8a57f1a6406452bda50e069a91fc1c5247d4aee02e81c503d14ae603380eb015601f495bd2850d214ad6085813c84770b9411d52b38cca33a2958c43d0a2e13f2380c7d70e011c563eb8714a55f494436452ad85de49fa955c7b10dd14aa603792a780a24802952c23d254702ac950c6eb253f1e1c34a529d93a2049449546e18f6e1b82948d2911af5496606780db24b119ee33d87608eef1f5c3bb529b8d3e03223adc7d70eb54a661418292a52f0a0c1755273837a49cc90a529585060a42949c199060d4a463328d70a51f03e492246a58d4a1f54341467781ee19da907c0cf01aa483a946c15924fd4866038819d243149fe141927e8dc71f4c37151cd80a64732945c06f01fe0eec04652898f8a1b5a943c6c9250b1f14342528382da069a93dc06b043e49ea940c0690192493c0a2527f852247bc17547138fb21c4a93ec6e524b609e293dc03f00f51c0638082908d1f1f5434752798b1648762ff921d0f1949de02c80b2a4eb025403581bd24ca49ce11e86d524e31f54372524da49a1b5a937c06b24c949b60bd816f019202b4935c6970fa61a32923c0ef0da7094413c46778132013c05946758e76032433b86a08cd71b4c36d866b0cea1a0439c9246a4d31a6c0645247a48e01fa933c7c50e6949960de8202a4c70c64241837a8ce301a4079822901921a5c34d866b0ce21a04356926180f6001409e525f80a6466a92ec0ab04ee1a3c92dc7d50ded49660288084a37301448dc5257813e495620480e6a4a7493c064524ba4960322928c7c50d59493e356924d8f8a1a6a925c69d236a04f2924c0c90d3e09ec37ec6750df9491e0048374a48b026490746a98fa61aa2921c069008203c4920c07b242303249088680a47f09bc03982b1041948f63d886baa4770e641ae5223a4461b4a91cc183027948de13782cea46b1f4c36952338faa1ada398c7d30e6148c63ea8698a45f1b140d4522da4221b120b3c09b02cd48ae07b8084a453043c0a646fb834e19ce36586730df609f2357c6af0f621b62913c13d00f6489635492238fa61a02910c6c7243f1f54352521d8fb21ee20f9c09d03e546be04f91aea43719d436d47a38fae1e8a90cc2b30299485e36d80c90cea1a7a0f9c26d048d07ae0f5802303e50ece1d9808a82d7026c0b55215837a08020b5c11702d5484e13b80c90dea48463e98696a41f015c059520d8cc22b5a905c0cf01a20c1a904c07304de0714106408b80de022a903c07304de07141075205804a00dc0f4520380aa4632900c0fd010947fe04d816a8e1f0d34235467d8cfa1c3a8f7d1ef0e2547f626d8648a3f7073c0e8860c8cf719ec3e7417582b205d28fcc7c923ef1f5c38051f58c3e0dbc24451f38c560b8432451f1839200e2385c7d90e1547be3ec86fea3db10dc22e47bd8f7a17fa3aec7cb0eb91dd631286588cff19fc3ba84faa3d713f4175877d8efa1e2c38d51e988b613ec8f3c75923cb1f643ba476982b20bb233cc489078a1da427d86790ef1478e27e85ff0ef21f2c3de51e189121d643b2c7d90ec9477e2c2860ca3bb1b04381c7cb0e05161601980350b09476e1368242a3b309ac12251d78976475621a845aa3a7008401a835aa3a3071c12151cf894a127409051cd80de0ef404551cb822604ba8cbc327232d472604f840f064e0f828e3c10f025d47162d3860ca38704bc01981eea38309e48dfc6d30fa61bd238fc7d30e3d46f606980e3036946ee03a83810c660dfa8dcc06f01fa021a8dbc737236b1ec435751b38702072e2d385ab0c1907260e481cb0c1912b631984ad00ea103c1c051b180ea103c1bf51af88220f828d6c6250c52152a8d5c64709e946a620691a7832a15328d2c0fd234706440da51a181fa466a8cfc0fd00de0ecc04347818fa61e028cec10f0261466e03783bb011146663128648a31701bc8c55197813e103c1ec44b38966180c2565195895e12b43199192a313027c1909188a327102c2a7c07507320c7c1c0454b8a9e038c2a55191832a158c2068550a31f01bc20583a30701463603780ff23170ebc043518987e210241ec518788160e8c1bf5185839a090a2e8c3c50ba11e3e3eb878ea3070f14280441b883610b40734165823e05928c0c447089200e28bfc1cd04d608528bdc4bf22f545f68be8c350996314a8bec4c1098630e28bdc36f0725) (ReplayFast.packedGroup 6 0x6f4035809504b601c417282410dca1f5434c86f721e61adc087814d02a238dc079821f1c7f096c13e4e37833e043c02b818504b6378c71f80f50192100c71b8499094204c4968846aa1e7096c04a81bd05ca090437287d50d321b9c3e286d70d0a19bc0c2806b020e49d40b68de301e6087c01f80c924ca006c03f83fb0b3a0c4c1b48389070241d235bc25b012a06f417282410dca1f5437b8da701e6087c13e451f812a096c0388e03203a414c079818505ca1adc7a6810f029a033c0cf90f30a3e1f54372932a8a3f019c34c86c70e42032417b851f03591ade0b686b7034d4c8e96c8520a63303cc93d52d983224966038814d00424c9a5ebd29d17ad02ce04c80b2a2c314840389161205a432c87d8093030a0b9413281bd04821bac3c386bd24563b1c92d92a320c205bc93a810724b23da2951c0710322053292dc0930206043c0ad81711ed14586290825b24b64a8c813809322c2416c07a922b1d7a05bc96c92e98076014c847821704a2497296cc0710109496692c814ca547096c0388095037a458491592a31d0e401c126823d0dca1f5437b9277042e4054029808581fe0212953c0ef049a05bc95352a384b606f495a80712546085c0a680cf24b20214957805324ea041c79d52b58206043c93a92afa55e05bc0b68e5aa55f3a6c0b88f26a547096c04a81bd05ca090437287d50dee4a8c1268e9b01ea09f2951c25b012a0b9412086e50faa1bdc93b8e9b01de4a9c0b892a300a23c9a953c09505ca090437587870d2a49d400280aaa4ef096c93b52a39d3605c48e38f26a4ef03d413b5275812a0614172931902b5496e12d90c5203a02540c282e522c2414c07a922b1d6a09340b7823f0dd61e1c34a86bd254d1ade04a86cb0d8e1ec43ea86e90d6e4ba2915c04f00e248aa913d25b0dc94586038819125b13ed6951823e8a4314847da90e1224240e48848fef04b2024c0de916120da03d433b8edb049a05bc11e86eb0f0e1a54055803b231b01248aed18d22b945860de810b0306024c12c806b260a3b6c077824d047a1b943ea869901924584900d303215d458612c8093037a093411e86eb0f0e1a5437387c50cde03bc0358217008e49d4055801b02e20dc47bc9161075246e28d4c04f24013ed67da902d219643ec7ee8093030a0b9413281bd05464c8a7dac25b0cee46a47da90271faa3af415180ef244e423c981905b02de1aee0c286bb255e069a913c0ef00d606e410b8251238208027dac25b012a06f49138fa51ce2061417280ef049a090437286eb0faa1e1c37b86950d7a49dc7da816f254f02ac002815aa4ef093407793031f82085c13b5227837a025412d92271d0e03bc126823d24e71b943ea86f704f5489e1518189037a025412d82e5264546a612d806f218a40747e58eb5012a0614172810b049a08fc37587870d7a056c0b7817120a64a9c7a646bb830a01ac15192b48d5b158c8d44521a4e6148487091212072442471680f3037a024c10f82592636026412590af00b203ec05945258132092c93b90ae8a4349cc91390cb218a380c80e8fcb04b60254172806701e6061408586bb02c2056c27b852520a605b47a6852121e64cbc37386e50f8a1f5435686c70e424b740d682f708ea155c325854aa65f015c04a825b048206dc0dd81e92105148608580950a424cb607d932a8a4b13dc0798067012a096c07c932b0dce1b943e287d50d5a1a6429280c921e60fec09f84750ac6469a292c6e50faa1c8434c8524a657025404c8241037649dc84145218dce1b943e287d50d5a1a64290813e8d770b9404a825b0d761ec43748241036e06ec841805903d14ca602c9327813203e40595325a51e3d32913c265244e0a8c7d28fdd1b7e3f54049821f01e60b940de82410dca1f5437b827ca643015c097522784ca4c846ea902d1f4a03cc10f8189244d4c861328093030a4c9499090faa63f06542b081b4a5a718042ee5273a63e49cc96990cb218a380c80e8eb504b6025417280f3049a08fc37287d50dee4c4e12d827a8a4b03cc033825b0192149417b52d385464c4c7d25273a63e49cc98f8093030a4c9c86590c51d6a096c172824d25a608fa993c185012601ac13293271c2a43ec7ee8ec705ca06f408580eb007a090437386e50f8a1f5433786ad0dae1a6400d8145040e0324189837108ea16741fd912b070f01d41c3532784ca06140499321264b0b940de932384824b4e37287d50e424b4a990c265030a3f547079311843e4c42290c52101914c7e8709121207244247168edb04b2024c98ec1bd043e03cc126931ba4fa08f2939d01d1baa40b4743902700d6099410f8091049a49ca98cd2ab04814c5e32384f2a62b112c28852aba5561aea989c09304ca0a8c7ee8dbf1faa39c410f80f305ca06f4126927d04811c963c38724a62303cc913530d843a4c32987c183053e489a986c2211c294c2e88d821f1c411d36393874c8d6b1f4c35a5309820a04f2983c06f00a60222909c25101de484a043c06f010d1a7634e80c8a60b013c8d0530380a64682043c4dd010d4c0620680e6a4d749ac05752ff8752022296cc14d00424802047c055011d1a6e03380c900ce1a6c3e286ad25b204f297ec7310d0146fe03391bea5bf01cc1d092dea5f74abc0d652f986324b6a926d24d0191485612f9214a5ef1ccc3a2c7d50e89)) (q (ReplayFast.packedGroup 6 0xdc42928f5c9f4b03ec059452585321ed47ea821f04b23e9410081b90a493e9614c87b51faa03cc90d868925aa1496292908e8dab0a6436a81b92652423a36ac21f04b2080490d868901e6087c03d803b264d0b4617a82590cee02dc14c81bd05a23e94716903920da087c3da8371230a3fbc7bc86d524e208f41258525215d3e960de825905323e9410f8dd505ca1c868c3824124e21c827d2c1bd04b20a648c286d524e2090411e82e5049637548039015265e1ed47898fa50a4b043c02c812e85a306f412c829901f20b44716821f230a1b54938852504790b4614c82d1042e087c870d3291be50b4607c81bd04b2461436a9271048208f4172824b202a016405942c98592181416842f5816e0a6480e90e1218a432c172826105ea3ad4126823f0dd21c8c8c342f5a03a43840c290c504c20b9405b829905ea1c84938932c8d3701cc34d51d9880e49828e8c2572635472e048925ca387024490951bf812249aa8d9c06b242d46c6035924ca35303b4936519f80ea46ca3eec259237d19ae036866a8fb305f492144ad895a12ba11dc09504751f5e04b92da8fab025c97c47d3880e4bca3e5c3ff24c51f1604892b88f8701748e147c182fa4c223dec07525fd1ede0be92dc8f6b05f496747b381224b9a3d8c05d03d101fe033807e80f7019c03d408180ce020203ec06700f9020e033808282b7024c0ad420180d60802057c091015d08f604a823c82bb024c0ae4161812605821bbc06d06ed0dd603683748157024405543c9812e0f221b9c06d06e50dee036837a86f301b41bc420780d6081a101c06b040508160358204828b01a40a2413f80d204fa0a0c0690281050e0348142827b01a409e43c7812e0f1a1e5c097079502b604880ac816302440584241812a09021e6c097079908fe04a823e8f5b1f2c3de479d8f961e723c8c7cb0f211d3e3eb874e80371f1400d476f8f8a1dba368c7c50da11a9e3e286a68f171f4c94f46698fa619a23a1c7d30f591ca63e987428e3b1ca438e47098e521c22379c7290de51dae3c5876a8ec31e2c3b047558f161d523a0c78b0e811b0e3c586c28f4f1edc3d3479f8f6e1e7a3a9c7b70ea51cfe3db873e8f271edc3c9466f8fb219ba3d0c7d90f411e663ec87988e4f1c9c3da47898e4e1e223b9c7270ee51cbe393872e8f0f1e1c3d947858f621e123b8c7b10ee11c463d887108d971ec4365466d8faa19b2395c7d50e551b3e3ea86ce8ccf1f7433345ff8f8617fa3dfc7c10bfd1ee63df85fe8cdf1ee42ff401b8cde006a336c66d003519a6334801aa1e703c403390f2a30f0b940c2826105e946160359214a2ff042c03492388a3f05ec28f516188164b7a8aec62923f9442604e91d89f6b02748ed46eb80ba472a372c09d23a11af603a918687b3027c1ec40bb813202ea106c07304190f6e04f83da87bf027c1ef421580e60852108c0730421083e039820e842701cc1094243813a090a122c09d0489091e04e82468d3302748c24249813a09221c0c07507010536038814c82a701c40a9415580e20552046c06f011902d604c80b48173026405c415180e205420a7c071029d0226037808882cb026c0b241638136058a0b4c09b02d10e0e03a8382870b01d41c2437f80ea0dfa34bc32723611a1607f925e8a4301548cf415f80e645fa05bc521016e438489090392212096404981bd02be41b407a86851db609340b7823d0dd61e1c34a80ab007600f4024915d1c591a16890815f20da40e49158e2d06e23de40878071241e05321b8c17b0d2d057e88481bd2072024c890825924523de496c8edb01de093402281712549032603891a8816f14840389161016e0dc48168e15219643ec7638093030a019c13282e5037a03ac12086e50dd61f543c386990d8e1af4064925b254641840b7815f029a067c899851903510dc612d83710d0a40746ea8e87204e401c10f8091049a06f411e922724ed1a160c28fb500d61a147078ebd20b603cc10f803d02de43ce95e807a8d0b024c12d807105ca06f487992b504821b9c37287c50faa1a1437b9265043e49d410f80f300d601ec01d812ea4eb3c9c72d824d24ed499612d8de3254e363a7dac09304b6431470190531d6a0b94079816f007a09347da437186e243147079229265e3d7236bc1b903d2423a1b8c25b012a0dc480e8dd5263a3a1a1b8d2290322096c038818505ca49ec0a6825b012a0b940de82410dca1f5434c86e70f8a1b5c342866f00d6061401a810324ea4aac079821f019249941fd859d25a205c401f801b00fe0dc41c483811dc14b462ce83fb1cb600f400d807f06e20e241c08f88a557369c0b88d8ea4f7025475a8f4d049a041c0b8823f2556056a914c19100e248a205bc521016e40b486590fb012606141728265037a090437587870d7a4b64830851f26423da228fc093020e05b40ad40b7a2c2148428f9027218a383c049818500d6087c96c905b0d2e02dc7ae46738b0200e205bc10f00ae01c40a68151033e444406780f304b619cc0d68559221e4b4405b8043221519ce079825b0ce51a5e079816d257a49ea05bc0f30132126424a910d2222100c06486970fa602dc340807f071a0fdc88546f184a61c1435bc7b70de1147e8b085212646147c35b8dd5265e3c4c990c10f26414cbe10f80f304b64cae93d8e378d0a1f1437c827c8d6f) (ReplayFast.packedGroup 6 0x101c88941e5894a44342029112824f383c01e807b0d06487c8818299029a48a40818f5d02e2049c14781e5211d36fe0f1800d204e419c3909103043a383c09593268d9f104c2528384866f15d42ee41e58532484a095c09300d600ec02b805900b601ec7ae908f22161a0c08381b9051e487c367866d02560cdc0f24721a0ce078c8819027260a3af48d0803b00a2014c7ae908f020e05c4128828f0156049c36ac6a70d21078e0069067012a06f436a824d01de36fc00681bd04b21b5412680ef012a419c0f1816f218a448402487211c42480c8a14dbfa0661c8610e91d08df705ec0b781a68dab003483386fb20663a1c36a821d0cee375439092151e251c8607a825926551b5637d8e87200e00348339033043a4c146ea86d52652405237dc00d20ce078c6df8ed1043a06f407a8fcb21c21bec6c783710e42396a37dced1043a43840de80f51f9605ec0d180530df6471c95746fb8df63b426dfc1e3001a419c33b8f3b1b7d497694381a89e7703ec79d4fef88260dfa79dd245043e1b541b8920f1e7536fe71080f5043a3fbc6f9805902f6070c6df86fb02da471c6d346fb843a03d412c86faa31b4a143539251231a01f2890c03d01d6448280ec0f502e6011480e525b85060ba292cc16f1221431607a816f203b0934890400da03a0034862524d88160dfa91cc6c5034d489e07d803b0086489c8925219881610c2833c309010941262df81ea9f8300dc1ae4f7389060512716c78b245d1f1622c81288d2b04fc966815c856b12540a941e3801a06f412b808503c6085c10e821f0f8a3dcc74d8de32092419c12680ef00a608f49658695056a38b27b9c21d037a3dcc954830d26153dce12b830d1da23dcc12680ef02e2011489047c5843e1f14186821d260a4c2a0f1c00d037a078c0798fc124720c2c0424fc19f82078c36a920f2091484e0a6803303d13f060f1800d1f820212829c1c903e13f06994830d0daa064c0de8257214e4a3c7e08f3b26321a0491a82010532496236ac0f304ae092c909423f8cde1bfa0f1c00d037a021411f81e31d36093407786d483c7414c0778d8f061a1a147688eab03c64aa472d5053837a414c90c8d8e847f1f140428677251e08fa921c62f0cad3f060e18fc103c63bea91cce9b2433093436a4e2d9d364abc7168f26a0a703f492f9052a1c33b440e18e70a0a706f47e5c0951fde47441268eaa9c5b011405547c58cee378a36ac2571c5908fe186823e8a330c7c1ce835e847f369c71081e321c1070e14f91850d5e45fa006c0850daa414c11f85191c0608a486c80f502f6095c17792391d6a0034126816f007a1f1490c80ab07123f2c348868d0d26042c92881c30d961edc87881a908ea191c2ab84f2a473146470182252106483e02c8fa4a3b716641af476b8ed61efa8e5d2bd00f9070e35481c322fd0ad63e186eb025e165408a860d056a191417151c18156001c11e451984ae03d433b8eb5049a05bc8e08685210511e607f919a85cf1a4c36581a6801b095c07a8eb5049a05bc8e0817b012a3d3493d8107008a02ac348868d0d261a9c35a86e30d9604a4093815d047a06a421b9295001a1bfc3c591e50a3213ea11fc6d520a603d48ed8e032396483c90a8f4c8387042c35486e30f6e08fc11e862308f20b9c0e182a70cfa17fa915c0fb244f0fdc05a5217863e0d7a90ac0571f49484e0dd8041047a4b8c03d520f82f605b401f90f2a3b71b5482980f50cee472e75a816f049a095c04a91cb000e47428e0c0470376448605592a104793fbe04a824b0376474236ac257010a1b5475a824d01de3fbc8908e0304520c3486c518d825212ec09f512181fa4aa47a68171008a02ac34686e3047a06ec92f90829fdf3ad4077824d1fde420c8908f4d02e201140558691250a4c0c03d8e02a2433ad495491211c0540e681c8688a24300f407790af849a095c13b86f920db4a1403d4fef81de093412b81bb1c5b49f411e4323864a0c8c30646e780f648948bf46d58cee380c36a82251c591b5636a90d90dce38b699490828dcf078c99246d5861a0212292c62f0a72195a17ac70b0dfd078e12b824b009602de0dd828f047a078c36886e6810b02dc14c82f5010a1492168c0512335021616882f5016e3fbc36a8ebd20b6409c0b78e2d211e0a640428e0f0f6a0dc48e08fd4810b3af482d902702de03bc049825900de4ba40424e2d84b2085c077804704a2472a36acfef05ea096416881bd0daa49c437b8e2d200e3a1c076824d04f53b6e1d493069c5b0bd405b8299037a096416886d50dce4a24100821f042e4b2c34a86e90e463fbc76d92651c593b6e76d80ef049a461c83690af02de014c8c680aa9db7461c76d46d5847a1b541268e869fdf0bd47f79121042e087c84793031c1d448605b82f51fde0b4475e82992242476a900c1010861476e75e91db1c1d47f621b833908b5476e01e80ef04b238dc03d51c18e423d72890c0fd2242497c847512181de09640dc82512382080281cc6fd04f13fbe17a825905a202dc14c81bd1fde3a1c126823d0dce4a241008217043e40549818dd49fdf06f412c86d50dce1ba494487230402085c10f9187240238b2390c10f25ad1b56120823d05ca093476d42d185ea02dc16882990a4b448481690fb05ca09840de872085a319dc17a80b705a2409c70786d520b6))) (q (q (ReplayFast.packedGroup 6 0x5cc783500191f20bcc4544f218ada162a74ac15911e93a0604f809d0bb5225e04c809b10bb3a54740485790ae217444b4e95a69e3c840b88e949d033a04800535b8132026c7ff8e7f02e63c2a438c2db10e119f633e87d0a6b30b6c41f5357a01205cc74453558a72159a42ec2dd10b9215e16c82db10ad4d4e3328848a62b027c04d93148553185c14282d905260bd415448b18cc222c29a8c6290c913a0678681731d014d3e0b6816f1ca94d360b88e9ca69709ac0e6820ea693489409e534796562c7419d8b0a891317cc2fc8488a68b074c0ea860ca687025412b929aa6830714107533f87fa0c641bd92f707994cf62b085528cd301ac0dc8668a677100418c859f06f54ce62cf8378a66f042c9275335812e0ffc3c553338b920912998c50d23114cbe22684a306561832992c07126494cb62b6858ea6531d743d25123a2460dca992c07509654c8e12c825d1ea54c8627c83c6a63b017409a531b8b960f220adc1830216056a987d2b701551f1602687c48bdb172c2f6530b813a09b407346a587221164352807ca61304140858e468d4b1a9409453058cda1a0a927c069249d4c0e03080388afb15f497fc6350c1908f612b81bb049608f297cc197022e0552979c49308260e121b1c40f06c5494e0be92530285137626b84dd06b54ba686d829d1f994b9e2b5858aa5c710d425c845ca5bf1e643c652dd8ad649e296dc44b0a1904e60888162826704e401081328e1f111438752d9888a11aa968c4e525990d8e193838086b30d640128362a59f1c2414852cd888a11b2964c5fb0b114af62228470a57318dc25a52b58c6e0b32957c44308dd4aae221846ca5531e8437752a786a6166a952d1ef25314a862ba85d6a53f0f4c28552938af215dc01c527d888a142a93dc6010b3549d60cc8162a4db04940bb526b84da1b92932c7530ef5498e14182eca4c3025c04a9258a4bf103421780e6a4b315b42e9522f886e1402913c26d25251ce6035873924ce486c911d2690022080a909c09708021e2a8e8c09901f2039a8e0c02103d146e618f839b06fd462e02d80b485f30b9417c518586ea4bf403f5143832a0404980513580d2120c3e591b7028944ce354868ca25b15ec2eb5123a5fa01f274dcde3225a0e448914de3871a0e3c8934d8f9b1e378c0758e9a9b1f03c40768d8ea257013c05a51258896142a890c1972227045c0b151118a0a0592887c62f0cb1032605580c90351443602a918aa217065c0a650fb83120a8c09e50f38b320d741b083b108d94386225852f0a1543160889067831e058a830c31f094a3fba82dc16302ce047c285502d8d1e49c48e0502787720232339c5830ce540563258554a00f0cac194860c9fbb102c1c04fd5877602327e5c44308d51de63d6877909f53e961f38f5d8eaa1c1a79dc1b925aa488c1004ed188260e1a763c02d0299383e02e8dd58f6236fe019812e8e4318bc29c865a8dc701f436bd2b701590cd60cf814c851f0a3c49941e58042466a0e1c6a9245d04ae1319268816f03942184085862a0dca040c475029d0036006902d21f6432c833911b010a02dc70a930d03863f74040906102f604ac36b8ec6825703c40bd809304be01ac095912b03ca1e2c340922700f504ae09580f102f6024c12f806b244e01ec89a86810e421e2a095c0f102f6024c12f806b0712020c340878b03ca0e848954081a1f6070c7ee825f010204ac0609135066a44ac2cf84a8866b44d487d825f066a1674254d26f0dba1c9c2f543358816464c1c08385224a0cac19484a90932177c3069131057a0e449148f6908de1164661412b837a024c12f806b02563b1c01e807b0d021a0c91a86e30d1e487c8c2823d0532093c914909b1ed2041c0b88669025202b4189845707c60cd4892806106b504ae12f806b1b7e16746ea91330d9e04aa6eac093030e375420391349bab1e2c340807b007e4a3c7b44dbf84be49bc90d928f0d123da401f807a8e43097c2039227226601ec36786810b3a48d4937408187121c8407480eb1d8e0e8489591350b3e097c937921b01661a2401d80808e430e2412f80830d0248d493783a1025744ac2cf9134816f00348659067223602dc10c8685213502de00680b7025507962029134825719dc09541e3829e00d41bf412ba05a418492c8ec6824f06a405680c98d1e1b1a05bc00d2196419c88d80b704324c0c84d40b781fa003487d90cb04be419c88d80c91d8e480c8928049077646e40448f6900a6426c12780b68193003487d90672236432c81681c301923f72006c00d20ce078c881821d204e049c82d817b03ca383c0958ebd0daf00f40b790f28257087407a812b1f49079688181e5043a409c92c905a83cb19dc75e412783c6049c07780f31d7a4c147074127810a064c006906703c6409c3908dbf1d7a079406381872222440c10e8e0f007a01ec34092350e6209649878fd5024e00840a7814d259211d42528299221e4434100838f00320dca093d103043a383c01e807b0d0248d412c930f1faa049c10081b70dad0796881821d1c1e00f403d868104b24c3c7ea8193012601ac3c58dd5004207940a74dd580d609640499103043a383c01e807b0d021e2c1fd92350d6a4c3c7ea8193024e080410280150b3a07940a78035021e0e1c7ae910d02e2100c0ae911109ee1ab20f2c1e52222) (ReplayFast.packedGroup 6 0x21b44218ec701b2035c06a809b06c213dc0ac85130c92189441d83070aaa21c440d823511da148c486481b813a026c811901905364092289c02d003e1394098856511490d86407886d1d8e144c1b08235105e20ec32484e5103520ee04f809d25a5206e016801f0262206c76380d701aa027c04d8f070a1e0c1c2b088968a270bcc41d82ef10da4004312889b0c92158432d436190da3b1c06b80d5013a0d841838f0710350d868608fd3053e43fa14ec00d0ffa21044078893109e109476380d7013e026404e802f0136234c054829d046a242c19b836111ee056473182150af6177a1b0c90311a6035c06a80990062007c9b38f0711c60d84183890f067e0bcc76c429d9d8e035c06a8099013a026c75c8e7b1cd2056414e88f71d763c1c183400d9082027c04c809d001a224c289936711ee21144698e81121608d41e28ebd0152213a422c09f013a21142ed890a908b224c11a936711ee224c04f8099003e0274017809b07f20d4c42788a103e2240c0ac81e12019144e420800d0a261ff440784211089212e17788498c5a1962423c2ef0cb1211644980d7013e027401785db121608d410680cb003e027443f8089108a16d448381f9217e42f41148df8908b21fc46388e3112600c400f809d005e240c1af88468a273b1c40788410ffa0034422886d0b8221fc46988e3112600c400f802f12060d840f6833f03ba144a422c0d9019610c2289d0a31f7e0a7c83f44e183ba1642006c00d10ca203c43687fd1d8e13849b3915d10922112270c865101e03640658513108a4d44270884b0861144e432880f10da1ff476380d5019600b400f8513036a04c445281591d02222a424c0d901aa026c473854d1131144e407886d1d8e0264018801f262a144c44388d70c921714460884b119602a419c835b1cde3b3414f8eb0801b027c04d85150a1e21943fe880f1d8e212440d886d013e026c04e800d01aa032c016801f09f222a40da81310fd6229604d80991cc64d7c9ad829f21123ba2424c8a50b92222c42488a9a2ba2052424c7f5046a145406a80cb005a007c0da81311d22212428d865710a1222e06a80cb005a007c44588e722ba06d409888f4914b18a431288e711d2146c47844e189c24d4244dc02d003e04bc44b486588ea036406a88650a9a1ff44078ec710da226c40d85171041226e04d887125e2206a44cc15910e340dc7d4829f204121b606b802f0419219623a880f26ce144c324884b01b2032c42bc5c50861212e1db809f013200c400f85bf06be0fe2289c0d901aa027c04d86030c4a154c289484783da0cf40ee908a9087137c9a848418fea199442188411156211c4548f071161211e0ac8099013a026c74088af046a39ec05484251149210e40787f50cca211c42193671096215c74088fc90af026404d842510ca02a49b288571cfd219674088ce9097027404d823510da212c43282d9204610944664865884a2262425c8f302b221c2423cec7101e1fd4332802d003e027442388c910963a0447e8235026e226c09282d91ead212e330880f1d8e212c41dcf071075212e2128e8110ca212c74a823510d9219604e809b119a219446782352045212e06b8099005e026c054884a9193198406b8099005e026c46e88e5084a3c1c46488d901520564425c20d1cc5211e40788439092198442884251e0e210c42391031d02212a881c09f013a08d41e293592205219616d886490db027c04c809d01523af475c83c505b621b2731ce7f1cc60a7c73c53659d023a52438c09d013608d443890229e3f1efc3b0845a9e173c7c785816f1ca5225e748889705ca4d929bec58b26f71e4c382537985020a4a9bbc0a9078a3aaa9bac4d725554dc6200869ea6d33c640b78e4aa6cb026404d9365112d42260b98f9a919b210c0ac88cc901f203c171507983ba3c8247ac84711ea3e7e11a8e909e0f027c04d85330a1d3a4604e8f071d2205bc0b88f1c9d233c1c04c809d1c9e05b47484e7d8132027404d815901524da473e824b1cf53a5674a884a8f9f1d843e786409f3b42247dd82a320f137262b682350b9d20b61e284fa901f035c017820d005a3b1c00f812f101e4dc43f593730ffa4d9c016801f025e032c8cd82d501aa1fe440187ef1036056440a882d1b924ddc9ba84e5036a4d7a416c7ef0196007c8cd802f01363e7c6d781f9043620b47ce85b703dd4dde065801f23360b5406c80d5013637249ba901f26be11f418690210eea15529bac2a3043649fa6e4c099013637246c082a302e637441868dc4a6e7136c95553718fd6203c9b3802d003e04bc06b802f041a0b5476387fd26e6200a9b3c09f01364d9a407c80f26e21ff2407c7eb0ff204944075371901e1fac401802d003e04bc06b802f041a0b54763937126e53bae7748e4502de3baa9b9c28501361fe440d829302b21bfc7748f050e260a8c1755371805a007c09780d7005e0834065919b01aa027c04d93150a1e4dc429983070fde20ec1798f471b42087c7b15371850a0b5441087f905261c1c3b092e310294dbe22e936d85264dae3848762a6d3026404e809b1cee4034126900ea6cf11142885365a6be0a8c7748f9b02e6398a763c0d51d8d4d8e01e807aa6c3145432d535f8132026c7fd8f0502e639e29aec7a70e314d3e3c985889ffb07749734f078132027404d8e7b1ffa)) (q (ReplayFast.packedGroup 6 0x365e039807100ca00ac00e93751b2e3e5c7a88eff1f0a159426e91db1e560fc479f80f125aa1f7c8708f93008206e434190d106323c5c085866c9b2f4dd4297802b003a157c2b18f831e520d6c1fb90d11cba3c5433ac16f0fcd099e0378dab1ede19d424684df1b520e2c1338d971b4519d67b7806f1b563d4c03786750716368c133881d1b2f01bc1c480650056007429793750ac646248ed835b1b2e369c6cc83e307ee434404b83fd1afa3cb46ca467580de36a42af806f0cea36a27b7c06f1b560e247b7848d1fea13cc6d44f6f80de01c46c98f590abe36a2133c06f00e6366c1338dac838305f40d641bf838206fc3374f698c8219bc3e34f5988fe20427a9c55725a53d3639b9267236a49a4007813e8ceb0e2406f80cd086201bc0398d9b00e2364c03a8da500ca13d42798475088640642388d9707e20fdc0be8da71afa025c1fe80ed1b3a36b4991867526753d0624691489e5b011c8d44f2784ca4baa78ec6331fbd363e4188661106d23a68fb8296911f0fcc72c46db81be0334218888f00e63d247c3859f04ce10141f180dd00521b6c7c0831911d217242e582451eb11b6e0398f491eca087c0798f8704ce0f8c06e802907e6395c1218f59049a49bc36d87b2911f0f8c1f883f7111e40646c74eef9c9205f4722488f80e63d0c72680731ea63d3406e80290486176c7a0824d0b96223a6c7c07100ca363c7808f6f1e5a3e5473080f3043e09640be809707fa00f49204d8f80e201bc03284051dde363c7938efb1ed2396c0be821f012200f499b4eef8b3e099c20280dd00e201940148097063223a42e485cb048a3bbc7278f551e3a00f4075821f02fa4cde03d928511e1476e015801d23b5217e7df885e9d7701d40398ebb21ad4c5606d8138a00b024401e80ad0d221a3494292510f1601ec0fb813c8dab05cc36a4e859d0a40140b88e989d0b05cc0b68e84a5e30f4c2eb52d3891a4b3e3328830a3c70a8c1329252a293132c418510388c613aa87fc319078d43be0c19336a1a3036c01391fe8b8701cc0378e0500ca390c2e182670d3d3716013801d025d360e6c08d971afa05bc6ca4d819b02360c0b88dc49b0305cc0b68d80a19f07842c846d5815a1b5409450c984ce389a3b3c78f0ecd430600c8007230942262b58588a0ff3d3c10d8f3ca06f1714402502588fe3ee2810c07500e601bc7009001a1020894864423f847e0a427e7c29326f61622453c2170436385a42cc36125cd170e03a806f1c86167c71c448d914e3f3c42c848d05c240042e185bf0fee1fb4039801d005207bc41181df2109170e03a8071204212c47ef8433103a202c26288050b7a170c3f687fb0fee208c41490238502077c2b592e70c424872810c07500e601c400e80291fea170c0f788110fda1fdc41181df1f7211fc8404ff5903a201425f88109fbf01d4038844309613f3e06f80db0c5240827d4cfa91fbd229e2468073114e381c7e790f50fda087c89b4fcf80e601c47fa8fcf2003216417085b90fda40043fd4ff5914e11fc2468e070fda01cc03a90ef043e44ba703c07500e201bc7208dc308fe38ea453c48d10ef01c403a84b310212166246807500e601c40379023096621647208e251b86381c71d829f08fe229c431c62b0c9121662468649091a408c812807100ea12cc313862b0b8a40dc434886310b221dc1b78ff4a06f01cc1108229219d40960388075096601cc8ab914f1fd2437423f86490c4e18ac47588a703f221a2811c0df01b619249a890218c4a154a357c027003a04c20a2c2070d5e051280cc0db019a06d27fac07500e601c48a78ff5053e43ba246c48d103a198c41b448d8c8e1232800c1f910513f4e9b59298891b1714246915d0c4a037c06d80cd004e007421886570a9a1114097816308e2219e1f88510907b20a4402836f102112367ab86250b7e16e427687750cae12342a082ff1079217e039806f1bfa431c112907c907b007401481ef004e0a3430685691fa6219c435887710b2217c41e84370c4222aa7e9c027003a04d40398fd31f7e23047a24fd3804e007409a806f1182367a7dfc21f0436424a7d4c21f0fd93d5e74a8ed98ff63b1e3f682d70fed3aee03a806f1c3e087c88c4eb1803a00a40f7476b8c3e1dac8fa4e9580e601c417f82c89d23466c011820c9cf709648d9466b8cd6080a734c1970932053a731c31507160dca486c2670405235e02788d6876701541d94903804a00ac0188037230211ba47ec5ad268123d619083d891e718c432c48f184ba03bc93448eda3f60832474c3c90bd61e1c3a548e789f20582472c32f0c19238e0898023025d2376283919691b3097c10346958306042c0b6869491af03dc04448cf86ae01742cd477b8f4e1dea466c7a10dfd232e38487d10c8123264bb8927024a2732460c7e7101604943fb48b19e723cf423f8eec915f01c40a7802d01cd22ae142815923c522a63168656914b110c44dc6370c192266028808a912f0cf4445c56d0b1117d62fa85f726dd221e31882ff0cb521c6225850b06c612d2436c33b0b11219622285630aca143486292cc908b064c985484187a60fe241dc6370955206e02d80ba901f4524713838d22a1200e6fe90d5071a435a3fed0bf21b2172c86f47f58ada144e2c58361a59e1e5a14ec5cb21a1003640187fd001a0a743fa87eb101e) (q (ReplayFast.packedGroup 6 0x5cc3f3488f80ea01c4447817d02fe3f8c1848fec911f0e2406f80cd111e10c41f183f504ce03c403a80731fbe237c6c68eb31bc305cc0d34d8d9bc2087c10d8d8c9bc303c401f807500f61a0c344868f0dfa38e4762825904f9363603a8883213123ae10d9098911f223c46fc3f504ce03c401f86c9250a01ec03a888320fe408496a9098911f155c1fa886b81e206b21fac07500de099c00e8e1f07ea237c6f0888f11d603b44358d8c91d7155c475488f80de01d40388dbd04ce387c1fa88df1bc205f4082813f0d560e2403780751bc2037c0668431111e01140268d8d07ee38c2447c3e30d1e01bc03a888f1c7305cc71c4f53812a06f43364e3981da02b246fc07500de237c9c08e3891bf237c262830f00de01d403884b701b6009c7a98811103a374c259852f23fd3d4e03780751bc205b43f348df896e048c40592ab1021236e46d84cb11bd38ee02281710251371635386b89b47036c013816291d701bc03a80711b7a05f408280731c02368c0d486c924a243ec4754da380ea01bc0b9888f9fbe3632446c173024d1b5602280ed0da90fd6133806f00ea01c46de83f5111e37842ab80731c02387c2128e13111a0a8c475c3091c55223e037807500e236f42b185651c7611f471c488d80de01d40388dbd019a019400e817d01ea1f0492886c9035205cc05a8d8c87eb01bc03a83f51c3d1b6e303847087eb11d4037807507123fd498b8e3884cf23ac1fa86db04ce0e243238dc5110b13d42798675888611c2133c67507ea099c03a807300e201bc0328e1f1bfa36e470e84030316120c18a880f1c22167c1bd873b110a024412c80ef0d4122167ef8d8a8db719d403a806f0db637146d246db84ce23ac1fa867500e201bc36d8dc51b251b6e36d8883803a00a40f446db8906145400e86db10d7109405d46db8db601bc6e28d9c8db701bc7a986db1b8a368a36dc88510d6135c2cd8883067a223233ac07500e619d49b2867511d601d436d8565111e3e3c6e28f709f1f01d40388dc51df20c247b38f7f1eed223e03a888e8db719d436d80752032223e6e28f248db70e2436d80430cea099c0c080f101be0334218807500ca37147cb8f8f1ece101c10f807b0d024cd43c58f890122223a7bfc2a30f693d9692e807a9def18cc25a46db87ea19d403a8dc51efd19d61c4838d0cea10946e286da8d5f149c3c486b28ceb0e341fa82671b8a01c477b8483080601cc03880651dee3d240c590051eca395c048935e87eb0e24015801d07ea0d7433a86af1e570e247b746af803a0e2401583f511d61abc323835b08c6099c28a807500e212d431b82e287eb23ac79583f49b5b01c40378181031636c21fac42500de19d41c4833104ce01c41fa84830db6364a1fac2670cea0e2419886db00de100c0388d9307ea0fc41fb818b1b4e35f403780731b3601946d68d9d2676499c47843f58122025c6be83f51b4d40c61fa80b49f2f01cc03a8f4b04b23d9a435c07500e2181c30084b48ceb23ac4358f2b0aca036c013801d084a02ec0b1867490d723ac1c482670a2a1abc06f80cd08623cac1f891ab08c6142c1fb90d1203219d2357c38904ce01d4015801d26fe0d6c1f886af1ee24c5403a8ebb22961454818850f09f221aa779c7630e120a5a357c06f11d61abc7958d9e8d5f3bcc9bf86ae9de70e24015801d26fe0d6c1fb83e304ce01cc03880651de63d14729818b007a03ac8ed8f3504363e5c7b0537f91d6099c03a807108d23dc477984030316120c9bf53818aca40629bfc0731e8a01c4779806f1b3e01943ef935f1ec14dbe305860509694d6e9ac8e1f072245029acc38f0716387233dc67b08b53e2e6d48f8b071a3e0a475c07111d64d641c7935b1b8a3bf29adc26726b2120c475838f26de14549928dc526b63daa9b7c0731b8a3d3a9acc07500e64d649b2cdc51e954d6603a807126b2371477c535980ea4d646e28f66a6b323ac10f82670a2a4c949ac80751b8a3e2a3f1c40300ca062c24187e326bf03cc10f82590f16493c340800500f54d6e10f8868a6b311f443448eb9b8a099c28a9325071201d4038806f1b4a364c6d484830716368c99b806f00e6366c03a8da500560074212835d1b5a16d4475533787123fd2977c30f0acd23ae2cf88eaa5a306f48d951bf852e46a69bd859084bf097c937514981e24bba79dc21b1e7541fe10f9020a00b007405d4f9784b206e41288f969fbf033400e80b29f2f46fc057836d0d223e5694482029f0f085c73d4f5381ba01bc01482431e5a36141258d869e5b09341288de89e5711a435742679b8a099a6cbd1f726f121be7a9881c84cf01bc03a82671b4a3e341c4801d10de157c2b18f8b07223dfc6cb8811098612ec418880b25a24344915867580ea3c4433a8f249b2f01d42b18f25005600749ba852f06b643441fb8f110ceb19d472c486f9ea6099c03780751b4a01cc7a5886f1ecd099e133838d0712365c36d486f843e21ba758c5991d61365e1c48267071a0e3c6cb8f2b00ea01cc2af8f83107a3cb42368f858c06181c2d94f2d80e6476c83f87ec9e57365c039807100ca3e5c7a88eff1f0a159479580f11f020f8c1f88f2d1f263c5c1fe831921a213dc28583c708c61d1c8ed928525aa3cfa7c0c02b003a0d747b7c5b510793cb6085817d01e20f8c1f883f71f26397c1fe816f2009) (ReplayFast.packedGroup 6 0xe24039888f10f24dd40fd855f1f02120c1f1905720c63a7c07980c490f3030c06f88778c8e1f0242fd38101bd205e2da835e89bb037c0618647066212dc199826702460e24015801d106220f441484750c2619043e4875b0f8207ec26e880b07e2438440b880f886e116a3f1ce6d09191f06967881c8cf70d7426e8f6e8cd3011444641b983723e1a2e1c50723fd15c60be80f5249d03760f4859a8053024404a80dd00de00a47ef82431b0d031608293190d021aa487d86830d1e00fc0328027018a02b40b88eb1208a49d47fc436982fa04141b492510d9206a40b98ec2819b033400e842501690da67c7912886cf024404b8eb4850f05f407881052632087c12c8681250a1aa491a87b706de0dac91140c5812206e406292d506ce4c12062c1b90436024407592d50d021aa491a8669027e0da40628202837f10dc33d40df8f82099c06f8333071a00fc1c78105024601cc03287e30fbe170c407885f10224dd429c852f101620dc40b843708b61d648f284fb09fa0ff418c8183027e1aac35992330cda1cec1bd86190ae206fc3379055050e147a42fc26701be0ccc3f187df071a0e3c039806506d6217c87490711bc603c40be8d8c90bf0ccc13380df0fc60e3c447885e90df05cc0b68e8890bf048c06d802702c61ffc3f388c1259a205c0ac9356901f0e24199838f071a099c091916b1d66223c40747e38f820e2419980df04ce04140918563264a1f8c759888f1022120c40747e38f82158c99280df06660e341c7807321d245ac3f18de2901f0ccc133803f071e01cc87a8ee722f244dc048831926321a043348eb121751f06199886f0b871454241887687eb1f0499b40df84ce037c199847f0b860fd23e0c07500e212cc9558515091a236c26284c911fd170e03a8071102212cc28a85630f810fd623f807500e2204425985150f8214bc1fa888f21a2170a3e0cf411039170e0378d810fcd0fd6408838b024601cc03792af1bfe202c26488310b7220a42cf8e3481bf099c082833302460e2403783f51bca05f406f836d06d60ff44148811027e38f478e86ab1d66202c3478e33067201344048e3907e6364206fc06f04ce0fd43ef8de5066605f4039806f1c0a041406f80db00ca385c12c80f50d3a493c36584750906381c3a185530c96170a3a1c55703590fd618780c283fb180c30582d283f74dd440840c380de030c0fd81fd0d621acc8da87870e760fd46ef87df00de01c46dc817d066601cc6fe807500ca43244078e11080a03d434e43f5866601bc70e831526b2388c0388db900e637f406f80db00ea432440784050b3e17bc1bd864b08ea120c99e8e2483fb01bc06181fd00e637f40388db904ce041487d830b1c3507f603780c3066607ec9ac8e2304ce01c46dc81050712377c0be813f08ea120c0fe848d09e507ee133806f00e2030c6dc81050666223c6c580450e860f8c1f88e2107fa0c641fa86ab03f6060c6d18dce87eb01cc0378dfd01ba019401487451ea60f249998e0c83f7030c037806504ce01cc6fe80711b720e244478d8b0e860f8c19983f11c420ff418c81fb1bbe0fd4082813f08ea11fc2418e231c4a123435684eb088a368c28841fb808a0244082817d1c7203b4348868d24a2006c3c581fb02790fd63a183e304ce01bc061888f1b1601140388db9020a0fd46ef81fd02fa38e423a869124a204fa1fac0c3066601bc2b285631c464c941fa474384ce048c1c480df019a00ac00e843106b64dd40fe43f59c4a11ec40841fd80de01c40618db906663d644088e230906157c71240c3818601e43f640c384ce030c199838d00e607f486a9319222d07f6133803f018601ec758885e81870fd43e086810e860ccc1c7838901be0374066807300e200a40618fc71fce159421883f11fd63f947eb84050b3e09742f585cb0b9209147e840c387121a043548267007e0ccc1c780df019a041475d856508620fc443c813f0282030c063818303fa368c81941fd87c61a0439487310d0601cc0328319078e0dec33684f703fa434480d487986660e2406f80dd01b6009c00e802908ea120c24684eb08c60d4c0b1824303e214442ed885f234e21e4762d15922aa172c8834ebb866640642b1932522ae39b624188108f831a04354868304ce00fc199838f02460e24039807100ca1f7c73690691fce436c75987c102fa04148a983fd06323aec3364e6d84ce01c41c486830d1e00fc06f80cd1f2e10c440e83e307ee39b4762851525a539b67d78e391cd93e5e34386cb04ce01c42ab855f1d8a3ebc7f48181035205cc7ef8e6c9d8b099c3ef86810d520ccc0828ec520d63e3e0c58483027d3b1613381050d021aa4341803f066601cc03287b70f8205f41b3848306d619b486e8ebb83f61e2a1fac333071a01cc86a86810e8648d406e807500de00a44079117080a167c12e821f24de17ac99991008667099c03a807307ea0ccc86b8ebb22a2446412e80f326553ace015801d1c630fc48c492cd06b5223e00e922a8fc309440554333861e01d4447905f04ce01d444783f501b6009c1998fdf02c63a12199c07500e23ecc082807320a24c643408683243e1a3c079803f0712019409484571c6241bc19c8333015a3d4c74c90592586411c33480970fc20fcc83a4e3180ea00ac00e835b07c60fdc0568e989b1b4c6412c921091bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3f967328fe4a0e71024839504f867e413c3af845a9fd34a443308fe8a0e710941ee506f85b22162835d36d08c13fae7f58794a0c7077c56b505f867e162282ec7050f264b9a82cc2810c4219ba82bc2810521414626484c714e120ee225883a95632acc558504f8f26222a823c0590175239619688e4a08b077c56650338b72171467540dd806e009406e50218ade17842e643ed81520fb2732c6651cc92aee3308aba956719945594d778e120a526b3cd770cc6359a80ec6030a1940663aa83ec81bb0cbc19080dca013166c2e0835aa00b016405a42f5854e0bd49bc5001a6f60a527fac5fd08bd3fae3b084609ccf399c33186651a6d3fa63318d6e95632af43318ab09fcb309c3318c1a9fbf077c9734fd988120f6a7ebc33f23a93f46193840f07b5350625e8d40911f223c2594fcd8c5e18327b7c5e11edd2be616c82dd15f13efe20483e09f73132c4d84fb7a18a159a7d9c4cb098635027d8c34d025e11c27d7c77d05d93eb601281ee9f57048c1494fa98846039a7cdc7610f293e5e3bd85009f0f18b42d94f85898e1324672416b832e05aa7c0c7c923ee1d6c14985fd08b93dbe291836f22ed3d96092892e91d323a43e44f59889e18327abc6250cad3d4e21b922f23ce116a7a0d26323de4a52795c1c70b353c7619e91d69de70b649bc4ee7831e039a761c06924a53aee09289249d671c741764eb1898a131c67c4e9f85b20b7449a4e899de6118273ac0e102c539c6312865a826f044409b4e6f898a131c25c8cd09cdb131425c89aa9cd713044e34e698cca25f2733cd290cc234aa559c661156539963308c1c9c7f25f471dc66112fd38e626284c717d538d60788f649c4b018487940c981da032206fc0f101bd19a607686689c3b03f404648f1812223c270dc0f10351385e0c5913485f3098417c4e1584ae4072703c25926211f7607987dc9bcb041c71d4de384423efa6efc2d51ead239e0c388e69b87101499c4dbb832a4cf211dc261047536e607a8e3e8faf10043eb47d587fa1f523e9c18d0fa51f2e03687ca90ef073c43b43f580c20fd2066c19b019936c60cd85c29b5b011471c4da38322053a6c6c1171cd135fe08b910a8f6703ac3d94b098336444234cc26b0d31287e1ee83db088a0c84238490d8b3e19aa2adc55b035123fe049809524c523ae4758df3043e426a475c2170436385246fc413092646e246dc1e104a523660e2820c91831e442c5488f907648a2446c4d908d5220e17f88f290f30bbc47946df845a4b9c3c786de8e6b1cd40018013224521de156821090df071410848698c160b3a42fd22500f920f607d80b8902f092c93b466ba18219aa404c1bd11b11fc6317844b0a8212aa3f1c54125b51f86437934d20111f7e30f86150c3635e2390cbe7197e0494539467b867e0cf45844267807a099a33ac3b911ad03de07b912a89bb01448ce43f58b32071c0f643d1888a14321cbc19b02710da630683230afe00e2199c31f24990a1e0e6910884cf03ac987807a83f7400410f88ea837f03f481340df8306070c8bf40cd8822141c2a840c58b020f442eb40c38186031450f81df145d03160ed81dd1489030e5018a1503c22812037c10f055e0532032c08d0116034c012837e8053167c486401d80e2007403980c50666099c014838f1f523f32014c07100de048c0398dc11b6a0e2c6dd888f1afe36dc1fa8029264a370c23d8eb11b66085c434402980e201bc2b188df1b61007606680c501860ccc13380290abe1594038801d00ca05fc0c083091fe5019603880db004e3edc0c381631f3500761c6803f0abe1594038807300ca00747d88fab1f6e223c2018e651f5a0244075802b843e0964920401d871a157c1c4807101e2037c00e802b1fbe39ba015c07100e6019444783f11cce39d47388403012e3634735401d80e200ac00e80bb0cf639ba06fc0f1007e155c038807302e622340d483e30d924a1403d888301be087c1128fb881bf0e341c480710056007433d8fd8805301c403780c51fbe00a46bf807100de031419985650abe370c6d684031b62099c02280ed02e601bc03880731b6a01946db8259257e1a3c3f088831b65033643b80c2818b037c9c082670666031406f80c302460e2406686750e41033613383970fbe0ccc1c680c501be01cc03285570abe1f8c0be80f1037e43ac14380cd06d106fe2ab8267072e0ccc1c680df096e0414091840309063e3c40881fb0d66137c40587891062149c0df84dc8fc701cc0329073209e062c201848326be417233ac6470cea13d21cbc0c501be030c199826707120e5c39091ab024619d2390c7e309e50e5e06f80c3072e191c4184397818a037c199826702460e2403a80730c760e5c41e84f11f0a11c21cbc0df096e13743e6873f04ce048c9ba880b072e0ce4212880889bb198432088370c2e1c8417f87fa818b037c25b80c30662191c41880c5072e1cfc3e692cf0cc2190440e88370c2618544148811090f14e445440c581be030c32387c104ce037c0618647106212dc19981230aae03149ba81fb090e19043e4878f0fda0cc4795882309c21fc2062c0c501e2099c06f80c30c8e05f41c4810509e211d497d813e818b0e24015801d09ba205c06f80c30c8e099c4188331096e048c06283970e7e1f349678641103a18540fd40c581be099c199885f0246) (ReplayFast.packedGroup 6 0x33f425d8d36a87308d492d48219042132c40354378c1218041665435a4661a0a9e9c61127a54c4621b845e98cb4c446325433888a11248ff5431831e47fa09ac05f02694f9e14591fea07b15e481e444d8c6e11323efc7df27cd50be29792daa85b2b6c2658ae4919b08d4a0288cd0b9d45ae1b78d4ea1430d2c2238470a13719448504f598c663d62847ceab213609348475087a2d6457a75cd0f9210e094475c5421a20a44741268ed2a1fb027ca104ebf9d7e43f4764824f2139424613880e69d7f424412582511d7d4246756824d212145b62068552a2d745ac328916c9137112c44d542b81ba0f6aa14c23505d1509e02a808aa6ff033c9bf5115832e053a765d1151d9609448505425838e0922a11c661280d02de06880b6a79f06648ff51c1846a3d02898c033238143c669d93cf1a9538f68788e3d043e44c2a10c3210071507e190941d88120f62a03d41d12fd451e8a38974a24f449c63d84c91915449e2639406a0e30f7c2bb83210b3540f6011803720113e0e59481f91a4938ce082813e86e341c48748e33224e3e0c1b8903ca83b0b744a6432d865a0f62a09c2cf059606740a75311a622132ca0953cb819e4f2a9e9c7df27a5506e137820ea5ab4b54288541988260e026bdcd7b177d505e1eb92a0a82b0b9449b53c3a6721442864d3c321923482a09cc331872131c62054118b3e2d32a07c63527ea1832a06c03f00f9502e082817d249d50260ed8f40a62b4a84124526fa62a37b46f1907ca4a749bc9295407899631d2a02c1db2529500e16794018236183259ecb31101e2cf29ffd11d2152092c8824c2597b208d46124d7b9af608d465353f585124ffa915c05b24554f8e157860c97634f8c9874ba797722ec428b8ba6a62b4c549fa53ff851600e29fec40d08614e864d484c7135d4d7e035935e994732942f08ca2a62b089410b8dfc889f18dc227828b0c1947d621e852323e935ce6b993a126294fee6479295180931966328c4e9ae733f469b84c51ae54e8626484c719d14d5e9d089e50a462762736ce6d26ad4fe64f593f78a2e278a9fad0c71bc638429f9c28d0c191cd60368734a7e318e430653ef82964ae29f5c62b27d54fb608981150c194fae14582caa7d30a0c1408c2ea7cf184c6a453e5939212f44eb53dba7b6274a9f1c9570992254a9f0c4c9138d4f7e4ac84c312a5346e68d84c9097a333a68dccc30986346a9eec4bb12e14f6e4db84bb13c14f668d48290a7af0b5c4a553b3a76631c29eac4b1066a12aa133c25104cd4f4e30c8d46a14f421c85685cb214d4f4618f8382a79f0f1468353cd85024e629e4c33f27914cbe30684b1265e169c7ee53cb81a61552827c435209d4f2619e8cb6a78f0cec27053c5867e0cf465650d1886e43429e1c437087a347220bc427082e039a891d12312ed4f0626089daa77f17f48f3477b8b9a1dec27f436186c2162a9dec52317414eee1a48470a77313042638b92a747145432b47918f221c0c14b8291024617ec9d18470a76f136495553b58a2a0efc27d53b385ae2d4a9d8c7c70c8108fe14082d9047d4ebe25e89d8a75b4dac22f5365a6ca1bfa831c1e120c54cb69bd932ca7570cfc19e8cae8a27189432482d50a25499693283e6a75310342a6467f8cfe1e322c7c5690b1d4e9e34e87850a4d4e9619e8f1ea223077c88847418e821e52831d06316d14e8e198858ea743146c28e89d6a73f15b42e7539d84a63c843798796a7370774499539983c21fd29cbc1f90b454e562a283cf0a1d4e4e208854c9f5310547d45391a45e4e3e3bd85cca71b00dc22a538b878a0f9a9c4c1e120ad4e1e8038386a70b0cfc40793839f3616426abcd570cc245629abd35713514d669ac89aea703034c2a9537f81c610c29b6c0e5221e153432e43dd88220f72226c44d0c19487e90f8732a6cb479427e5359897627629abc4bf138d41fe14081db20fd4d3628a8f56a67b0f14810533988220f6a99bc33923ad4cae2da8d6ca64b10dc1e284c50672116c1f387530ebd4c66011803706b53d4e1e28f52a5ff15cc97f5317898e13244d74c4d8c2e184c62653159a56132c6634c6598ca13146204e398502185c1534c1ba4524652601ce3917d6306c2628c029c734c5471c84cb17bd4c565f284c917f94c4662484c918714c3e4f889b7098a274a96ac4110aa539be00e88049a2f345c737926f13a5345e68b930f25a9345e68b8d29098632f2987c4bd0992332a982c9b90cc226da96acce70976350a969c14f05914b3e2608be0a5870f74948c4111ead49de4ba84c112e149be26084cb135549762218fcca4a726bc26189d8a44b034c2a64fbf9f7e0fe2911c0e50a99488609492210351455619083daa28f0b644c64ed5a2aa451c1f28ed49f5710cc2fe8fab08e1479e0ed8290a3b7110c26d846aa37307240f451ab86420f7a1b0c5f706c145e626084cb199d41160f09044a2ef17ec14a51599aaa198c6b05135806a0094097457f8c6a15fc306510b8c0e180c885512983be2b42891c2d905ba2bd2888c1e11595442e10585b2a213130c69e51078cc2292a880c05f06b943ee3d2879d0b4543d6222806100ba11c2879cd23172e3ff45944f2b9e560912875c0dd07bd434621e8b92a19310d469d4f5386723d4a860c20d0b6535a63328d689e5715e4795507f85ae0a4283ac66319cd)) (q (ReplayFast.packedGroup 6 0x100c77c4ef18712066401e833302e603b40d686c9250a494403d8eed0f6e19f6081816283ef445401e8389066603b433e81f7035a1b24942807b1ddb06640b3850b07e20c847128eed09063d9c1128f389ddb3db41128f3e83ef066403381670a160fc41908e251de23bb411281f7238519f60cc911500ce0bbc0768091021a3bfc0b384f70a4e1e1434e8ef103ef0974780410d807a019c0768091035a278436486c5250a49443c5807b027e050c0fb810d0c2e0b6c320867d054d374e052838903824dd419981a301da480c42e816f02e6155c6d28d95222a06646c9817d1b42157c6d58403090606b436486c524a21e0409f8527020613dc8ff4dcf864a0d720e0c0a5240621740d184690ace119c02f85570612471c0e04dcd8b3207c26e5d3451f6907061cb840d00be05bc07680a1034604bc019810302263ed46e5803d038241a48179029045242ba0e0c03507120e3c0e0919f1ba1070608180ed02fa0704364928524a204fc23a91310666374a6e5c0ed1b5e37346e78dcb25f60704a5a82570d9a253c37e82d704ed36862b38b0908d921760d1831103463e842b3855724060294231846910ba05cc26b911507120ccc234846309ca02442ab8fa31f4e3c4c7be8f631b423ddc77a8f470302100c241935e9f4f0b8c2e382ad05723d462d4860c9e2703b40488f131f4e40ec2018dab1dfe3dfc7a8503b84b601b40bf80ed012248b27d3cef11e863db4241840323c53e8e88a809b07120ccc16a801d01da02442ab90a106ae164c2da82e305324fd430682b91f4e05fc789806d1f4640ec7788f431eda120c8f1503b81da0244991922c9f4f3d8c6d08ef50f6a3d1a7d1c36b06da2772789cda51df23d9c7bf8f4a90bb05bc0b980ed0142068c78b8d95266221747898067030206b436293351e13096c7844fa1814a0e240b9816f2406157c7d0937508da0ccc5848f111b2a0e3c78a4fa1872e155c901816f014a157c7d3903b1f46017c8e3816f01da480c2ab90910d9206b40e0817f1f4142462cc92851ba616d48c94fa380be0d942cc812f0206043c7d1503b80be0e24815c35d006a04ba7d3c46700be0294901816f05aa00741a48353084e04bc2af83890aae00cc0168103021e044c0f88fa3081a46ec8c9924d0c1a15ec29d85af049242427d1c0ed01223744034817d035a1b24365928524a204fc6e9847f06d640ec817825b0d39374e6e99013205600f4775c22500f537466d78fa7071e3e8a31fc47f09990aa61cc8332814b0eb405280ed02de068c77584690ace0e5c02f81730aae18fc26a86870d9606b40bc817f02fa37441888807296220144cb896b082e0aa417d89829ba30c248e38fa08c7f0294076920302de068c77584690ace0e5c02f85570c7e05fc0d686cd0dfa37446e6824d04a2372c9608dc6a6270c641fe83749ba34c4c6e6463f9bae3744184863f1b9d029690181a31dd611a42b383970aae0292a5ac24d04a2372c9358dc689ab00f403e40a588d2017c0b780ed025e00cc08794b508ae52c44a9896b09aa0d4c052877103e226c434381e100fa371aa5ac0ed1bae3e9c01e817d250f4a1c0d64eeb9dd611b42718425296152ce30b8615186952c64d380a912a53bae0d180ed24064dd40b9816f0142155c23184490ace2c246ca803d00fa1a1c36581c1035a3bac0bc814ea2ab10248aa54af8152258aa56c163294f0084a5342eb850a0baaa55c19b02c552a60cf8152a94b0414a5254a7806a0d72a52c17d02e6011491052fb82fa4bec09e5001a002433aa51c8830019409e07f9026a943295450981f91559527e0e6826b0419445608b9114a93b103c1938386a9371ce41ba9499802600648d9549786424ce2a4ac4070be1524e299850ca923043c0a8548f833a054aa46c5310812142a834ced320d205cc0b78f75072e40d2a45c12526f10d862f9836083e301840f854898c0e1434288832f2671521e31786570a82521620883d8a907149c0ae92330f05520620485d6a24b0bf4188477d8a82449227ec77d09f949560c7809b02024952970c06725c151fe8fd8210a8fb16b42a75435807e041c0b680f102ba50d403e538790ee0e1c9c3803705720842a3dc18b08fa38caa3cc4031cc551de04e826b01cd51d61fe831906e551ce1cc9060a8e3041c0bd815c8dc70e441f286e283ab091c12181d50bad386e2ac81811c3551be08b8db08d4b00fc3524f7383163dcaa36c3b901fe157c9fe54638aea176239ec75b0e79377ea318ddf28d944f6151913ca8db1f0481bc01d206d51ae94c936b25c54d861779360a8d303cc03f5463903a199440e883128c61232a33c737236a04fa0ffc1ff0b4551960ac92b0a39703c48e55287a50e01f2a31c8370a3a2042a30d0d709064372a2fc6090c020b3aa2ec2830cdd4b7e96f85a4a8b71b6c2cd42f9830a0be2703c29f1c0d51660878da2a3b309a48ec51e380d6478a9b8c09726e1492e034924a9e9b01a47a6545782fa38ca36cc6d90d0e01ec0038202a1df024c877545591964a62a29c05f28a3474c098544f80a20222a26c43d02b213f2a25c1252531477602f835a82eb05d48ee9298a89306cca2243cf879e142aa23c53d0cad5116181830101cd510e68d852f1f0b3e1466184cb1a4d51062ec86990b6550fe04c809f07f150f60a484b128335064257543b9a9e) (q (ReplayFast.packedGroup 6 0xcfc2c483c50cfd22369ba84d710bb017c235482da3aa10d48f047e7887a20b2366c57b0bb102c636680b102e23ffa3c0c111022a14323b7c44311191b360b980b08d7705cc0b68e788bd31014486452b88fe515a242c40b07090f0ea22865a8783067ca548555058b0bec47941f783ee05c40b68e9683ef3a0c0b99002835706ac72c415b82b639320e0ce5d1e2a05bc79441af9e1e05bc79141ab9e4a05bc788415b9e0a05bc78d40b19d2605b473f40a5814a2f340ed8b70814b077c0ee8b548037010477540018786068c0769203014a006c2ab81af0d8e1a3c0fb82c5038211a42b386c5072e0f04058825502b606ac055803d000205ec6e341ab81423afc0d58deb071e42620d5c24d1e5a0e3c846415b80be3752058c3c3034603b490180a50036056c2ab81af0d924944363868f03ee10ac16281c108d2159c36283970782119c288805f014212140d5852b1baa02c22c7c21f0db114ae2ee857b125102c607680b10a560f8c2c7452b814214aa058c0b1015628ac518803d078a37ca2c7c0ad007a3cb46f5452b9246244c495891d078a423a242c05f0342248c09787eb0fce244c01a9131082e423c48e835d078a0cdc49541ab8b3a017c0d1831106da37540d5436d8426083c15c91fa83571a3c07681ab090a093412b80b11456280c816836d078a23aa242d00d1f763e748bf43c3834603b4052801b0aae06bc363868f03ee0f0402f833107860b54242436d81da0244805908102f601b41b6878a80030244000803d0f1637c41fe8df2890b04bc48c891500664a5412487052542175c3c9858f124d0f0e188812f00663ed21e0c047015624440ed891486d700c41ae4369807a02aa0e0c36908560c7c0d1801b08d2159c20691bb2326017c07680a50aae06bc363868f007a02b41f1835d0ae607021b4c1a3003611a4215833326aa11d42ab80a501da06bc364876f24a2056c901845706d2026c428836b0cc2133a1b4c1a3003611a42b3842b06660c7c20691bb02b6119c1b48113265d0da618f807500be00e48c9840d2376238c1b4436b9b82375c0be82f1821604fa162c0a50856246a0fbc1a30036017c1f8832122aa07dc16283ad06b90b160978033062208c67da946283ef006c05283f1123a0efc091833105aa246448a8fa5253107069f6812e83573ef484a900f0d7641ea0adc01b025b043c02f812e821b4d1412141098332416a00dc0ed2406029400d804508ae155ca52810d02b6068c9ba8921035e24b436486c70d4e1a3c0948de5025a02ac08481ab09c6246c06f89108357159c6d08f091b5d056e0d193750aae115c27291f30ace3684a548daf02f6041c910410d88ae155c076801b294a01140d1920326ea029449081af0d921b1c94286a70d1e135403d81291bca04b405583890212037c49684e523e6159c6d083332952374206fc4c30c2a0b7432091f923cd006e90180a50346006c06f803d021a159c271891a821b04340d1855f1e123684774817b239504360be91ca81bf4dd40d180df0abe3c2478b8da50732246a06fd3750ace36ac2718463066629b46d284831b2644546ca83d126623c34537401b834603b49019375014a155c00d91151b4212dc27284630abe037c78081ab021a1b146c98dab0f02100c241852b0cc22a7a086c0df01da06ac362892100da4454076809106d607dc3c5810d090607047be410d83823bd206fd11507120ccc0d183311b4a3be47c6803d02fa38d4490892d090a0e4c776873f0f9a190416a831080374dd41c48333034603b490180a50122155c086817b03561b2436386c50d1e1e0406f8da5007a02b4055801b0ace0f447c684e523123e241ff885c80370f8c033817b0abe1034784846d259a3be4196810b1f12248c1e183c100361e2c0db823104aa090c7ad40df81da02942ab920326ea068c086817b03561b143c080df02b6157c7848f1682b7155c2b383d11b5613948c4840310ba369a06fc0df01da02942ab920326ea068c086817b03561b143c086c924a20e240ad856707a213948c482f1058a05ec77f8efb08062172178c10b0f6e24b41b78661125222a4497415b81da02942ab81ab0d8e1a3c01e80ad07c60e3c366878726ea157c20681a108da4b342aa832d1242248c3258f9106d60dbc1e285e91f31037e03680ed014a155c9019375021a05ec0d586c724661b140488f131ba6157c96691891e2e0e3c7bd8f911dfa0ff40ad80df05e21e2a78bcda91b2611fc4904f13814a480c9ba810d1e12374a786c4f91b4d3c269ba855f033e11b4778c449029d374e03680ed014a155c0bd81ab0d8a068c048856707a213948c48dd31efa3e4c1fe81c10f15374e03680ed02f606ac362809108061e2c8c480ed02f606ac362878103823de442ec4f9154e198429441c184b609941308f430d323d52086c389066603b404885571b2a3c44033838f1e2a157c78b8181080606ac362878b021a0b147848f0c821b3ba42418920814b068c0b78173014a0e240e093750666374c0868da11e2a0e3c788410d9ba602941c481c126ea0ccc42e82ef02de05cc2ab84b709ca118c2af8ef11e223c5c0c08403058a3ba4241810c858b01c40ce948f029e0acc16082bd058a0bec0168021006a500c20b859306b93bc60b991151de23c060c0817d1dfd3bc688a8389066605cc0fb8ef11dfe) (ReplayFast.packedGroup 6 0x221c73086511299036e06d800f03223924078819d1caa01e4070807b0d0e1a2436587110dfa051c106949f038a393c72588171ca1051e00781911c92067c72f807902f20a640a582b7127e394c16f81ad0a3a221ca0340db801e038406d80d50082010c7258e57038a083c1068635057e051c847400f80f23914730869b001e1f640e6400f9c8a01e40bc80e11afa0734078800f1cba3f540a191b50d0e020c03d838f00823964358c8fd1c95073672481931caa065472f818f1c8e03840e6820f041a167414c8e6122fe1ac43c391d8839b39240c98e55031e391c03c81cd282a393a007ce611afa03c403c8179254a1f640078003000a492c373c25d1ca1003e03c87d901e205e4373807b001e4d22373c06700f205e407887d90dce49047238269033239527eacd7d00f2038472e847d08fe397c72c819b032a391c7248e6101e223f43ec86e70082392a748c0cf01c23a4203cc69b00f13b0e0cd865a8d3f194472f469b819e3f521bcc4051cc101e60708d7d00f24d0495140799afa019c0bc859d0b5a398472c840500f239140ce8197033e064472a8e471cbe39241348651012603c434f40799cc216b472c84051afa1a6c03c8e5f034206541bc469b81c208340e28e4b1d8635f21bcc69b1c9101e672c84831cc216740bc829902861acc39d837906f601e40098017249609a417e8e54a56b0ca423852a5880a101c2008e591cbe396c1cf8dae86f3120c1bc47d98532527c7278263012a038410681c51c96008c10980cf233635f43ec84050b5a396234dcd7d01c21a6c14c88d925451a6e6be869b2547392c761c2251ca120e60098e4f06f616749a5469b9afa03c472a80e1038a236447e93411cb218d47308269080a1a6c723819b1cbe197c328848310723b0a94bd49f012a393a34dc10b012605e4070869aa4e70a64106522d8b3a09ac72780951ca23984034825526861e2c3c386c50bde051607280e10c96194472f85530aae158c0d68e48802b062403482a3028a49a49409289002a081a0a2c00f002205122f3c095037a06e473d8e4b043e4c1c6be437d9cc2101420384011cb2397c72d84931cba1b34249837d23924aac29785410b7235cc2f3944319f235bc2628d32958b092c1128ac48cfb4a6c3928299056e461c7228e470cfa492a910c17d02fe47e672282c11ca9478e08c9400a3c30534722518f8a2215527d0cfa1231d472e00a8202a38f0e3c2af8e5ca38705fc12d878aa343461c8aac1631c8d42be04a826124d1425619386bca12308a4728508f86464c0a846c073003601ec725803b038a010c01c83231cad41a60cf814ea08b03f47ea503b80aa468281cc5cb04ae08f41259272a05f23647254fa3812a4b42282c06102f206040bf817d02f6397c72a8e451c8e10342af849500e2026c08b85530a9a4be432a8505057a07247d1502d842e087c72586851af940a62cf840524ce4a241ba80190051402e1f89154a0070fc472b4fff84b246cc0dc81bd1c9649ac7274fc1831a061472f85071c8d3eee9758e449f4f08947254479833a054c0a68495004239741c784791af93e967d28e492546045c7238185061a39527d2c17b1afe391a7d1c32300713e8601284789f3f167c18a840506f53e7695292969f33039c20686569e174c3c9d093170996272a058c0b11e153e5e2b585a49f2719945dc4f91819e466a7c6cf0313a93df69fa92b49ef7052c31b84ae9ef3255c4898125129d361e21e8d869eef00941c04f6d880e1e2a59fc665167d3d9e499893d024a24422f6c2630bd93d969278f4d1e33005c1b94f039eca25fa746c11d02c539f622c838b13513826011803706bd21d62b6823f8c2e08fa41fc435097a11723f0c83f10aa3e7c43a41c18fc2070243ac87b013a21d26c4c353287d07be00f802f03dd214633088509b0f0f149c784fa9b0b093c1268f3287df02a41f748f9a6d23c0a46ace8d1ff205c478c48bb82e23a3a0d5ce85035522566c388951b0a092c6c44895849a093c6f54851917623e446a88951cfa21426fccdf90b9638227b1c16f035137a6234835e9b0f361c6f482511c153d6e01b803505191b6e1a986db254d0cde28894ab0a15027604e809f066d3d1e2a092429e7f19845f647b3a56e1eca79cc0fd260d3cb64b38f29930e049448b4f1b8cca2f2a78bc66512853c56082818b027d3c4e330897c851f089c1474f118a0e469a786c10502813c265728c1703ba2d82386d0451766076c59f45fb8bf60a42380c7010e193c16398876c9e0307745ad4eff8cc22a5277ec661125d3bee97e94749df317844fe4589a43a162277ac68f1b593bb665e812514e13bae3b88ee9899a19942684e978d1e02b2749c1891c653a0e0928a789cff152432b4e798cc6280271ac97d03c227d26f9c971124204944e34de5a6ae4fe44f94dd78c6a0b4a2e8c77b078a17442fc8f968ef70f143bd4dd58506374e11a82ec9ba318849cb4dc7850218840fc82d723ce168c3cc86fe9b8304446d84dbd83be0b5c14087f491db16cc47682bb0c1936be249869691db09bc4764dab8a220e5c2854da7a68a09126d2c0231f81368602b80ba9b2b0bfc4244d9386a611aa5b8c411225928ae225832c940707e414282a6922b019c034806d1b79243600d82252071238e082817d244104b622192ab025a11aa33fc4370ada)))) (q (q (ReplayFast.packedGroup 6 0x467a103d2f525c216740218264839700d40e58405054239620e5c06b039a07b40d281171c8e024c08d81190dce00d494d86fd2436072c72a82071afa41146dc8e48840f07b403581171c8e024c3739269034a039401a800f040e39642cf902923620e3c14c82b51cb9081e252838706fe16741c492f4839703941368e4f037a00a40e58e5883db069407280d1022e391c08d81190dce00d405e818702f6061472f8e491caa41141378e611afa3944726821f039639642f48389071e0e348e38e5d1cae4ff424a83f10a220f020e5c4a503960e1a0d2c02d004e003c10380e7063a07b472c8e61006a06942038e5f0543129488541a5822e391c0bd82df1cc20a840168027001e081c07380e9058e393403580930dce00cc94d8787034a3e8c23c42df83da3964103803505bd069608b8e4702f6081c0f68e59006a192c0d282df8b3a0a961d08380834b0b1c72681171c8e024c373802d004e003c10380e701d20a840d282a51ca907b616f8e5b1cc20a840168027001e081c07380e9034a39541638e4d00d6045c723809302361b9c01a859f080a0404724817b25360c6c8d8878703da0a642e492b70be10b7e73082a1005a009c007820701ce03a41638e4d00d6045c72380930dce00cc20082df0c960f2c72c859f020239240bd929b1f461e1c23cce4f266617c21e5c2df040e046c08c803507960e1c31691c487970b7c3258e61080200b4013800f040e039c07482c71c9a01ac08b8e47012604643738475239e397c0c384f90d3a1e1429642df801e069472a82df02920c1a16fc3cb1cb2398420083bf054200b4013800f040e039c07481a51caa0b1c72681171c8e046c3738035070e167416f918f1cbd0f2e73082c71c9a167c150802d004e003c10380e701d2069472a82c71c9a045c72386e707fa0b7c72f831b02f60c760808e488637024c8d8949b053211e216fc093030e0a968d88299060d0a8616382411c99081e1638e4d048208ec1038e4f07f60b1c72681171c8e1b9c205840d1cb2398472f859f030e3e8a11dc23b05be35f211dd0451c9203d47284207822e391c1038187081a397a103c3fb058e393403581171c8e024c373929b0f0e3984103840f1cb2167c11d85c90bd508ee0198244840f045c72382c71c9a00cc1228e5b1cc20fec04986e700d61a843a6929b0f0e1724950820709f2397c2098e590b3e17aa103c3fb006a00841e683cb06320c5c1f18e592476395a0f6c50d07c1069608b8e47030a0b1c72686e70206009c0168033001e39840f680e901ce102c20684091cb2397c72d859f0ca213e40d287af0e9252543ea85c9048a393a0d2c40d1cbe102472d84f9018248f43c2815d0a52155c0d291bd1c9107b673081171c8e06141638e4d00d6024c37381ed04764a6c34e926924361e14933863308ea1ba472c859f1f3e370c1bd8e570712006418e831b040e0a6c15282a1284e394c3378d7d0f8e0e3c3208e5d0c8e27e2374c475022e391c01a8027005a003c2528e5f0fa613dc27c8e5b1fba3ea48cb4633822e391c04986e7030a0b1c726806b04764a6c3c3921b006a18cc72f86e90b3e442c72c46e98ca20b1c72686e70066003ca4a85c9048a393c404829902a518ce11d80351da23964a5482c71c9a167c08b8e4701261b9c0c282990b5f46c4120d02d1ca108ee08c8117080e10142008e5f1cb2396c8e7949c83db003c0f686330c6a054a0f6c59d1cc2045c723818505de0b1c726806b0126046c08c86e7020600d401080330c1a15ec2b982451c9e06f417285af047609042e58e5b0dd21a747d1923d02c207b427b8e4b235e077472f865f0ca23282374c119022e00d4013802d001e0fec203840507b6397c72c8fa9239e49322d7c0930dce040c3749271247a4afc0b08405080213dc72c91c91cb50b1e08b8e470126046c08c86e725a20a6416382c1056e183472a8e53030a16bc72c806d25d615ec7308287080a393c1728b05230f4a6c3929186960b0a1c7278021004e00b400780e901ce466c2048d7d1cb642442e58b048b5f4b4408c811b058e183401985af041d16c62d785b10c194bee00781531ea318cc7a846e78dce3982975c033041d4b46019820ca56f192c18352a5801e053a8ecc14f1c89442e1d0924c8aff0a24885857e8bdb025c9b8929b0b3a1e1c9a585ed1c9d3f56081816326113db610f94689e9b010c18a8405071616741ba873b0d163944079807c9d2303c403e485fa696393240bcf4d06e51c4607f808c8d3716b472642658a9e395a007c00f0d3635f2007c00f1c9a01ac0bc82651caa064c0ce8199034239247228e472612397c07880930e22205c72c890d10be46d43db84750666394472b8259043e010c920485f84ca39540d08e5f0332064c72480f1121a391c049800f1c9a01ac0bc885f0d3924362038e6090bf003c72682591ca1205e1328e550332391c04981a11cbe0674722800f1c9a05e4201848326be3942388c389075a0e8472b8e590086217c7c742659ca21c4472281911c9203c40cb8e470126067c72f800f1c9a087c0078e4d04ca01ac0bc8db91cc23db437a4711801e393438887d9843e3942388c00f1c9a05e479382df81e639420e6c0f501e639248228d7c828f03cc00d40db81e6096c03cc90d04961a64727400f80f2003c0ce819f1caa397c06d8d7d1d22) (ReplayFast.packedGroup 6 0xaec72282a50fde4232152c299001e04f634086a91faa04f20d1c1a305de0c42132c21f039a4a14041423b9c8a06247dd4141880a397412e81cd071e050472780950476393481685e8847739741c7923f10de395415b8e4508fe06247b2414184ba07340a0934b205a39320dec38f072239648c98e56837315d42cd4141871e17a442f411b829e0534248849b27c5046693a8e4680d71004398947508ea01b404b806b1ca103068ff8e4680d7009c00781cd0f1606248ec402983024cd2013c0c11cb20de47308e510182396408d8e4d0b3e050472f802904ca04640358e450dce009c016902d03da05f48a18e488053046408d8e4d018239640358e450dce00a411d8e610b3e005472a826d1ca2393c816825f0dba1cec99d8f9f1cb6462472b40299cc208ec0148e470282397c2838e5b09ee046408d8e4d018239640358e450dce167c00a933f1caa172c1368e4e823308ec0608e5900d6391423f8e5d08ea050472f8027005a04640be81891c9239548a180e5060236ea08cc11b1c9a030472c82a51caa04641368e511c9e398404a81bd0b3e40b473d411988ea046415a8e60823301ac722811b1c9a0a9472a80c11cb211fc72e82c705be39440dc821f02310b7e08d8e4d0dce00cc7d18fb51c9d0b1e2cf8e60854b01ac72284750236393415182a51cc1046608c8e4a854b0a9408d8e4d01823964373859f0b5e0ad60608e59023639342cf81411cbe00a47238035004e00b40078095012e20ac7278e5b0822141c1f080e7279617547c342a5823639340a08e5f0052391c0608e59006a003c07282a5012a025c7278e5b0a0e0f8473085550baa167c7c3882a854b394408d8e4d00d6391403486e724d24a2473080c11cb21b9c2cf902d0409046e08d806b1c8a0a9472881cd04de39540c480291c8e047c08e8f512459046e0a08e5f054a09ac7278e61012a1b9c72881cd00d63914034826f1caa0624350874d058e1e2c36280e5020600cc00782b51c92046c0c484750e861532163c0291c8e030472c84f70a0e1f5472d42b5854a09ac72780950dce39440e6806b1c8a01a41378e5503121a843a68e6101ca050472f80291c8e030472c82b508ea11fc72e85610542469c72d84f70fa90ad61528e51039a01ac722826f1caa06241358e4f012a1b9c081803302350a960148e47023e00d40108027005a00cc106820f0b52503a150c4111e210996013802d001e03a498041418066099472682a104de49cc1328e4d054209bc0358e450316030472c84830052391c08f811d0dce040c0198f730d661cec0a09281012a025c0098e4f1cb60dec2ce8287042a1754161860c828300cc0a0859d041d0a8672a80c11cb2040c0358e4505423dcc359873b24a20994726818b090601a4373823b250242bc41c42a184ca393472881cd053201ac722818b018214540148e47023e00cc108820d1dee48b2132ce511cc207340358e450316030472c84830dce081e2cf902d03db1ce4a4c837a823347346be40299cc208ec0608e59080a0464726806b1c8a060c04980690dce4a6c90d8e51205a081c0148d7d0397001c92041618c9617ba0a0c0c11cb201ac7228103004e00b400780e901ce10342048e5f1c2e396a08cc23b0282072c01981ed04d609bc7278e55023205820f6c14125d50796206855f0a99072e060814586f239620a0c0c11cb200cc0a0826f0476083414c837900d639140c180930dce040c9254141847601ac722859d1caa39842d4814100d2030472c840503061b9c049929b0e4a1e2c3628103250211d40a2803302c2090c727416180d6391404981830dce01a48c34145830609ac727814505f105060608e591cc210140358e450306024c03486e7020600d4019800f053239440e6820d293e4afc94d86a101ca393c91987870e760b940b084f70bb20f8472d83190b96239c1bd85f11cbe11d480a40c1828201ac72281ed1c9a0a8c14f8e551ca603040be830d1c9103060f68e4d1ca21b9c06081cb0b3a07946be821f00d639140a082a31caa07347ff827d00223e5437c41ed8b5a072a0f2c3a90042022a060c0c103da3952060c0c11afa072c0a0829900d6391401a82a31c9a527c0f241ed818235f41fd81cb006a009c00780ff261607961be86bc818303040e585ad0fb23932060c1e50182031c1fd81cb0b3a01ac72286e7020600d4041838906fe11d409f91b50db21a6a0f2c03507f6040c063806b1c8a1a04354813f08ea0e841bf41cb806a069620582a48283102c01083a10282022c6be41419ca2073401a83a1070216741bf86e7028246d42c7869a828301ac722810308ea050208dd28102330a64108406b9cc239440d280e50236046401a803300d639340e58e590b620e1c0a482108397040c08b8e47034a01ac726826f1caa09ac72782e503da073404986e7039635f403384050d3a48f40b084f70e46079417b864b0ca20c448c88e5e83cb046408d8033056e4bec10841cb834a03440f2406ba05a07340f681a501ca045c7238093006a072c72f840700d635f41038e5904ca16741d4838084cb081c72c81cd01a206e476d8e4a840f07342cf81b90d0a392a035c1ed00d6045c72380930dce49a4933929b2436003c1038e590b3e00a48d8801905320dec23a8152840f07b408b8e4701261b9c0d280e50236046401a82070712)) (q (ReplayFast.packedGroup 6 0x60418e406b801203a416381ec8077394415a800901d2032c9458d7d004e003c0a68637056e0afc729822900761a04846403b80763964728800f004e05341608e5504b60afc15a863708ea01ac2ce85a9003a183424f8e5e80d7003c013814d0582395400480d12682392c94580db1af900ee9458d7d1ca2003c013814d0582395400480d101b61ac200ec4030e620024074928b1afa019c1bd8013020209843c54015863e0dfa004c0091cb24a2c6be8e5100d6393410f81cd027a16748c98e57008600548368746802b00ec0048e59081604f42ce83810626121400a8e5b1cc2003c03a811b01024c2c72785cb003a009c3eb83c909ee0f8c90c81411cbe061c0604141894a158c777413d802a396c73080091cb2102c00780750076046c040930b1c9e172c0358e4d003a394412c928b1afa087c254411b9ca201ac7268259039a005472d928b1afa019c73092130dea087c13e40819caa102c0078189031a05fc7228e5f1c921b3c25285631092154a01dc009034500560048e590102002472c859d074201ac00780091cb201d492b8e511cc2046c1388e55064e027c205801d1c9a09640e680270d2e46ec23a80151c8a128425293450cbe00e401d811b1caa002472c8697003a39440e6806b1c9a096423a80151c8a129472f8651031a4a2c6be821f00ce2204920411b80123964193840b003a01d49458d7d1ca201ac726821f039a003c9858e4f0742442c1b1859d06ea097c2f38e57246a010c3408f6d0722397424c8daf1c8a062c72f401d8012396400e8e610802396c040c3a106c5007600780091cb201d473084011cb60fec728806b1c9a09640e6928b1afa087c00e823b1caa4c2c1be807f87421a5a00ec0091cb2009c007814f094a243472f4009804e003c00480c700390026013800f00120a648f08081001201fc72a806b1c9a05f414f8e49061a394a004c06b1c9a0b1c9458d7d1ca2087c12c8205246a1a0436e87270e7602040e68e610cd60e3472b838f1cba009c0078f3b00f6392c004850506f6392423a814f1c8a062c72f840d02c236ea040c027001e007600e8081027a0ff42018e5b0236397a09ece5100d6393412c81cd040e398208dc40d251635f408d8389071a471c8018430823739440358e4d04b24a2c6be821f039a17a4730401d9cc2046c2ce928b1afa39440358e4d1c8a381c12c821f039a003c2f48405040e0e3c00e8fa308ea120c72e8e4f1cbe157c20685532616212208dce5100d6393412c928b1afa087c0e680671cc2167c202882b039646ca03fc1891c8a01ac726829905360b92035c1a504d6393c7308e51039a4a2c6be811b071204f4725806b0452394c1d083b7075a396472e8e571e9a0502035c38904d6393c04a826f1caa398412a81cd251635f41d083ad1cb2395c2028315008601fc9708681031a06140bf873100d6397c7238e4906e6396c2b184750541068e1d08e58827b0104112807f0d121bf413c411b834a09ac727809504de395473082551ca24a2c6be811b1cb216b48b08fdd06c60cac72d85df0802172c09e886f0532113443b82bf1ca639140c48670827b393c9458d7d1c96089417c411b834a09ac727809504de395473082551ca207349458d7d00ce101408d813d1cb6402c19083f123121724a31835d1f82018494d8e4b259608f209ec1a504d6393c730811b1ca2073409e90391c9504f60e28dcc8237046c0d28e61080a09bc72a82551ca207349458d7d00ce395c021838d027a396c035868100fe08941148e4b1ca621bc15b81410c8e391417b81890d3e17b209ed28b1afa395c1c6811b034a09ac7278e51027a21bc5628e4a827b4a2c6be8e57071a010c08d81a51cc210141358e4f012a09bc72a82551ca204f472481a3044a08a47258e530282191c2b28884834707349458d7d25c2068c7e08e5f1106464208dc1a51cc210141358e4f012a09bc72a82551ca207349458d7d0b3a16a4104831b1cb60dd472b8043062a0e3408d918486eb1b34805431b9cc2393c04a928b1afa0efc2e583190bbe046c58b838d1cae373472582f984962b4a08dc59d080a07349458d7d00ce009c00782250452392c7298dcd1cae0e347a683751cba499c08d92690312391217bc55f110906960398e51039a4a2c6be8067001e495c72d8097034a396417b83fd063208941148e4b1ca639849a0923f11b20adc15682b904ba16742d48e551c8a18340c4926924ce0dd41bd87cb07120e3c1c684751cbe397472b91c70c8e440a0d2c073001e102c07380310b5a069217bc073001e0efc17b8e5f081a51dc0738e4f1cc2172c2ed887a85ef3944013800f1cc20bdc12e81cd251635f403392130dea09f612e827c85ef068c0c591e084f3095c13c42e59f4a394a16fd1fb041d09e612582788577097493442b5804e4a92152c053011509860c08e488347062c0c691f8827b3944130822f012a4884078829900e6019c013800f027a08940d18e4b0cfa07141fd82a505be01f415a8e5700c20aea16fc3fb00e6009c01d80431cae0aee87e947d1cb60ff472c42b587120e341c8890d1cb2397472f85ad25e50a96013800f0d021c7c8d0413da4420a6472881cd004e003c15282b505760adc15c82ad1c8a04f484642bb9ca20a940d18e54856b3954727809b1c8e0b9443042a5a442073401382c10586) (q (ReplayFast.packedGroup 6 0xbe622582f880370cf400d45b18b620b4a374c919024a266217cc2f90a151b9e22585410fc618bc89084ae879718a41e542f988960be496d46dd88c24dac16046d9a6d60a52367c1991d191af643886b1892a448496d46afa85e14bc7db46a59796132c5e0411d823a05a233cc43d0cf10da60bd836886f318641bc469f82f650d22f8c0e10be11a6e1fe90fe8bbf0e7c2ef44d581d6135233ec47b28f119ee0b694708ce3192c9e945ed8c7617b2335c3b91131197e3178e7e8c67110c4464611820a46322fdc28b280517c6180936c8bdb18443ef4325864a4f6a2f5c2d927ad17a616c8e388bcf0c7c95a45df88160c6a2eaccc919be147466a45af8d5e38ca2d4c3992431046628381188b4701748f8436981da3d8a178c12f0266017c96c418383060bc2126c24d06d1163e0cc930a8a53180c43441a38c0218240d1452784de084a1e0c56b097a0f02282c31f247512e62a087f11fa249f2256c74122f512a626d84a580de4572248c62306de15ac0fc85a489131884501425b8a2a0dbc12d43c187824752105c1570a2103060ca80c083af082c0eb4479899247f2172c2e508d5113620e83fb885e511432e43e1860221221e5c12d09610f069a7875e875314cc7ab4387824a11821bec58b26f60b021bcc56f0bc2168a1bbc0e70a8a0dd682d850e864b0c9426193e0864b26a425e89aa863b39b49ac89ca86371594900430d80be37a217cd12109590bde898931c85cb306c2b342cf9eb6401a165c4b1021e4f52163c05f08d25142160c28305290afe16682cf04de0b7a15dc26f04290ade2b5905e80df110c955846b00be0d7401a8325063e12ac258819f029a01bc45242b5a21e1764177814085630a143dd42a3a2ee162a150c1e10f1e47dc2fd858a84fb12e47eb4279892a4452135c17d035109962b5861f0bfd098614193d884bf06e4907884084b7187c24485a48413058c0b4819b0a15001e2008006840b08141048b1e84b302841268eb88483401c1bf423b97ce2f7419f8bde84134d1c10283391625081e128824d2115081633d9346840724a44e7812512f103e607c80b88403049474441ed8806156423d83731e0a13320e6c62d0cb5072e1d09218838b0ffc2ac8526837b041c35241ad87fe4c82015c067005506960889430816b03e402bc0570169068e8038382827b077c09e8296831b0f4c2ed416182c206346ee821b2095063611282171bb505868208dd9043e40fa0a2c54b034221220a1cc0f15c62d7c7fe8c10828308bc174413da6f6163208dc539110d036e06d89f113a612e44f0411983364e4a06dc0db275e272a06dc4c71cd503068de85528107180c30582cc810308d475c4079a04215bc87d406b9c82390c3288e2e80830f1493287e680774a846e785d6804f0a0c0f08dd5046a236c0b88294803704947e98460803312f47eb40118c121804165400f822247fa004c0f50575001e18b931a800b124424d91fa80071b9c00480050202000a002ce51251635f410f80071c99000e001928b0022396c72483791cb200647228d7d001e393400286810d5248d41d0869706c611d42ce91cb0f6d00462008e60800b39240078e4d003239149458d7d0012394400183791cb203a403d803b0742001472b91930666167423a858f236a1eda007c00f00120344817928b1afa394400480e900f1001e7288003251635f40038fa6801f000c14c800f1c9a00647228009251635f40808e490f6a3942007c29906f2396406380191c8a0024074928b1afa001c7258e5100361a04354814308ea4582003c00901a223f40a24003a51635f400780031c9a001c00882b12122394a008d28b1afa48249514007800e006472281831c8e003c0139274800f003c0018e4d000e0064722800901d24a2c6be806724820014020924b1c960a640354007804e024c08c4003848200240748e511c6e090400480e9251635f403d80110006001a008c009003239140be831c800f394412080191c8a002407480d3251635f4033878b24d249049af86812512001c23a808304060e241b7859d070a3962007ce51001e4a2c6be8011044a087c0408e4b038a3932008c00901d24a2c6be80191c8a39540c480111e4e3932008c00f251635f400880411c9601ae0e2800901a20832008c0191c8a39540c4928b1afa019c00480e90022490201dd28b1afa010c0354011801e395400c8e450012034404a80030022393c01d8e4b038e02040358681246a030446c8e4c81830a8c1004081801203449458d7d043e0834726406b801203a4945807b1af900ee00780191c8a39549458d7d044a00ec72682a310b500ee94b800f801e395200ec5610541003e00e80931c8e009c0078162803b0024074928b1afa019c00c8e45031249a49288299004e003c8bf915480330ad400c8e5909323974728803b1c9a09649458d7d043e0024074806b003a06f4365859d0db101ae9458d7d1ca200ec72682650d92007615a80191cb2129472f84991cba002407481011c9206042ac81ac8033394401d8e4d04b24a2c6be821f056a11d403586810e6248d400e82c7040600641bb401d80d61a04728803b1c9a096415a8475251635f41c78e5d058e125400e8e5e80d74a2c6be8e510076393410f82b508ea0024074806b1cbe125472e838f010501ae12c928b1afa087c004840300d6) (ReplayFast.packedGroup 6 0x2314390c4291b090a8e2928324825b1c9c6c78b17025a2c5c393872114d219945c182a317c919fe2b4867e9023199461c4727884a0502096ccef17162fac40881e102591c865f387210e4e0b745894b7d85b223f25b8cce31b2a30e258bcc7d18f22dcc52e8bd10547078409282a323d929a63328a7091db199466a4245848a230e13686588f5b236c95492588ef315eca20412d825a0b02151c75f0ec61e4c38482a28cff08bc2ec44878d2e51020a0c14111da121c65a8c73195232c42b68ddf16f9121e0a088ed090e32fc6618883161630cc6de8bde890f050447692c306b21de4243867f19b615b43d691f3096e20e43a08a6e8f5b01c4243867f19b615b43128b0f11860cfc61b85b919b239140fc9089086610d43c6947f19921e64873865f1b0a374406885cb1b4e430a33fc33f0cfe2c5c3d68c3f23e612dc9c281dd17111eb621b8e450f591de666b8c7d19da10dc1e290330ef2220c61d47798ade1de2476c6250cb23d5c405c2e904da07546f58dca8ef30a14310934d0ef11eb62dc8cf2890f31e433f8c8085d3176c40585d88283121c6568cb718e632a4658843714d2050445488491116220c28a82ef196a30c42b686170ef215b43d6871705d223b20a0ca69086e32c465b8cb30ad6184c0a08cb50f5a19bc47687170f8e220c6188b710cae196428a82ef0ef20ba62e582e896e318bc65584bd0c820b645ee4a6985062f72476c7ad0f4a4e7c11a8b7c828332dc6598613196215ac21b888318620a143d68717028214544558a688283220c61882850cba195c177860102821762445c8490c5a15ec476912c890f385c4d885c70c5a22a4424888306022dc44458cdb197633749e28c370ada0a1430b86650b12335421a84871991222e45485151106222c6618cc518660f142b682850c2e1de421e8cb9090e391a445ce391115390614286170f5938e63168e390cca33942438d1b270a2e240ee8b1696e315ec8968b71232e39041ec488b99f215b421b833f111638e43c6860f0c6219bc1428c409c8f199465e4e458ad60a1431085889c8300dc86048eda32e37ac4764e1798fa31d463c8c83067e10dc7208c81078a391463f88a91c2e14548f44e45867e0f0463b862f1c71390663a84371c2e203c3ac91e50cca31ec2928c77078231fc45493b5225919fe9a6867e9c734e8c33f4e3780664e3270bcc75224e12f4703c52518ed37ae30185030cad377e5ee8a6903c204941be4d8f99aa199466e4ac599de199467048718cca31ea41bc125158a000a418c357119e11c2414c0bb103601640dc410987a604242874823998a4f24677481d94720784539467380e219ca408ce8319890f56299865686ef0f541bb480b8b025212402c4f10c5e4b6c6bf88708fff14cc2b34349869211aa3fdc57b0c4e3d5c89685030d2e23b23fbc10f029d1fb68f1814e8f830c541a1448d9e86367410d8f3280e31fb403885c51062207416a848d1d2a0b6c3fd448d9b1e171403843cb89d247ca038c81d07961f04246851505aa377c0388ed88f831f041e5c81d1d8e207416a8deb1c0e207476c8805103a0b5441887f7106e1ffc42191f30b7e13941418811096e16e4411880b0c3610d41e588289c0f198441b881d05aa37ae74a87fa903b39bc81b88310cca10ac40e4b0584363f12294c4f702b90a4e2978870817b3fd41494075960a3fca039c0bd00f901c603a807300e214a495c4de9843a37aa6eec6270c91376e0ab94929bb3048c2394dcf844a38126e6cb051fe1370e3c687970e261bcc384802695ef184c30b8af69b770a141418bca872b15ac1ca4d85a88a443a6b4d3b9174212f45cb4d658cc235a264ccd65046a326247cc70d1e11235646a88f89afb172c88d4d7781363b9a46ac8d502e605b473b48178152000a125c24b1d490c1e32b830680273d94009881699bf024404b8e868a07140c208832c9943025404880971d79306e8c08470982311fc23e912e960b2c14241847d22c52c168b2847f22cd2a163308a84958b4c7409a859a8e7f35dc13243958f261cfc3cf858d072a086c2d24a6785721832501c36f0355272e23e8182923315ac0ef858c921b146c28b8cd291fb4b1432048e7a0d20b4a446d06315d622160ee81df16d1220632b80ff07764ff243dcacd0cca2b52436cd85000514c6298850e90d346dc0c1407b807e03c403d485fa4a626da42dc1e110b1210634d92f728e920e619f8feb20bd20ae584839708d9202623d847d1fd91cf65b8854c872712ec8eb873d07251fc62b5886c8fcf09042d947df9b26181c95347d98b6204821e5c56b274904b69b591ec80df17142df806e823f05a40b3816b023e00d40718381096901be314844309b6476c1e5915d025a01bc1a494188fab066c0b345b182d2047c01a8637023a059c0b580e303364fbc0cc85b10701160e9fa80390b0622921b5c01f06d51f4e2b78dd08f9714ec7bd4149952a132453d41218c12181c0a481208f7721bc13847858f0a1b2227ec4fd05d51ed68cb832d09611ebe041826f0a511d2606b93f50e911e3e5ed8a67024a323a28cc0610b3214623c2d25103051d2631b92371ef91d0e07593628e83272409289728dd31ba44b447398886465423547279fa647b2392c9d3125a04944be46af89ae1abc9ba40af81da02ba391c609057d1c7e74691df02c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273625e89cc8bf717eca0946d9886a049436c845c94db1c843064a69886e4eb494c49b58cc24aca438c66110950b9622182e490b7135c7e542e5a6ea135c172484b803226e240ec3bf21c11e462ea851b0a46332a1fdc66319c10ea63308c8486ef00643308cf085d32b14535426587f644b200cc883003101be2dc806e803300644da89388033099431281eb001a006440883a906ee0ba233fc4e523320c243ba43a9801a189432c867f1eae0c0410988110f220ea41848881130624e493782d712d5204632c8301060610a4422480ba68a09223f1d007233d1e4640586588bff15b42ff4265936e2c3413245ff9b86162a132c5ff04ca26c400c88710cca1e42105c3bf04151e465c18cd51b7630e45f2884b03c2111416c81570f2220743f185110f4a19fc1df8b1719c917fe58685ff04ca26c442d815910221994425c28517062f9416c81e1103a212c93f485b84ca29a240ecb8319c6216c5f2473d8cca26ba174c62f0886443c32b8dcb05d117fe43882659362265c1328b0d0032254c4c182850bfe1cf414281e105b20a4442c86ff0e262074316884907aa0bbca1c8cda903b33cc66c8dd5088a376a39ec97b18622f8a2ffc5250cfe25ac14281e105b221642ff8cd88cff18b4243c57b090e44b22ffc4450a66524c32e81572559099658689b1132e006429294b304ca2dac33f881d02b217fc21e8be1199e078416c91c08bff0564142873d0bfe25ec679887583c241ba40eca3914da207453b843d10e919fe4cb89b1003214941328b6b050a2dcc0ac867f087a2f840f082d910b22f4493f467f82b219fc16c896a8cff25ac0f0823f0cfe3d025b9ca3914da207416c843d047e21642b48b7314e92daea598bc1149a30d414181e1087a1cf496e8c3c84cb52cc5ab8a2317022dac141843d05b21cf45c3856b04ca416425b93b0986308d42228533292649f40ab83bf05da4d7492c45ff8ada08d42ff4c1b85022162586c2ff161914061e2843d02b23ebc28042418826090239ec1591152212428a82ef23d5099630a82830ad609920a2c8a9028a1cf25e8c84b199917fe75985fe97131964405865696ff05649b24b73a25a18b42434b71a59a14cc178c78105e12c5e11a92588567150415949b5936225ac4c18dbd13692c5617f800d10452c3e29f865a84cb09942c487090662376494c47e78c0e182c3f3412d825a246a586c8490b8d230e32f88c295fb19945f24ac594f212f4536407180e2306a52ec0711aed160e03885828b4701c42d1474980e21d222c7c0710b1d230e0388d84917f01c492b48b380e2423a455c0711ef921160388f98907f01c4a07483980e24a4a411c07128891fee03894488f7f01c492a472780e243f220bc071082d1c8603893f48dbb01c442245b380e24c2a298c07123a1144e038925e883701c48a140e780e2039a1e1c071083500e60388038847701c48c0414185de443a096c12512d5009e19f89a6803304b400c8377004e32fc0a083a917be2c2c2dc8cc10ad6077c14184ed0a25009e4d88019028204b41d480270b7214c411d83c3186a333c5868dbd17c10f0e2d98a75162a2fa461e8125078516ce30f856b086a16cc36e828303be49e236ec56b16ae2f047fe8285243916ce21a8a0b15de2b6c82c81250eb24b8a298ca7119ca2c446718b8317ca370c7fe423b89da47ca013c12d003226c4312814111060f0432c87fb0612466425b80270ad608ec5368cab17c2049441c402797d229d46598027162908ee21a81410ad6187c298823b0506408c78f833f186108ee0a0823b1c8a2f02298c141040a391457743c385ae51aa013c33f024a077c36e40198032009c66284251c8d009e0968377025a00641e0842502820f0c2988cd119ce33e453c8beb024a4b8c3af87590ec61adc3898709004e2e2a298c665199633945f284350c2a15b41418eed0f7e11363b0883e878700642128ac487830f4c0c692f103aa18044614019825a00646628e4700e222fc299844c803304b400c83778a8222a4159401987860ddc0a08d17158a006465b8cd1209e33e200cc665195e4eac6658ce5078210d400c86150ada2dc43ac82850cdd0f0e038812d0a663c1c226437786b204b47408f4706ee0f0c68b84eb158a20f42d98665196e208c5c5853114f116ce65793ab14e22e0c298c0a91dbd0fee34b85b2878701c4740853307f50dde03880e501a6038c1bb42b38c5e1af4373427d8566523a0a0c12d116631f463a814115fa09f41e185b918f629745b98bd118fe04947fe87950ec24b8c7a38c7684fb050457e812d18ea31f46398bd103be0ea463d833f0b221e543b0827d18ee15047ab43c380e218942998e71084e0c0c1e1929120b614c20a0cc83028210944384141825a31f46418c7310e231d419f8c830a6622a463f83c11c0d04b60388141025a220c00685b911562c3c65d8cbf14d630cc6608727087a32e432f8720961f22ac0968883161e26c2455c8ab18e92c3e2dc8b1714de2f8c5878cd903be04942b5837c962f10dc2dc8983127225ac81189b2915704b463e8c7915fa16e421b8c7f17a2408c4418c288e4f15ac310934d115504b60968cbb18ea32fc6628b7f14d62f7c0ac81e10e4e0b7458547278506216493f884b198104b60388141025a0a8c68b865f0e4e131c46387208e4f01c41518d170cbe) (ReplayFast.packedGroup 6 0x99631685bb04c9288e5138a2514524cdc5114c6b8cca28b25cac14109110ac65cc8b951736434415845d182b21742544c62103f24b7c7fe4245a68a0912543cc6b150e10f4544499b9336267276ec665189139563328af29a8f19945944c6b886e10d454b499b8982266a311c62318b2187c63546238c42188c6a34e399c7239526a0cd411a4d3b6ea4f926e9db32574260895883a30844a4f81d10bb13b5607181629d9345ac67e4dab9a764b8c6aa4d2f9b560f6c99c80e30272143268ecd1d1a5e0dbc6624a1f943e529c19b4ec38152321a0fbc4db233106be0fb81af00053a7615d86589ce707cc32c4e5da57a4b341d884f28b0317642ed858107b109f613e8e5c9ca7059c0cc8ec29c8748547df4d919d3a3b246c88eb71ce63dfc76e4c91a0ee43dc7218ff722723dfc8b44769850a1da263cc86d1e6126c672989b0876b0ed423547d9889e4edc3ec4673a6ce19ca26ccc79097a131c64842b38dce13641594ec78c5e3d1c5c442b18ad60ac2339c67316e538be67c8cb7078a3372715c3630bad0856072821484cb15ec1324e2993ea0cf44e9472786c63b1c39340279352009c4d84bd19c522f447174e29a2b638a41c7915e97a30e441c58e2a943f46aca4b8bd1143d328e6518ca69d8f16042eb42f98a5e0be2762cfc9071e36d2393c38106c603940ea403b8e4e00ea717ce2f071a458a759c66513e537e696a850c896b12bc1d284b48c3b18740fc8078853b198c4fb421d843a0a743fe82291bf13a7e2cc85c69d373a6c9598cfc9d3726d483a49ad935a26e428d89ae9d2b19945db4e87871e06aa741c2f3125d056e0ad8d829cdf18840fc8e6e9cb7396c5a84e7f8cca252a73dc1f9125139be1e280789cdb06ac6c1838d03ee000c736816f1e1d39b6791838d1e4939ae6cc82171b35397e01a835e99df3c5c4a540118ae600421bbc37719dd3866356865c843715e42cd415b91aa086c0ad4e0da93e518a6fac9e113d2148c5004cb59d8a3b5465a485f9bea217a6c4c46b1b1208ea6ffc90d06212c5e58b894a9beb494c72f4dcf9c020e2c6ff409f8bb2176c04f8672914f373c4538df5043e42726e7d0cd1b9e4212705ccab1295381656b8663159935f63328acc8b5712142d5910a844341f4757824f217d0876110821d043e3832110c22121f235f488f42218442382a674c18900250a7e6748e048537386414d913d1fcd0a6e14f829b1fe1386697490e29c23446488b838d1c21346e68d8d4b1a6612ec67c4ce9a1d20e34876490d81a203840da45ab8b56401a3c8c229044e088483d45d58f2217544868ce89c174c3470c85cb1c15380e01f803d00050a7685e829d219537e66fc8e029cc312dc1c8838f1d3608948584e5f93e212fc4f04e5da952196a72dcb21078a2cea72cce592289225e19e8feb112d3966711838d2299395e19e93831e390e4e19c8392902b20e439088a4900f205426188069cab1b6c1a990a1241e3efa729c4c313b5394631883d49c9f00d40b14e4d888a385c1908510988f07641294c33988e130c6194e4b8ade5172518ca31024a2e72724c5f908bd37462b785e11ba1391e72384c909862fea723cbe1097a2f7a710cb9f20fe2cc2706ce211c4e172c7064e45950e2a3c1b78a6a9c730d4c95e4e17888a4f0c1e84e07923e12f44904deb924a130449049a7937a130c4d34d6783be415a6b2c2110046022a663c019198d07fe2b785e503fd1b8e07586e28e73135c39c424d81d60932665cd651acd1f2e3e58cca9913119c6444cf1803233c266fc09319bd377e22393ba9bb7019c92044a98c5212a2015c0f3005501e62f080788dc701243714dd9830e520a308c03f0c2107160c081c49bab03d48e14dd3933212f44cd4c3d8986277a5c3cb8707b6038c09c8c3c9b4f0cf419d89ba97a3038c5e843238c1a0c8c23391dc9b1f13244ea4d1f8986278a669cd1f19a612f46634d1f8986132468f4549a21e15244114d85a78227b26bbc2851ba533ce0a89491089211b2676c4e325b21c3c222948d199a0d1c1ed4c698e1241fa35dcc690d763122634c4c70982311a629c6150c2e315245dc6170c2631a235dc4bd18a5056e0ad86bb11763fea673cd25089a34fa62bc61318ad338674f893299b7199452a4cd981523ab266bc33f070d315e30a861718ad0b9629782e4956f198455b4cd5824a41aa668c6651831333e14282350ed133365c392cc999714ec1724cc9878a330e11a80a91d79150e221850b0a222dcc2a18e8c998304cc0014c678cc219946334cbb8cc232e63328b46889b512c092844d0e0d32ce08790689963038491148e78c62239c443483f869620fa656d0e11fa220ea655c6611299322608a8134802318043048607057e043c0a780e1033a004241fc57306ae20fa3e5c44309ae1f2a640c575089d31fe9a585d898f7199450940118af2083c0084c79991213046454c778c6e50f263ac4290832039a587c631060a2c3a4e6c9cd13b526fe49389bf0152257a639c0371f5930fe04182de987b0f442088b86986f00dc12141d583aa176a618d17919c92f4695e94ad07a12e1e2228daa970344445714b7f819e4e025b9c4450c1920fe11d883e96d7114422983db20ce143a58bc4c3127d154e2a9819b0a212c36217841d01cd217642e846c958b0684073483b8a5e20ea53bcb7f2531)) (q (ReplayFast.packedGroup 6 0x17d47c0864085d30ba43e486410bee184c66a8a5885d347dc3ad838708b6281c9df8a20854f07fc15384c905d10a9e0ff8bc3146e3c6c5aa85b5179e184c32087c90eb61d3c15382e98b822f02153c33923ae203c1f68bc7103a2f220ffc14103fe185c17484390c821f243ad82a703720cc48ea880f0c7619947f28c071e8e3032153c617028216d40ff82e9087219043e6879f0f921d6c4bd85c1054e290c5238a3b140a28e46e893250672475c23b42a7828216d40ff82e908722b946688e650c2e19043e3870b0f921d6c3a781f9054e0cc42cd86010cb20bbc244866517a50a9e8ea845b0bfa0a9c177910f08762d7221cc63b0b82300a174c1ff087228ec17481b91eca441a174ca050b6a291c0fc861712f60ba432087c90f9a1d6c3cf85c106f228e4525833923ae149451f443983fe24cc0ff82e90c2e19043e4875b0b821d3c21c852509722d645ab933716b912e6292843b0662166c3008659288e10bc58a443ba3aa0fbc5f8443983fe050481e85b5042218ec41e866117f22da46118373815207e41718eae85d3132425e85c117c2149479f41ff8502185c0a0863b05d207fc0dc85750b820cc41b985d70642521c68b8641087633543e4875b08710dce25c84c9136907fe174861706e607fc32087c923ee522c63d843b8456185c32087c923ee522c63541ff8502185c2da81410c76132426384bd0b823e1468b8a7119c62c44462948b03f215bc46187050dfe03a43cf870b03fe1f4c2d285e90556178c674437385d2185c1b9843a8973185c21dc6410f9247dca458ab286e713242e089b485d3050417481b91eca1704792866106e50ba60a082e90b8219841b985250c2e19043e491f729161d6c21c822b144510e65068a0f266e282a1b9c6170c821f248fb948b125d0ba631d84c906e6170417485250cc205221b9c4c90b6a18eca4587050dfe19843cf85c106e6346c2928cfa86e718ec151870b097a13241408617163633dc0fc856f0fa641642d285e90556178c21c843b06e60624a33423f8ade08fa23bca3f14963d1c52043eb824a4eb4a45427583f2076c0548ea2828317040a0425b8cca2dba115c617119641fa0d1c1a305ba0b6457041a3a85a0b6c35241418346050411582dd05b23952115cae505b63c6a0a0c1a30cca257412d81a315e616d457e863d0cca12dc0ed8141195e338c61c8a7115de07e483f828119ca1c14380856f0dc21e7c2f482ab1b8e08fc115822d03fe16940c485e308ee09d439a414195fa2bcc0ed825b034616d4330866509860fac6228d0d1a1e341414081f90e0205042f443eb84b6130c57e8af303b6068c2da86610cca12dc31d8ab122fa295463384430152197c31783eb28fe318ca1584b918b60f1475590830cee23aa558c1db096e16d483f87050dc21adc3a98ba11562528454c83eb045a2abc25c839127162a8a5d0c5b50152094c5c1822d03f234fc6b683eb1ad608d464d4b8387220fba57ec1a304b612dc2da8af30c762fa45ee8be518ae110c3328fe51796290c32f862f03f202a4a3f83eb12f650ac25c8c0d078a20f475a43eb83724a847a3941e84b716d457981a307d630bc332866116de2e0c5da8afd177207e432087cd0f8e1e7c38587650bd20bbc887865d04b62e82617c66516c10fae2da8af303460fac0ed866515fa23f432087c923ee41fc6174afd8c26185c63043eb83462bf40d185b515e618ec3328fe51796290c5f98c190c2e02a40fc86410f921f343a7879f1b2e25ec2b785a506de301c1f58f47078a30326cbc1b906620fba62bcb5709962d82579c1a31e2d2bbe0dc83311e460fbc966875102461c0c7794ae58cca2b92570caf309962bba0d1c5c103462b6e67082db157f0b744b341a38b6a068a172c1db26ed068e172863b05c63d8c10d885b28b6166c1088c570246368430381a324de11ac55f84b70c8251543e48d9715d90b9631d82e31ec60034172835715b62b8471d900b260a382c9378edb042200cc09793751c464f7c61e81db214d388e8548e23044a447271dc00d0c760b8c5708e3a9c3349bc709c66115d52b862928b71083a10bc4118e1906212b6e31d82e31ec6003426b8e1315b649bc705855f15bb107421788230cb92b6ea3f8f6d0c712afe56d8abf15ce28145708add01520dbc7674f6d84260c042af865c9ebb3d741f742e58c760b8c2da81b91eca3c8c432946305ca111431c8f3a9ecb15d4a40809d085e3c8c41185330cb93d8ea13889928b53d4689a8b8697bb2fcc2658bdc97d32fa42658c189e9b203c5544f439d1a37e279dcdcb06212f965f284cb259d1ece3d9874297cb301c2618be49e6328f4513907f14a13c9e23184d727e100ee98c803a9e4b19846c7489b8aea509c2eb8c7f283e229c44d84f09b1f363c4dc43238b260c8a791d18925413c2e264880e8b5f062c2d74d2d9a6234b47858b3089fb056427e4f1fa8c64a8412180e511e93c463bc8f0fa32e44b2785cffd173d3c2681e824890c30ce441647e18fc22182782c5c11e153bde64383c5192d09064548f870b76090276cced912c53bbea44833702c6038c1ed487b9d7e229c43d4eed8856171a773c0cf244921564538ebf10aa144a33cc36f0cf13b7e4f483c51385384e303859b08c60ec427844af82ca05ac2574a2994362c840548ad4944b07ec70082171c25) (q (ReplayFast.packedGroup 6 0xb2201dc5b5007503062b9883f018203e208dcf51257903e614481d6818318d40f982870492091c40581d301ca15fc6eb84a10fcd00ee0a08883023a030401d8001028218ec07c883d0546079c892811b09e645b4666905b2846048208dd423028200ec060800101f204747b181e7008e08c431b844306220a8c41e8299136a046c75c889504ae166c10d860928360afc11084990fba384212bc5b106960d5c16387d901621fac40a42318c6e110c35887230a850476a118141007602ac08e412199424ffc88e8ed3220a454c81a915701de095c1ff818709f2222492440c1828200ec000863b01f2048415182a7058a0bfc3188887061e08c4729828b09e63b9c05c808d1d7e21ec060836d041e119c10d428b8282161c221804706da125416986090516166c418812f1036509c1a587210fc2056c9a942a7824209ea151c0b7048d09ee3308eb2808f110c955885d008d08c67a88445199a0cdca2d84f30b26113a0f3d1bd240104860a08883028200ec05582d5023b17b432087c923ee046c3308274823719844b240f9881250aa060c1c1122502ae9ba86330886135c023d13518ee04ba01dc63b0282000401d80ab207a092427a8047058a0bfc1078311059203e48d28ebf114e24c2023c001207a0924a118046815718ec01d84f505aa000481e8249008f20f409985871d7e3de40018f3d1ebe3dac02381bb04ae03bc13d86f90dee1b4434781e701560ba421d403b800200ec060863b0282166c2bc82490266046c01080bb011604742788231058a221c587820f10a90476300812102ce14ec08f411b807603040a0859b0c1215e408e82c505fe046c10788e6823b04cc2cd85770af220f4217808d00c6214401c403b81820504000859b0af209242bb86071ca200ec7778d2f107a10bc0108089046103060a088831036514c08e9319000210bc047863b04920302118c63b018313c4060411d8b2600040a0811b007643aca2991d3263220f408e931502d21984a139407018224bc2b280b0823b00040a0811b107a00eca29863706620b54a1382a7055a047433082a30c2619043e4875b061e08c2153c60d0866198415186130c821f248fb875b167a116c5cf8c0503b64fea151c2031a620e1c611423184622cf2060cebf1ef23dac6d48f3d044a483201dc637195a14bc35e4001828202740dc857500020a8c1a8834b06ae1c8445292530b6a05040dc88830aea0304a0f85dd269605042ba82a303720d2c04e83570e4222941a880010c76509c279803a818318ec0dc82a3069602740a083570e42111497f8351105215d45b986310c1e2294000942709e63974091812f02221e040198df9018231fc0709125114e090c16a8ae51d7e515456142a38546000431d8f04854717042da81b90282509c31d800109ea15d463f88830077229c65d400183720504000803b0aea0d5c04e834b0e4222941a884b706620a8c16a93df11063c8c66683bf134e0f9c33087510e0609d64a6897f280a269201dc001028218ec25b8575037216d42e08e2b064a20ec13a4001807606e40a082a305aa0002151c575013a3c8ca408865224a0c4417d842f01cd00060a0888303720004791423182b624ba000c1410aea00ec0dc8357013a0d2c39088a50b6a0c3c5b982b90bae0efc2f686410f921d3c1a8942706621984118800102c22b5c50e80a9164508c61f489c4807700ec16a81410aea06e42da85c1207a31fc8e985d7283e08c418882c90362419ca17814e807706e42ba81410b6a220c2e091d318fe0a9c151803b00aa49bc15742a3854e0504441863b05460abe3308a1d05d22cc2153c5b50aea31fc0dc85c123a6050444182a70076015470c42a78282220c31d8e13054706e42ba85d7283e1704a1385b518fe226c4538605055e0a4c2784275a83e175a116cb611aee2f4a0ffc63b1fd105060a08ce103fe2afc0a041ff82820b6416d8932828305042da81ff189a08b45e28af10cc219946288c4904ea17042928c3284eb2db40ed88fd185508b623b81ff02820a9c1b985b5189a40f4108866104ea12e41518a91151e3cc451381f90ade1c140ed86e10f3e170411685a5071e29aa25cc665165217042928b0b09862c92151c1410b6a40f410881ff054e0dcc33082750b820a8c65484cb098634042928cfe854705042da903d042207fc15383730cc209d431d82a3176241fc0ed87050cca1b843a98cbd1f062e0c11642a3828218ec1514275907a09d223bc2a706e607fc2da8141207a084431d81b90b82206c23b866104eb2cc46818275152911de2ba8f650bae345c06e948684eb2e7c13a8d30887307e47514373828207fc3308c050cca2ff42e085251c8d0a9e1b982a70b6a05040ff8c4d0c821f248fb8439087641fc6a3443b8cca2e5a21cc6410f9247dc3308e21127a190414087c70e161f343cf822b17362e740fc856f055641642d2852509022e4a1b9c2a70b6a05040ff8c4d0c821f343cf8adf180225ec0fc856f1ba21694602866517fa14942e08bfb06de2f7a153c5b5028207fc62686410f9240f4108863b0372206c1538373066215d43a785d7077e0f9a1b9cb1d04562e3a153cadf180228f45f7837316b507fe15384bd099205040ff863b0cc217046328c350a4a310a174c125070d0a9e15381ff0b6a0ba42e08387024a293c19c8a4c870f) (ReplayFast.packedGroup 6 0x341c1b78d10860b10941a342bf9106508a158c1e127350abe44185e885430c1463a427583624492132c01f00620d7ca1f425b8a8a0f3a116c5451151082e0f5822a83ff2b6c0ff820b0d4a096a105c6a50876003433081ff0d4a16c4132856d0cde3c6c13a866517a6082c60682b10e2e390421e82a0841709d4332844504161f2432084b70e1e1b9c5f2420b8e2a1e8c116820b24b109d6332827516c109960ff86a504ca096e157825b1b7a35f2157d3990cca4fa2132c66103fe1a94132800d0ada19bc78d86170cca2ff45e98dbb09720a86603828b8852230a132ce6518ce4f347c941ff8cde099400683870d4a0abc0ff8e95054207841b086650f92128432088a90b760a2c2148548855f19bc31d8587055e0f0426386030c0218b42ec85f10486008c0198fb10b8d0abe330866f055e19942bd86cd193e32e4978822f057d0d860f08360870f19bc132897b0d4a39941e084c70c061804307862f0bb208bc2f88243004600cc7d88be50c821f2438a86650563290c5e58bd30ed23032132c6a50bba0e1c1328e950b0e078433284a11a4e16ec15c887084cb0034330866f0b0e18f430b86bb04ca3e4c21488c308ee35a4174864116ea0ac43e442658502185c00682a12712078433287c90e0a216432087930b1615a435e85d908521a64461826519ce136235ec63b055e16ec6b946bb8cc219bc1e083d3225a0aba31ec00d0cde319c21488c30d760ba476e43878d4a0034337897b1e36185c7328429118611dc3328bfd17a6301c1c38c188bbb18f466d82810c2e19945458a2d14c217740f085bb20a223f2352c4250cdf161c319463d8cca290a319c1eb068d17f62918d868bef02a475445f383ba094a2c4c2810b1117a673282dd1975178e33289ec8bbb29545568875145916c63328c1c89c707840548ea6868f16c444194230455009e6d3802684af43841b18256805b138c42d87cb0c664aac1a3812f005a043c3a483c28b632b6c115457f8cba158c188457788da2174815846a8a8710bc20e8b148a5f15ac544450186a6362227ec2d71acd0d262238348898f3a0440840798c3201e2178c2f12599130e221888e8983393c7ec44bd8cc23e32227c63b05c510ee30b8f1a8873407432b42b989920ba213ac23517a508ae13a8883057208ac13a84bd089e10e46be81e12732199442c8b4308762d02227c1df0cca4fa43fa885905221c1437f87090f261adc38987d10b1616442b485f30bf20cc432084b7089e130445484c30a824b6423b8d40898722a428a884905de222c6a98c9d18c613f455744c18942343455685d9015208bc46d444fa7d22ddc2278bb5056a11da25ec2b915ca0ae413a822b185e07743328bd317e6290c5e58dbb0152185c25e8c19115213042a0847712f608d49ce44c18c5a290c5e9888b181a394c4bd8e7302b208d480644bd8ad63ff40fc8a890f1a1c2c33782ab172a120460344a198c6306c6b5444f96de36f45db443985020a0c57643e785c60c4215cc275001a0ae4060863b1dd90e1e142856b097108ae13a8883018208ac13a8b3f018210e43328bb311f2342c555838719320f9a21cc0c1107a19945d988f91a162aac054843908773b1c23b443998be074421c8d6287cf02a4378422b84ea220c13a800d04560ae61f0884911520c0c289422b818209d425084bd04562b3c5818b1f16922854141823507ce1494599850105722cda1f3ca15165614942268b32845722ec1158525133e0a0c4af81db280a23f437f84b70e262dc41f380df085600621f3ca9b1a8a31546678d3884570f9c292844f087613044e6822a89832e8c2268b9887cf14941f344bd818209d42508b6317ea29144bd8bcd17aa08d414284bd0a4a302428082b9181d12f6060827509422f545e6828512f6307c2b788bb17fe12e42928c08897312f421a8f68894309d4060863b0a4a3bb423bc2650d321b32227ca571896113462a443b945e2a3454d84bd04550f9e5318c8d192612f417442bf8c76077c7a08665156605646ab42b9888a33b47a88a1f02350a1e4f784c113bd09d633089c508760afc330906304ea3e4c3328cb9050e1e5c3849295193d0a1e332906325ce4f1c6b685bb136909d606082bf0cc20ae421d906312ca0a843e482870f2e1c2413a42879e424b9c2c8858b06620cec2f9885b0c8212dc235860308560a1c1f38cf6887718ec7f280c1057e1984575888517f22da431d82ad08761e5c3798253045e2f6c11a897b0d9a3bb221dd2e7278e308c2dd8bec857325fc4e290630876113c38287930b220ae419f8b30889f3e3414b42b989c20ae419f85bb1a5910ee5cf8a35067e04948df43e7a25a1de478886af0d2d0e1e47c8c1720ae317a1b9cc690f2d0afe33080c113ed0ae619f833b198d0abe31d866518ce3f946b6906318350ab652580a917f10a9e7ad88e48547184c47e429386de3b8a143c661050d0a2e7d98c30850f35342618cfa84af18dc14986b1107508c6230880f04431d0449141f386de075e0fd8a251be105063038722823b067c45740c18b8205044418000808f132c4f9403b999a4b3496c8321170d000608e803b096e00040a081d71042494c2218047018211aa0ebc03b0282000408e81d70cc2079e68f89b883af4dd4319885b015604bc01680c0824311147a18b72823b3c9401d40f98322)))) (q (q (ReplayFast.packedGroup 6 0x85c512847f1b6915a66f8847f1b6514c60fd8225043e409225cc4b908fe3ef45828db680eb202403a44e19dce4ff226cce7b122d12f60108e5e8973289484c44ad927224fc4a38a031221121e293877488bf4d6c72c443d9d9e362c1c68ecc887716c41c143b580ce01b470f4395937227ec1b789e286fb1b6c060435f877a0ed2149ce3512c509d6301843a8023435c20190dc800b004400287ef106a0b743fc40058b7e00144138010805b2d345a8856f005908a658c8b4d166a28a458b829283df17848b841af835e07041c581aa80c7018c2cd41b1897a1c92090c6310b260482008c8832846220c00885b506bd00b659a8b5316422cec2fe8b5080230b540f78011005a10941be842f059900461be82d503de0d7c00881b104ea170418884f105f6144c2b341b186fa07bc00881b3084a0b32008c1ef05aa00440d8422793f227a44e1867913f906c613a831105f62c32008c30b06be0df40f781b1036617040468425107a252c16a8963072a00443fb88cf059204bc9a592bb0066176444a820f1ea2089c1148df501ca155484f439583de06cc0d882d5083a1594073846d1de21eba1bec5bf06bf00141af89f503de128400288c9026620f44df800286bf10940f742fd982629245b38bf717b225ec61285d0859b258c4e181330e4a02e440b892c855f2c6c16e8bec83df0abc0f742bf92ea0a7616e8942851f0f4c19b41ef851e07bc4f8428f910607bc73c42898dca1762118c0610071088e2ba92f080c7018c41c41ef910607ba103c223051107be2df800503ab0a744f6412186ae118c1a58a6c821341e411a878d0e2621e492d40058212001415f897c8213001415f81d503be042409087251346274c2c382c106fa1c1c2fc856b0ec2117c4fc8e29028716ec4db41218242075400282bf0286048c9ba842b000a161c2e38635090d042608489628287258c0ef89a305820df4382856b0f2627e40a184e083ab001415f894a828718d42dd912d0ef20cc442d86968243001415f89f10cc6220c50041098b0a268a002c1090b0e00140f780cb003e466c06b802f0b72083c10c41098fde001616a862b000a048432484e509d2210c08484b7084a161c1ac813303d60ac40138f370b2204b43ca8e570ec225c44de8cd7124104262c382d503d6161c4ab896f1332247c1e789d1021220f41ac89bb004e138a084c55f0211048600282310242220c16a88430c5619242dc84e9096e0a3c0ea8143067a081c5f141438b0e116c3af879309c2050c48c8baa83ab07544b5820792a626cc4dc89970ad63ff430c82832439075619e845b0ebe1d643c9876509c207542c6856b12c1075644681df03aa47d45ae412185aa18ac00288430c9213942dc823109d212dc4e48883040e04841668bde8243048421e89c6859b2d6c5fd8c01180a3ff43b391f48243273c4cc89d50506048496e423185aa00142dc82cd0c5619242dc84e509d212dc49c833d04621d7c3c9908915ce433c56842cd85aa18ac32484e509d212dc4218b2715be2c2c5928b2d087a15ac57f82830ed6148c4418b30851f10dc21a89d6840f077c780420583be395a0ead12916c906fe78e83950ebd02ae4bd81df0155052e5c0911103ba2d7a0a0d413240e4d0416680e1029d048630c861b1a3103e64a1893f128e24e41fc893a815725ec0f08ad2810718ac61f82c8800b07542c381eb23e60b54002912506220bec2dc85c5204e020c05582b10432162c011803706be12b463a8026815712dc0558932810747cc16a831105fe16e481391250b0e07ac315915d22da15b40a0812102ce03e46f282b1010503e62c381eb0562379448889371282056480b40ab927a244449c8949024a225a041d09f045237da002c58703d647cc16a81bf0b72171405584ed010608642c58023006e001445582fd020206d2041c2d5121a46f42dc91f30b8a02ac2768083264e14c4011820f0295020e2c391f303aa1714055893109da0b542dc890d048e46f40df81eb0c560a3c1028429036a020c0a5848f01f108161ac8205212e081c753428f82660a3c23bc00310da09447aa40ab85aa16e4486915d01550a2679982291b31052e17e814b0591075623b82d5051216e48f9862b06220bec0ea844b0d62043407c945f0bb112b684b82291bdd075616a828908ee449418882fb09b2034c3158c7503aa16045158f3a88ef0b548f985c50b721c9c144890d237a020e18d8c750616020a111c223044e3672144c88305aa171414491f309da18ac892831105f6136406984b908ee12b46e5858105aa0a24892831105f631d225cc2d50b7218ac9a5856901f10a2616a85b9121a02ae18580aa81f347ec2c540ab8c5602ac10780f9097102ae01982890155086610c85dc867f24ec19f893c8bbb1e446f48de68433088c10c82271bf50ac6158893103be253a147cf79051e22522d8d1350bcd162e107941b1bfd16164fe83cf1259020e0a5819501064ae2084c3d3253e143c301860b222a0424166456d8fda16140a745698c0e1762256c4ad0241152689a8dde8a8b23941ef44d981ce10240ea44b9a7d64b4a256c60728be44546fc44a189ca47ca055cda3059900b601680aa88ef18ac21dc6070c1617ea1e0c33d07810fe619d84ad0fe10f3e0f085fe87830dbc30f93a310590cce34b833307f10e1e7648d7886c3) (ReplayFast.packedGroup 6 0x6444dc83d121ba46549ab41a5a1b6435423592d908861ab40d2945921ba406c7e3847d10d219f200bc3e308ae00e433584691bfa435402180170b46435c40187c10e5e1a2c26a928f1d5d168e2328469073e102c0da890d263e063c1e88549251e46ec7ee8fbf021a1b3200bd0d50cd637f482680f1002e168c401840b21be431c12e85a708ea124c18690dd080e170c24c901b21de3f1a2e1c6cf0621169e27985b909090c4e92690d7071626ac23f847b1f8e43740cf93a8802f03c42d1804300fa1a0434186a90e561f041a190d70626005c205837f08ea12643db8fc68b47010c1c4839f00fa435c341872b0f8112be099812f022a11aa251d10d1bf9127e01c919a877b436c1de849780720232088c1730221123e18590d2822304447a2442382de13dc007901a882f16642c5430d874a125c24787e284ef406c27b816b1f8d08c694284d4838705cc0e194568393509c86a411182de406c08885c281d336c480d4039a1be03fc6fe80fb1d5e00f407482310392200c03e81c921ae101401c90dd218e097407f8dfd00ce03ec757809102024134074868104ee1e2c0bd901a83930c3486d803921ba157c11890d5218e097407d8eaf01a6033c249839f25e60dfc0f2869716fe167418984f721b2192c20083e5078e040e972874a8073431c12e80ff1bfa019c07d8eaf0122040482680e9080e06043c586c5007237847a24039820241340c080fb1d5e024407f8dfd080e03a4863825d061a436c118806711e24a141db8417100612bc065805d08463f1c24f8475091e125c2b881c90206481401c449fa40a442a211c0d3019e12640f1441789aa37f2186c23121aa431c12e80ff1bfa019c07d8eaf007a0244080904d01d20e447488681061a437420381810f150c3607480ff01f63abc080904d046243546fe803d07223a4434386cb04ee1bec80d42bd82f6069a13bc681218e097407f8dfd00ce03ec75780910202413407482771baa1e2c869817d1f8e045c93a427781d203fc07d8eaf0202413413b86830d1e034c06780d10196101420090d721b20c9c46e850707c6105c2118dad1dce0d8c8dd8f45093a169c9f685a284ef1a2437e90c704ba09da118d0c704ba03fc6fe806701f63abc01e809102024134074823121ae101418690db071e3a4434086891baa1e2c37e90d3030205ec0be90dd20363f1c15e8277a0fa09442c58276857b045c0658335222a18dc15e849f11650c3611890d7080a431c12e80ff1bfa019c07d8eaf0122040482680e90756128c95f868f095e01842cc8c73061912be0488dfd00ce1e2c37a90c70b16174483e44a3820241340c0817b02fa437413cd01b04f23f1a1ccc4951f8d0c361ae830d07c636b47a24231a18e097407f8dfd01f63abc01e80910202413407480d301960e6418f82a9237611d425188df0932123c86e8fc7080e06046ed85710b16040c0e4823089470aa423a839901a60c7c8dd9193218e097407f8dfd01f63abc01e80910202413425790611f8e128c20090d907e2462438084f720361a542da91011e89128e0be8475063e03a40658ddb0ae2162c08184a3046112be07f8dfd0202413486d8475218e097403380fb1d5e024407480cf21ba156420381811c5a4e9c0b784f7095e406a3b5d06502fa3f8a3b4c00503fe448a3b3c19f22d91d4601a94a7257a0f623a7c2d729151d263b08e488e8303c471647358c421864638412d825a26a2393c59906b11c8e6908d090672337238ac4b9114d01d603a8dcc8e1f2c845fb81db17211c0628394848ab703b42ad46f9881a2b1223bc47718f11bde0118dbe8257025409546f189ee152a370d0ad223e094476b46db914e08a2369c5c109e519e61158e5a89130bcc24445fb8b32518c37281c701c21ec40b18e6c87d3480418d856325de117a1d4c829037215d42df85b528c617ec117869907520bb474c8e8f1d420584a0842ed87520cc4141867902da0bb41f487188cf30ea419892990e0a0fa63a983e913850ea61418a2902c205cc0b7929923de0bb2157c5bf0b820abc06089b6855f17040aa85bf055e0ea464142af8cf216640ec81550b7e17042da82af0da3170435ec5bf136d0abe33082af19ee184c47e8e9b0d77079c42d8d8e8cf305542df85c11e7e2faa31ecbed252a321230dc0dd07be0f642ba80e50bb21b9406e83df283e06e2144c61b0b2a48141ef83d901ca0a2230dd071037216fc47a80d3221a0304171858b12951576701807c855b0ab45b4432f929624dc47e893282ab0cbca3181550b8219742ae80b70dc9157629992052909055619785750bf61704a3188490cba1044887949d0b36030447a85070a8e14cc32c8625109218c488780b7240210c407d815f048600cc98c81550c7a11a430d867902c212e42ae8d428cf32c6459a84bf168918f631e8b4d1632286c5018b348c7b056c52d8a3314922a7c53c8ab503b60dbc0fc90808c37229c5148d908bf71a14901859a865f17ec190832f0b3648142fdd3390cb917a667a8cfd0bc233e22eec06d012e0ff493445d181ea1b4a2c5c21924dd06760ce87f68b0b357462e81f91675129e4b182351345127e24f84a70391128e251849d03911606669943a8adb1aa4398848308063c647c745699c6e07220a8c15102a600847c84531a26e30447f0847b1fb512e625c85310ad2)) (q (ReplayFast.packedGroup 6 0x48cc03e815d01d2200a09fd0d7009237f407880131e8a406c0bd92828093406c2048039077251b421890dd009204de8958eae8193004c7a2816d020e436c06487c51bfa04c607790d4822b004c7a283e307e604466d68eae815f431c0bd80ae81df0c8402a83af1c6103260098f45019203c470d81bd21ba4354a39918921ae13dc1c7869e819305ec0098f45020e3f1c0648dfd01e218440de86b921aa0574074c4f7231103260098fc71e8a041c90190d50f8a1a8c354852b0306435c23a9094815f03d40d340518812155c01c8051209a15940c78a5d04aa02bc0c591131f8d02be86d8091015e02d607790c6815f11ec201806d24d24e9c93384f70cfa462486a40518122100c03680131e8a00e40c080ed02e638b40d482550d9222fc92881971f8e120c719404980263d140228091080601b42ab8107030e05c402490db0aca41340768369019238b436382552466057428f84f70466507461b90be8093004c7a28107080611ec6ec84f72312435433e921f0f8900f623a8483222a3f1a00bc3a703c5004e02490d7015e00f40098051002e216c23584472215005e00b8fc7015e435401e90db09ba37f41c880b480a3012486b840b002e3f1c05790d5007a436c00985570d0e1dc402880e906fe11d442d84dd1bfa0e4426980af002e3f1c009804921ae0dfc42d810f263a0c12074c03d015e012486b832908d6009400b825080a301241d090d6802f02bc86a803d21b600e400b83890722513c6fe401780a2406c00b8415209a02bc86a80130aae00e402b86870d960da409b40178026005c2b190dc802f014480d803d21b600e44e591b50d0e005c05ac03902dd0146862839721ba062c02490d7015e43540098557007241340288dfd2292015a028c0510f79015e0218e90809302bc86a803d21b6004c2ab838b0092115c235811500ae3f1c23f863f0eda1cc4354856d28ea060c86e80e921b1015e0098049015e00f4235811510b6115c86a831521b60e2ca2c904d03da04fa024c049084a004a024c03d21b602bc86a838b0072015c757804921b20f9405a8fc709ba37f437184d509461a0423a847b0e52516486e869b209a067c21140b58092436401c80571d5e02bc86a803d21b60e2c23f85a3002d012601c80571d5e0d9401e90db0026155c0248fc708fe02d40088563209a04446e0901a82231e141b44049807a436c05790d50716004c26e8dfd09aa1a04398867d21ba158c0cf946f209a044402440b58072015c757803d21b602bc86a838b0026155c23f80850e6e1cec3b8868b09a613541a386851bf902be01e90db015e435c9158eaf026243649018dfd016a128a098c0af21ae00f486d92031bfa0e3c9018dfd06420fc49158eaf015e435c26a86870d961dc40988457075a4772098c03d21b6004c2ab863f099a3f1c23a847b021e516486e8db120360da482640af802610948c9805f09a100f6098847d058e00f486a805f08d20c7c09a921723ba044c1998fdd0ae63d6201ec03900260b446fe847d1d5e155c2b2855f209a43740c083a521b221ac075803d07ca060403386c90d8e1b14942868f266a1d0c0578273218d0e96009855f02620b1c34b84990e7204ca163c3a5026105be26a8137a48a3aba098c3b70ba243549158eaf08d2017c009855f21ba159482682c7026e04c41f8901b0f0243640b784f9124517460098565209a157c86e818100720b446fe80f121ae155c1c68043250d170e9018dfc8aa342fc126c24d218d13462da85048957437c12e90c68093406c25b80490026155c1c884c30dc613541f190d90d0e10243658369209a158c91494590c6e28aca1791970955130e26a80eb0dad127e12a80e688fb00e492240b588ea02d220bc039234510566fe8051093d0d362de8ed08027004c099434180720f8c1f2937f016e22fc86c432d87c64862189c4170b8d09468ce8fc68217164c9f640b588f611fc86e8cb31f8d005e1688dfc802700e400b810b21aa094486c83170026486421893fd21ba49f405a866b10060c4c2ea8f5709e50c4e32f89ac816b437486b845721b60e2c23d81ed1356130c8264013821609443b783b725b2005c22b90db071243641dd83a11bfa435c05a83fd21ba1034356854d196641340bc8fc701e2431c23f90df04ba004a128c01700721024218825105930edc86d4251802e102408584b725b20cb4235413fa0d24372085c3ad021502d618c847b03da128c82680b51d5d042e00b80390b52435c23490db00be4dfc05b93fd117e437486c847b01763abc25180891bf9005e01c83e3002e0d2408590d7081604fc1fb834d00be119c1a98eaf2376414c04481a5a0fa37f4863858b04a21eca09fc34908d6110c885410b802e0d2486d83e308ae0694826847d21aa11ac96c838b062a110c0f6831321ba10542a681790342066c0cf82c920363f1c085847f027e1aac359872b0ee60d040ff84d088fb0694826801721b6115c1fb834d07e20d4c75790d9063211f49018dfd071e128c00c81ed08ea1d9c86e44a3871e168a23ec3f121b20d4c1a681a5209a005c86d83e308ae00e47e3847d071e128a23ec47f063200640f694751082437439b84f7081a15448da819b0306406a0d2c017034a0d34233835308f9169e1c7847f0b473bec26a447da1b600e49018dfd071e06d400c818f032a) (q (ReplayFast.packedGroup 6 0xfdc088408f80a20edc0474051876e0144050c0ed01e23abc03fc8d71bf90146206801121b2013c86b83fd06320edc03f90d50abe028436380131e8a01b404b803901d24afc12a80510132039c0cd92832035014601c807f081a004c7a290d5009a004486c804f21ae0ff418c83b70abe0284341807d1bfa01b404b80e9257e095408e80511d5d03a60bd817d04f103263478dad015f235c75740a18e561d140098f45009a004486c8039081a10c41f183c7068a13dc2c380190a9501fe02790d7002243640098f4508ea1254a3a80a11f8d013e009803c8093154c2a5403d8926104c2af839f06fe4bcc2f3801d8b7213aa008c07f00220e7c0278daf21b9004600e8eaf002241340098f4502e602bc86a804d00fe01241f1803d1bfa200c261404f802241340c0801d1d5e004c7a2840901da01fc01c839f009e11d424c826b1f8e1aac0e1868f0aae0454218401d87e60072063c6771bf902868db9456803b004482680af21aa01fc0098f4500920e7c8cb8363257a16d401388c8802301fc0088eaf08120fcc0b7401180fe409c00e84750142024403f80131e8a00e46fe80eb019205c480d8011081e124c24c8a5d21ba3f1c12a81050316493c20390de802337f423a80af21aa01fc0098f4521ae200c2ae86810e621aa404280c7002238cc1cc40c99bfa03ac0098f45015e4354026807f0aca032440184c3076e0d02064c01d00263d1405790d5009a01fc2ef849307c64374056913304d50076057807f204e00741c4869710050076009807f015e3d1400e901b02e2409c6fe90d5009a130c1f18184803b024403f80131e8a03247e38105003a43740c587bf04aa013c86b8011090602d4927404f80fe0efc34b804f039503367c784830d661cec04240c9822e368a057c07f015e3abc128827308120eac11940af80b600e4818407f80fe3abc1f981e300ff436c0098f45008a01fc82680ed02e603bc86e8409015e406c283918921aa1164a378fc7020a238c36a855707c6033408c862f0f6902be03f904d00263d140b990db020e05ec05786a70f8a032486a86c7231248cc29440af8d9202ba03fd0db00263d140938dfd01d6053c86b838f09aa01fc80d8171037a04fc07490d480ff049c6fe90db029e435c1c784d50d0e1dc41df807f21ba004c7a2850723121ab486a847508b23ba20a7c3bf024e01fc86e81951bfa436c0a7901b0a0e059a0a7c32701d6004c7a28171037a0af40f290d4824f049c098c3a3092d049e009813121ae436c1dd814f1f8e11fc0098f450716049c731840521bd053e86d80131e8a00e40c88089004201540a790d5255e39f2093c4591dd61cda077c3bf00fe004c7a2804521b600e4076818102e6156409381a907c603bc36490d524ce19f486b83a305f101fe6fe80eb00fd0be6193840f0d2e465c17c8430810f19dc757404f881e00e41cf869704d61aac3478305209a03c407681151bfa3abc218804f010d0c162ef83f3016a3aba0e5c39f074601fe86c90db00263d146fe803f0072102403f830508620e2403e86810e620eb401c90db21aa19f40e590d6860b004c7a2803f07c60fcc1f88eaf21aa0e4403e84c30d0205c4354901b28f644847e342c7872208ee22c89a880ff37f40a3855721b6004c7a2803f21aa0e4422c807d0d021a1c39887710cfa133486b847500fd061e0098f45007e102420590d921ae0e3c23d8efb00f9051e6fe823b20fa00e421290c70b16437c12e81470d121bf492381868477019c1d6855700263d140308599083a1094863835906d60d746d2850521be097411d832121ae02ec23684051d5e0d9c18d855f209a43740c081730e810af60098f45008a135426183e3232e1c0427b813f203509ce1cd869684d7004c7a2847509323c547e342679bfa41f4863858b04cd09461d8847500263d1412881e51b5e126486e8fc7031638cc8da868709aa0ecc6fe4251881208ce1f8804906364132047c039011d07961c4840f06c61a5c009803907e210c42da937506b1061e8c58eae82bb02440098f45007204140c5924f1c6609543558a5d0d1e36b4826413f80263d140b881070d021a0c35a868f027e05720c2c0131e8a406c0b88dfd01d643540de90db081205be1db831a827f004c7a281710072061c0c290dd21a6104436e855080a3004c7a2817301da3f1c0be805107c60b9c6d640519f8e04fc353805102fa004c7a2810502e6480c86a83e50f8a19a486d8557077204de01c9219026d04fe02880131e8a05cc07680390d221b246d6826b07c60f942ab90d5075e16a409bd3fd28c101460be80131e8a05cc076803928ae070c35592510aae1a3c3648dad07c60f9486a83af27fa156c86e403d80263d141f981151d5e1a44349868f012203b492886cb00a2406c01e8d8d212a3f1c23a945680a303b40098f4502e60af201ec0131e8a00f40cd850703ca11d424a94571f8d00f686b806d00263d1401c90dd0022060401e92bf1c6609547e38197117d012686b84090072012409f8dfd077251b421890dd00a204da09fc04900263d14078813f0d0e1b2c0b7817303c720f4757416f881200e40b783b7086105be2ab855f0352060486e413f81e2004c7a2803f00ee01ec03e8803064246242848e250b15012686b80131e8a406c083816d02f601246fe803f01e204fc36486c7250a) (ReplayFast.packedGroup 6 0x515c03390d71f8e37f4205826b032e005a034c00b008a01a486b808f0cea200a034c07f001612ac00890d9000e0ffc0c08097010e12641358fc7236a01a405f869c811f12ac0098f45008a435402680070302004486c80a10bba499c942808e80af01fc02b800b0956004486c804521aa0c5c0098f45009a001c1ff8181015e435c05085dd0136499c9428745078e0ce4047c07d28ea023c6fe40af802243641ff80131e8a00e40438475093209ac7e386ab0b5e1d142ab832d078d026e255801121b2001c1ff8181012e01b405092be80ff015c00890d9008a435418b800700263d1480d84f90cf61afc3a681ad07ca0ce4757869f00fd015e0098f45008a435402680070022436402b901b020e05b427c809b0251015e02290d5000e060400890d900263d1402b855701d23abc05780f1018d02be0098f45002243640038181008a435402b855701d23abc00580af1f8e19d406440e987ca19a2064c4ab00263d1402290d5009a004486c800707fe060428a80971bfa019c934928502d601f4870850b1006114492640af8956004c7a2801121b2001c1ff8181012e041492784750906435c043d24d006a0ca41044057808a435400890d900263d1402b80e3032e4dfc7e3810501de3abc05f80131e8a041403483e30956004486c804521aa0c5c00383ff0302145404b924f257e11d4241874521ae0f1c92683850a2e148c6ef88a91a55015e00584ab00263d1402290d5009a004486c800707fe060404b8057010e3abc05f80af1bfa019c934928524a201f4401840b04d600741c240af810e02ba05fc0f100fd021e255804521aa004486c800707fe060404b80131e8a03b40b983e50fca03a202bc013286611c2005c4ab0022436402290d5000e0ffc0c0809700263d1486d80571bfa02fc80d808709ee03240b5800a8193004486c8097008a435400383ff030212ac02b8dfd00263d1422c831707120e8c0f690d6810f004486c8097008a435400383ff030212ac86d80571bfa004c7a284590ab203d43b680c90712021c26640c9a1b6004c7a2801121b2001c02290d5017e406c04b83ff030212ac02b8dfd062e002c08a81c50f061d140644115832e1454008847508f64be486b840b249a0e14194857d0a164f9a07ac01121b2025c02290d5000e0ffc0c084ab00ae37f418b8729019303241e340bf820e05b427c87c50137371433d408f800e11ec1de408787460ee486b847b21b50116003818100263d1402280871f8e023ca2b92510d92026c05f81a68137001c0438fc7011e004c7a28105002243641ff80970ae2431a047c4750906023a043c045240637f407a901b0136065c08a90db010e13dc0b5411581e2019c00890d9000e0ffc0c08097007215640c3849f0e81021e04392031bfa03c403380450022436400383ff0302025c08890d7022a0dbc2558741253614743c385ef21bd0456255801121b20c649018dfd01e2019c00383ff0302025c2ee92bf0d42499c3a2878906f60f3429685e121bd044624c82a881eb37f407880131e8a011400890d9000e060427c867b0d6a48e2047c2a921ad021e022808f2036026c04381970b86004486c800707fe06040098f450072019c01f80f100fa1a0434387310e5200a436582550352039c20590df21ae0c64a3a93130a2e17941e64087800e004c7a28fc7240637f401f80f100fa1a04354856d010d023e003801121b2004c7a284f90d3e170a043d45721ae013e23a82a8808b004c7a2817324563aba003c01121b2001c20090de8017004c7a290db08b2004486c8fc7020a235c0778eae800f437c00390d302fe004486c809700263d14134800b21aa021c757804501da013c2e18067011d013e0098f45010e3abc0b980ed0016435400390d304d205fc02790db21ba004486c8097071203d46fe8067071e49a486b861120c23f1a07ac38900160722047d2111d21021e005922b21a9002e00390d304d205fc02790db0022436404b80131e8a0cc422c80571bfa021c005806d21ae03bc757808f08e60e8c45e40ef87ca1b52043c01121b2025c02790db000e434c0bf826900ae37f40098f45010e023c75780ed07ca03a677a92be810f004486c8097009e436c00390d302fe09a402b8dfd01d203b404340e98022436404b817f04d2015c6fe831700263d1422c804d24d21cb41a180c987c60f9407b8eae80af019c1c880f12422015a003c04f21b6437400890d90072068420685b3217e032486a8317000e37f4033839101e2015c34092850e52437c09587d702f605f413b4007a1be032486e81a1007210342d9801121b242fc2e590d500263d14863868520fa06ec11e8e150dda3abc3a6800707c603da064c5c321ba068401c840d0b6642fc02790db0022436404b80131e8a03c4064838f21ae437c154947304c611d4a058fc68193004c7a2803f21ba068401c840d0b6642fc74886830d1e48ac75781730499023e1c488d680a336e46ea86f4809f014486e83b70022436402790d707fa01b404b80131e8a00e4206855f08620f8c047880301d2431c86f80f504ba032495f408fa1ba10341db855f007210c41f1801121b2013c86b831907fa004c7a283f71d5e05cc6d6868d0e520f241d9801104ce0fd43fe4051a1ba0edc0098f45007201440478dfd007e03c403e86830d1e10342af843107c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c06092cd04521fdc45384b913c103b62ba92c10b3503aea3185751e4615542cd80e10dc903a62ba948128c610bc2d940db938652bc4964035804200d48989008819316d42e080c904ae186c95040c98aea03242cd85b518fe518c9508289285e1b948988e74819b4a8490283d881933c8c2df85c10b6a095c357942f23a6419c0b1819907cd031e4fc8b3506de2c62052c0a515b22b040f08af4817f22345a58bbb03b6308200ec2b1003902d616182de815f036c7ba40a1800a451c4f8409b8cc62652047c7251981021e0028adb15d217ac57d4085800a2b6c4be85eb132501fe035806912fd01ae3fc806b058a0a84479406b80d601fc4be81ff12ee16d44bc896712660b8c0fc800b0426149c06880e1062215fc0da407f8ff201ce3ba84290832208a035c06b00e624cc21482d50b72001403f82130a4e03840da831080ff171404685bf00fb07ac10c4073800a01ca035c00500d601ce56d897c80d7001416a85b9108625c403585bf12ed01ae4a7896712f224cc297836f00cd01a621280578cc625d2027c96f12f2013c4b8805700cf17144b540578c4a4f741e0404f92d225bc7a38973086e15ac4418967050a18843dc87931ffa24ca026c66312fd012e2df88c8808b03044f0403f953e0dbc53c403d86de43c201ccbd100d6421c1c691730ca245d2014cb970052399c01c8b2917fa00f462480050b72322c692940526f643ca01ec0391a462ca45fe81dd20fe1c143c985b925ce349201cc5bf1cce00a60148883191631241428b29007a16d42df85751a4a34a430982db17fa50140ed86ff11fa1c4c15a8038807b220c5948c491a4607fc69485b91a4a2ff41b990f28053349c59480291a522ff40ed82dd19160a0c94a87f50dfe348c38985b528523494177861311fa443c01cc5c11a2d00a66938bfd0b7e348c6de8c490212322a00ec95f12ee076c4a24017840e3cd47b082251b3d004e38092a080231ba414b400b800e0e840054007808a37f4005801121b2025c0098f45005243540038475002e43741ff801d0722436c24c8fc7020a062c2558066803b005c86e800700263d140228dfd0016007413591b50d0e015ca06401d800e00a486a80131e8a436c957823a802f001c01490d5008a37f400580131e8a124c24e90db08de0b1a003c00b000e4134009803906fe0ca400e803f21ba158c01e8016803b002c01c837f06520e1401490d5008a37f4003904d00260e4486d856508e2007201fc00b00720dfc01280451bfa001c826803f09aa4c9c757403f9356004486c83ff009600a486a831700263d140228dfd007e1a0434187290e560d141e385870a46212a025c00b00720dfc012802921aa004486c83e307ca02ec75740398816002a014c00b009e011400580390052051c90c4029801648ac75782a900260f8c0148fc702224aac28c8045034900a6005922b1d5e102c00890d921be10040228dfd009600a486e404b808a37f407580131e8a00fc0c5815d1c66406c35581711d2d0116098800b8016001c826804b0aca158c86e8045000e41340c8801121b2004c7a281531afe4aac870901b09f20882022c007209a012c2b2800b008a001c826804b0ac6221c009856510c63d1495581b08097001c82684170015011613a801308da436c003904d032200447a28153222a47cc80d85110e4a381c9f281591ba5005e86d801308da0c72005d0d7000e413401c8fc70016120c23f90dd263e436a005d0d70022436418c83fd1f8e002c022804d0d561d141e485c928ea0e2400b80131e8a0414036809700721ff4983907d009619b40db8248809b3f1c0098f45000e4134749848e808b004c7a281050022436418c83fd0e661cdc3a291b507923c347c781831d26172414c90dd2036434c3fe8b09244e195412240179f8e435c00890d900263d146fe803f009a011400b9474808b013402280131e8a37f40058fc7020a004486c90d706320ff404b838921be00a486e818b1f1e1aac35987450e760f241bd85e500cf493c02bc0f3218d00a60098f45020a001c826801121b2025c01c802907ee12ac75780eb249e0624247404d808a37f40058fc70022436486b83fd000e413423a848308fe437486d81950ac201341b786ad22da13dc32584ab0d36040c86f404da1ae001c826801121b21ab402684f707ee1a6c75782310e8d01160098f451bfa00fc0058fc7020a004486c90d706320ff4003904d21aa200c066804521ba11d423f819521b61584356916d09ee1a6c3a3872d068a161c1db8018809b001c8268039076e00a2005c0131e8a3f1c082801121b2435c1fe8007209a00e41f1800b21aa0f9475780f71bfa200c06690dd0052011423f82c8808b013404280178e6e1cec8da868b00e638ca005cfc707c6435c003904d007248ac75780171bfa0ebc01490dd031602d400540298ac64ff2005c007209a005c6fe852121b611fc0098f45020a004486c83fd012e002a00bc01121b2005c2d390da802f03ac0098f45020a004486c83fd000e413404b8039075615949fe813721ba062c005c4ab249d001e0038181002243640098f45008a435402684ab0016005c1c483b9073e37f486b80f100fa4a142ee4017801612ac02290d5000e060400890d900263d1403f805700d23abc07683e51b5a03a4348868d0d1e145c92880290136) (ReplayFast.packedGroup 6 0xfe0b4802d0bda19043e491f70f4602247368ab706de2a7453e8a97267a2a82016c9f9007e39b4016407180aa000401a80d50b6a16fc94585c1084a0304018821b0b36031c41c80710c1218042c5810f06120b4a02ac001006a159c25b85b50b8203542df928b084a004c2cc80c1006227e4063805506260b8c09080e78192016e4db8df5044e278202ac357000200d421285b50b82035494585bf0b3203044fc80c70062159c231834b0b26004c06c80e70c0a021402a805b1e4e149c32e405b8b7e166404285b5018e04841618ec901da016c075c1db12c5039e306872128fd0366171887714cd035e096820306de37ca06ac4d70acd02e655c8aa7078a2a0a04ccedf13f9000e3308003052e0ab2044c6610c7901b655b86130c821f248fb86611f1a0a5c525402d8bd203a2000c089000200b40d092ec805b16fc04c85b513f201b4009842500020224016883d01720b5428a87d505fa032c2b780d501e623345c88ba50bfa2eba06acc95192e361c64340b9806a0c42000c00101d616fc2a182e30afd02662da8425018200040099425020a14f429f842f162a039c44187ba811314e40828013084a16fc2da89f90a7210bc05c806d0a2a00d43ea82fd01120b5400280f706221cd4177865301961f6c2b787a30b9e173406a8ef68113004c212851500da16fc000853905fa1f541ee85b513f210bc05c853b0a6e039c2af80cb0ade022404c80d5846a2e445198baf02b21dea065cd131abe329455c8bbd0152056474540898ade173c3d287ab0e061e7438e80890133299477b8b791d863b92044c0f3252a4a6492d837903b2048c17781f525563c241384001802610941ee80890b7e14e42e08099003e00bc0f4800111ee234c485887f1142213c17288928113036406a808880db01b406c80d502120226a5185548063035c017820f006203641bf80cb003e0224060890711de21fc0f988c6821301b400f802f084a004c2df85390b6a04240f480c08213241c48785e11215041e0028ada80db1094009842f0b6a107403680c1284a0424082c5c1084a0304342859900260f7421785b5019a16fc05c87d50abe00d40828311020e03840cf853b268217b4171831105aa07640fe846b05ee0c946c881c1065e38f41b883e51239041e01a85c1085e107421280c10b3202e43ea855f0aaa216c17b86611b1e070449741058abe0c24042866108be26e2036c013006a10bc2df841d0b8216d44fc81050abe033403694250b321a1408381098a7e03ac58a87bb0a25041e2f48ca301da117c07983090c9a2f42082c2d5000a0c4441180ed01ee17845a8810385ae31ba07bc005276501b62e085b5019a10bc21285bf01721f544fc855f006a004c2ab80f50c964d5429f851300da0c0432c833124f501b63ea851501ee040c036897b18262fdc0208c0a82072a0c55c8a9f00822a9a07bcca5190e32540208c9680db0a0c0368b3b175e34247ae91e680db0f7466f851502b201b438780f7177a01045d240f783b602a406386791dc101b6809927f1ff2403c03684051baa199a07acca301da03cc2f08d131abe2d4455c8bbd02b202a40ed8e7681e72d4c6b08abd177e35ec0ac940881db25ec2f08c26819b03349028fdc81d714fc06ec2c50a25021e06e91ae806b109401a40538cc2160201ac30f006a004c2e080531e7206cc8029205284a0c3c2df80850b3216d4043841d070215941f48661171a1aeca1040878aca021a074cc8319f22e2c5f58b190ade2332043c5c100a644c483380130b7e4814a1280850366401479c85990b6a076420e856301d23f7404383e925de33f4076864f196903a620e80132855014e2df8052819b3f748c9832b0b35032630c861f1a9d021e2b1841d084a2dac2864053861e014c21280c080a7170404281b3011a16d44fc8013006a109441e805300aa3be4500405ba13642aa02ad11f215a0894713405396a22d4c56a8087007317843704035861615fa009c42501d2015402d857500c2518c93592a1055e00e487a80eb019216d401a85ed0b7e31fc029805d00b2009401085c129020e1427883250ace0a7c28a801320d239b4648891d1242247c494859f10c100e602a80e900b643d42ba80610b7e03ac029805d0b8216d40649481070a15942b19463254249ac157832500723e347c5405b819a015201ac05b01d216fc2da89f90aea01540298059004a00842e080c929020e1495083d921ea00d42fd8a93153e2a0c01f839281d70154a3192a124d6055202dc0e900aa018402e85bf085e159423982cc80ab03a42df85c10b6a03242ba9481070a03042cd8c7f00aa016c1ab832509e21b6a074c5c1011603a201accb7171629e40548cc5006a20dc5f540e981d215d4a4085c1013a10bca3192a1055e09b437c80ea81db29e46418beb251a3372066c57529020332074c0e90abe03b2077c52316a503b6a3192c10aea1704a409463254210bc07580e90aca16fc2da80c9070a03044fc831105aa15d42cd80c10b7e4a841df9463269608bc07681d702c200fc1b78c0b05da3252076c0c10b7e4a841df8b0714360ea457440eb8b1e49ac2cd941f06420f441ad40e9a54203a42e0861b28c6505c432835b01d903a62b380eb034203a2075c5b528c64d2c95080bb0ace16fc2e080c90aea52041c2815501d60f5c29a80ed0b32)) (q (ReplayFast.packedGroup 6 0x302001c001084a004c299927d2016046a000c02b00261704001800f0002002400280068013004c2e08003001e0004015897b15f2001e55d897b0cc234d415c8cfa800300040158425001e03040ec80030b6a170400394230cc200245fc8bed17b6305460281591ea500261748d310546323a000c001006a0022015c001110e00040068adc800f109400780c103b2001c00185b50b8200b4018803d007e13240208a81142e2964523833905ba185c3e7802a808317042da800f084a03040ec802d0006001c2cc8031007a00fc00990eb10de15bc0208a05148228ec51b83c5067207e48734041801e109406081d90b7e021430984c90c8223f452f87c90eb61f1c21b880f20b20ce4527403f94de29d451c8a4d086e08fa01ec001110d00c62928e44805b003c0018eff084a003c00185b50b8200b43af87530f4e2a14018866127162aa2018c33914f629bc99e8a74805b00b45428339258d00b633081491e9900ae53a8f0b1549003e00185b50b7e1704212801313f2003c0158ab9150629e45498aa701720ce481087a90eaa4e2a015c5bf001e000c21285b513f2004c0038365251617040008035005600b40188d5f19f234cc5a88c6f06de0ce46a5883d177a00f4988880f096e0e3c259816b1b0100f63b1870920fe25ea018c0311a422cbc7378c4e806300c43918339078a2c6430e8c40806300f4018858518ba0de43cd91f70e9e304a018c5e10ade0f14018403d8bc215bc72d8b3b006340849c880310f5205c480c402d8b7e000c4e9802b002617042df85b5000627e40078425005a17842b7803d19ba38bc9c88159190500f600985c10b7e16d400189f9001e00ac01683390b7e1c944f48031878a4c449949020805b00146af8cf91a6625ec19c812514d23292015c5bf084a270a007c0070b6a16fc2e08425001e32dc68a852506c1003e36880030b7e003c69b83390b7e000c69b8d61157a309c07b812514d2329a007c5bf0b6a27e400386d106de003c2928a9e801f16fc2da89f9000e1b441b7800f0a4a302a007c5bf010a001c2df85b513f21b441b780030b82000432b862f0c6234748648c5906720faa004c4b70acd001e00385c10b6a0332003c001006a159c01a85c10b7e021400184f1001e18dc171928b1c3e00247f1876b0002453c23a85b5084a004c839914b2232025c1ff809926be03044378006801f000400185bf0b8213c4004936f084a00d40098545085e149441e81330b7e16d416680c103b213c425b8085023e06ac03680b90e4a3e22004c009000604ca004c0030b7e1704278849b0b6a000421280350026195c839883d02d606ac77e89f915722af405c81ee800716d42df928b0b8200042128035002603542b3848520e612dc0078003010a0024171802d006211c401584330c0604ec88a8657107a06ac01e89f914f22ae45538abd1ede2a7a01ec5ed0c821f1c3b2848b124100c61988599018200c40eb8b3b16a22c8459a812101de0102015c0ed08e10026005914b076a419470f914f22a2446404b83ff0302002410f8051250a44ec03d8f7108d20674005914b1c3e453c88c91410ed6025c1ff8043005500b6001928b0b6a000401a85c101aa1214007801320e616fc21282d505c6383c06081d7167619e459a888701de45ba001c5b5000200d42e080d50ace12dc00985bf084a01140018e0f01820162001c5bf006a00042da80450b8203542b384250026000c01680c10b3221bc0388470805b12dc02c40038b7e00d400085b5008a170406a8485001e159c2128013000600b4a2d859308c60362016c9f903ea16649a0904708e203840b281ab15722af405c80788007000401a85670b820b542da804503ea0354242800f096e109400980c10bda19040ec85992682411c3e487cd08e203848fb879f02ca000c7428ab712560de4497400f800200d42b384b7002616d42e080d5090a16fc945842500aa00fc0fa804500b60b54007945b08e207649a09047089203848ff802d0bda19043e487cd23ee1e7c0448e6d156e0dbc54e83791541003e2df8001006a159c2e0805b05aa16d401f8045002607d406a842508ca383c6d0836d018203844fc8387001e03d406580e9007a01e202dc0350b6a00fc212805b0182481c18840718c06182c224814080b716fc01a80010b6a00fc02280130ace12dc2e080d5084a016607389f8808b195c32e86310a4d00fe02a8001006a159c009907301aa16d42df928b0b82109401f82e3008a01644fc80c700b61194038865d010a49ac005821d03f231ba038c5b50b7e165431c86eb0c19016e2da8035000203542df86230ace170425b8425002611c4301865700b5016602c84250b824a2c2df85b5006a000406a803f05c601141888543010a02ec89893cf025e02c477e4059884a170494585bf0b6a00d400080d50ace00fc17180450b2a12dc00988310c06195c1ca86710cc2016a022c0c10b16031a01fc055000200d400990730b6a170406a85bf084a00140388021007e03042cd89f90c0e180423886571b42082407a80e906de011201fc0710042001402a8001006a159c25b80130b6a170406a84850b7e4a2c21281d90b2a017402c88310c06195c01f40ed861207f2038c07103b2001402a8001006a159c25b85b50b82035424285bf251610940098e0f08e2180c22486570176) (q (ReplayFast.packedGroup 6 0x16e2c381eb0b7211d4242836f00b6191c852405f800a0b5c4a8405b8c3e0dbc94590b71be20e440eb891903ea1e343cc8f9680ab077c14b813d0e921c1a027c95300be00644dc80070cc626bc022805b136e0784027898300d6210c2dc82d500aa26ca035c04f1306017c00c89b9000e016c4db8663135e01142dc89b300d6139421285770866408c01e406b80b626dc02f85b9136626ac003804f13060a0402289a9025a10d439f404f80be00644dc805b136e198c4d7891b000e0b848f984a1132e210c25b89a90506013a02fc5bf136e016e33089b90032000439e402791920e2401340598b1600f202bc05f226a04bc0859100807b016c0358049096e01b432482d5007a01644a28057067e24f449d8007056e1e543cb87610e123d9c05e406d807a01644a28057067e24f4003860f0c4e18a43158947127e24d42b584350b11015e02d85c5007a16e44a380591272015c49f836f1276244421d8931003a07ac41e85f680af016402484b7007a18a4252404980b6012401e893b00b225144888f6700de16e402b8931003a07ac41e8cd880b700f44a5808500b2082a024c059128a00f40038049127a0cfc02d8085003a3a2202dc03d00b616e42e2806c80b700f402c894500920cfc49e84610ebe1e4c00392c920d50126024805b127e4dd44a1866526e6252a02dc07105aa00f4003805b12961854115864103b223a202dc07105aa00f449d8059003a016a038c07900e224fa03cc04926ea250c8ae8e7e80e3012402c8945007a01c42dc894b0cc225346ca81fe80e301c423a8059128a01b42e380571ee901c61db8f750b8a0212036c939000e001449a8281127601644a289470fe21e5c384801d0529012601e804880d716e44a3405b800e0a5c9bd8059128a1644973833b00b5012609980590f86244449d8007128a24c400e8da101523ab41db846912720cec271403d926224dc0038059128a0784034894b0092253431282830b72251c2b588c10e2e00f42638948809301a44a5800700b2251449b82831262007402482910e0a1e4c2dc92e7128d01260038059128a0784034894b0cc6250c49b891105aa210c2e2893f079e24e44a48e57009224f2034ccab00b22514033c88303fd016e4a385bd1271016600085bf19dd01262e2806f0b72109402480c507050126024894d0c4a131a024c5c5127201bc49f89430b7e16e44a3836f0c96147402c854b088a0f4c206804880b300740f590b880af139427380f880ab41749c440539d020a2a028c62d04810136092843702b229dc9b08f9c808b01140028c3b17ce0b5c589404598fa2f9c1bb8045252a1bfc3858a73050633c402683fb23e612dc17084a1108632fc027c6d9135501361bb8cf118762c4c24485b919d5011658981db1709010e15c802880830f140ac81751f3a4a640bf87050dfe1c1c3d391e50e261b0c8c184ff24c605dc2fc843f088208dc11c80a7014617342039230807f0a0c0f092950e0a1bfc3d387131b921934a14403d908e50a201dc33b03be46a427e40039e0e14cc01d80030ff61972001c03b0a661ffc7ab852507aa10e432e860306062c5428581630272109c216803300063ed4a31875109e100ee071853308120dd201ac1cd13f100c614b8295000a0a044c9402da54e0302015c4b7002600b41a8802b255600c425b8013005a00ac236860325564b3440d8351233247cc2db9203090e166413e843b1ca60c3c256815b09722482015c35106ae04bc089802b0c4a0c8a015c357025e044c019846706a212dc6d0802b0aea3f3442f8b711e3d00ae1a8834b096e00ec1ef8249005603042cb8fcd0063000442f402d896e11cc23584af0c0e233a015c9fd01b602642538ebc80271f7c1a9859508e6233c2574007802625dc003800e802700044ba85bf1cd1003e4bf8069001e25bc4bf896d1c7e00b44bb802b12f2004c4b880671e3a3e6c3f8402d8002015a007c97f00fe25b4016896b12fe0f8c0268975000225dc015800f12f225f430c856b0fe212a43c689710f320dbc25085a512ce07e4499402d8b8a3c4a015c977001e16e44be401380ae25dc007897d0b8a25ac3f8878d0e16210c26f82d5126647cc4b3848912d1001e2c38006801f161c330897f000f01ac4b6801d000e25dc009800f0055004e0038977002600ae2dc804f129d004e4bb896b067616443c687990e16001c4b489331106259c009849112e207dc16a8b94802716e44bc400f800e18944b4893312ee220c27385bd12ce19244bc828505aa18840fc92e725ba1e343858799172a0aac7cb848112e1001e1f1897d010a082a001c4c120b5000601a80010b7e17042da80070a661ffc72880031009001e00084250026001c870841d285500260028b51020625ea003c0090b82001c35e40098026001c2df85c10b6a27e4004836f1d92031c5d28d4b0bc215bc6058dc718b200144668c948013001c2df8a01001216fc009800713f900262da80070b7e27e4064856f0bc216843cd87a3094e173a003c5c10b6a001c21280c103b218ec0009131240a00248708337086600ac29985ed00a6508c007402b8002109406092050012438400385c10c7600d42788566801f198432087c90eb647dc9fd863d08b6117419c878f11fa2fe2004c42500263f62003c4250002111400980071ea211c2003c4250b32) (ReplayFast.packedGroup 6 0x47cca54802f007a11ac42e846d226a04bc37b80571c9a1444208913100ba00e42bb80151c1a1c5202ec4750b7a0d34108835f0e29015e236846b009600bc8d685c500ad012e00b92ef00ba012c2e2802f005611d4000867f0aee1114976405d8096171401c802b08ea47cc679803d01c2038c05d85b9000207ac1098714809716e42e2802b08ea121400b85c5005e00ac16a91f30096080c003804f138226444e78281067212ec835404b8b8a00bc01e802b23e61c44027805d06de4c64025821103f2380439381fa80bb005c2e28711005e00f401591f3000e013c1b78645009607e40658527090e51fc5e8801108660bcc811800113ed012e4c28393130d011610980e5270d00de4588f2d040623240fc86de805f001c21285c5006e00bc01e802b08ea47cc18e90490b72011479e8f2d040604b41b781f9216e0324842404583b63de47b58225042e36a46b28f4e806f04cc017c02f0dee00dc280805d0fbd00de01787c30b8a1bdc015847523e6524401c8349007a493438a85b9042100be2398353066200ac00b92cd05aa004400e92950e0a1bfc3c991e50b22249c4f6946513cd00ae01e85b90b8a00ac017812323e64aac7bc8007006e1c1483f8f28806f1e4c1018ffd009500be0158629002e0b548f9802f02be08444378213004600cc01b86f701a20384072814d070212c42598433089614540598477000e00444898a7712b500be015802f014a47cc31480450116412403f408ba84e235c046808b019e03f401093d50896059402781af09b102968f9802b0c520b3c7ee407b9d06245a017c02b005e464ca13862923e601146cd8f4f1e960e3c027402f805e1c44065804e808b01ec099402f805e023404580d31eed00be0278fdd226a3d246cd83911e9d00ae24291f3002e0b544c489dd0c42001c0fc8045005e02944d5802b0e22032a052c989090e031a015c01705aa001c8f98989008a4de4382879f0f26277431081f9005e0cc448c89db0056121c70689e31ba2277a015c017284e47cc4c489ab014a00ac6cd838f1e9500ae099802b018f031c4f140a59e9e04cc322835300ad01164ee91f3131207e44908007024604944e380d5014a11cc91580d91d6e05cc0b89055203e063c02240d982be21bc75f895881ab0e0c9e88902814b27748f9898903f202941878016818f0bcc00840a5935624840918007024a271c38880c7014a48ac23940c7935624840918007024a271c38891f30c764be402280e102f2066c0cc82131ce23b144f18e330d661dcc33184ce814b048c7438d80808b4b340b2846c8073509c44c8472802f001c01e85bf008a00e4324860308d64a2c09981eb002d017e0fc82d7001501162df805f0b8a01149a88ddd27a247cc06389db03d60dbc4c78945003a0b5c852405fa6a237742e293d123e6466406a805f018e15ac2c383310072192430781eb014a16343c687970f321c241608c2915da30b41b785a51bc637c202fc05f0502031c2b5833100723f3a06ad03b221a482c18840cb853e373c1c8838f21c903261c18385006e0852063c5bf018e001c01c8ddd23324d448f981eb019235246368d6d169e02fc16b90a9097e171467b40c983d6198c6308b410e1a032416b90a90b8a338c1c58391214a3e846f640c998c2358c5da828103c24002063c6490c06031c2e285bf084a15da063d28b026616fc0f58039002e00f204fc3db066d00e606380391bba080a01cc039018e027c49e40c78246032204fc09f018e0b5c003409f8c92048c301846d0072031c6ee919923e6032c59881f90016057c293886f0422008c01983110f1e4c9c04f8b9f1d7208d469a40cb8072031c6ee91f30196002c0fc893c8197057c293886f0422008c0198311264e027c06585e1227e1b841798b74819725ec5eb8a3105e63b2a01cc03923323c0a01cc00708ae031c6ee91f3024a00f40fc82d70016057c293886f0422008c0198311013e4c9c49580391ef1031e32481230c1e37749a891f30b8a16fc0638bc7179e2b645e08bcd06de03240658bc481931924301846c818f048c324860308da47cc06380c914a1031e2df85c50c92183c6ee935123e604945038a5914a6031c526836f019712ec19e81be8193001c8f98125130d031e5e6812514ad02ee2d8837e814f3ee405340b9817602e492985c11b0902e605d80b9017b000420f8632817702f405d80bd187a013c14381ff161e20bc16283c2817b02f431d8deb24ee3b641e7899a817b198405e842b03cd02f60ff8b0f0c6202f440380dd0cad02f620f866e817719844ff40b9800226c2053d1090089028e94c899c81131524721407f891a39ac112821f1e5d01ee22182ca80f350144ce402f85020bd200fc02f003e07a2038d29107b501b61db84f2802301e44cf8071007a00442dc89a0802301e44cf800700da077c97387970e1213f44c08005002101b6036899f00f301e42df89a280f31994000899c80db01b4038c9a30cc2019c4d2406d800e01b44d2803d03be16e44d092e70f2e1c2427e8883130101b6331899d094216e44c089a1007a01ae2b584fd03be4df202fc2d70079016e02785870b72258401e81eb0562017c02d89590c52149426f896525161864035842512aa12a41ac833b1bde3984859406b92c20d8c20590e10a9e0e044ad885b200e255c13f843725b9)))) (q (q (ReplayFast.packedGroup 6 0x1f402f40b78002233c44185bf00460084146925d0cb202ce30180af8da611ba054c0010aea518c05480af0b364b0437290f50be102be05492a128c60d5c1a981551f6a00cc0e99275283e0f4432a867281534a84a318575000202a42cd81c70dca3ed42f8822302a902a600092a10b82518c1f880b72632090a04dd20522621152030c4250415011e023842500020014105404791061984030863b0cca2ee402e8ccb008e170474d4061910618ec33280050cc22ee402e8ccb0c82184c995404180c2010203ec107000e02a42df809b0b8a00142dc84870e2201f204dc0af05ae001404d40af85ae00144c6801705ae001416a884309ca13a44c48987130616fc102898e81530b5c0028992814b198c4f540998cc6279204bc0970132028e2068f56812f005c32386250b72220c243814b085203fc5c480971e42356c5d68ffd1671027e3129447085e026658a8774812f161c0f5858b16722b2c5088ae31b862c0204ac199033639c2047c4e5002d015e4f58057011e00642e285bb182635644fc8b3b00da077c7ef87970e124a5464b40939fbe2cea047c5c1011d024660989f9154e34ec64b8d212192187c092945d0eb236aa047c5bf19b9015e04788ed0b82023c3328056811f000405e801880af354402b8ba8811b3ae412c824f2125022e27780ae810325ec0ef8d7480ff357c55c8ca5289a352a01bc00727d200da03dd2052262027a036c06d167501e63ba808480db001462e82d71825017e50d8ad51386396c0048cc3160d00c6205830d0b55004e03d89f11cf201e44fa808100f6017c4fe80070526004c03f806d259a4b640918331265a00c203fc0130efa0efc03f401380be004c04c807f80fe004c06d407f80f2017c4b189fd13ea001c25387ac80f3017c4fe84a7000e0204009896300f2017c06d803d03b601fc08d809880f324b400980db000e258c4e1833107de1d5c379808b00f2094a045c05f094e27f2009c07b13e239e4040896300f6017c4fe8007106a0044496801313ea0a4c2ff401380260a2c0364081800e1c944b180810ec61c2403c8030810301ec4f886631402020439289d3106a4b8c14589e08103258c4e1892d015220f4047407f80be27f412986ef0f42174c2b7808080f3076c4a5405f80f627c473c800700fe27d402f89c31106264c01e80790076050c4fc407f80fe02062da89f880ff01ec4f88e7900f3167444180791325017e02f800701d600f202fc01112c6021401e8007252a1c143c9805f07a644b44fc8ffd254227d202fc07b13e239e401e807b000e014c441814503a2264c171805f13f101ee212800113ea270c03d89f9000e00f404281df1fbe1e5c3849295002101ee00385bb007a021402781df067609840084079800e00f417181d100bd01de0018f0480eb25ec5fb8a4918262f646648b6680cf243420d406180ee0184049809500ce07fc0028661110622e47a088a280cf01d403c806700ee024c04a889d1e8222d203bc07500c201dc0ff806703b2199447d8425045501de030866100f201dc44188a280f3018433080751106241203bc1df03c2214a03ac00100c2199440f406780c222b416d887280cb10241f980fb10ad01860308065002e13944068017096e137c3f480670d821d74003812508ba10d4409406781260244936800680cb018403380651212224493087ab0de621f404880950be5019644f884d1122024c0488095116e23fc38c871b0d6e1d4c36188db24da24044708065188e06e2033c00112010186030881f1066005c049881900ea001c40684db1026019c9584075800e025c049922f00cf1dfc38e88ff10010186049809100c2227c45b88ff0e321c6c35b87530d862134936817711c2048c95e889100cb0cc404b8091012a236c48083ed06a62342030c00710021fcc048809511fe1c6435b88db0b7e209202ec66500af249403386650cc22d1c0ff80571ae241e43cb8709000a01e400340578cca19845a381dd03fe00144ce80571ada3ff43cb8709252a001a02bc6650c7626743308b4703ba07fc00285870d9a15ec117800703d63d041a3815925e2355a025c2fb1bfd011655c8a330102299201cc0a3000d00de1488006805f4a544ce402b841e4d0410d40178b7217148f9802b08ea005c017815100ee00e401e82d511320a9403285bf003a00da017c5bf03d647cc0158475005e012c02285c5090a02dc1098715007901160a985c526fd00e601c802f008a01842cc8c730b8a0d72022c0390b7e1f0c239403980720bc4025803d005611d48f98057008a3794239949100ba01ec2df807480f73f0c85d90b51bee11fc1c890b90742013a03ac00703be075202ec5c5113101169018057002e00e4178805d00fe19142dc91f3002e00ac23a8045009600bc01e947f0426149c64480d101c2243403a816723163794008853100f6360c11288d4808b16b4022407f80ba480c01e802b08ea0aa438a405d805611d48f98cf280af005c01c83091ce100e60158475009600e42228cb10a96111c8f9805d11b2083402b86f708e501760158475009600e4222854b1dce111c224805d005611d403f91f3295200f402b871505a211ca03fc34d1fdd015e015847523e652a4017803d2406015c38a84870b6e16f41f08da5041901760f592d70b3211ca02bc39d1fdd00e6415802b08ea) (ReplayFast.packedGroup 6 0x1c1437f87930e263f7c4fc8d950c5a22a44248c6f05de0bac0ab8159000e11141168511008a0a9c99c4001800a0084005863b015200047f2400b800a0004034800f03b6002a007c001001e0d1c0ec800b820e170400580470f9247dc017400f802a00840838001007e011c3e480c523ee1ddc0088353001e4a8412f8fab006e0efc27d80068043010c0108049008e1f248fb8041000a041c016802b06f900b60219367009201040029131240a43d40168815006500860208049008e1f248fb8005020e008406081d9005d008602180210009012601f800480870014008c041020e1704008402f8cca00ba020c001000900ce21084451b2618ec2794005800a1984019403f8b82002a01dd2bd000d001633081ff008e1f248fb8005002a161c01d8b7b017e4a545b4403b8d4a017201cc50b000d00de0038ba70a364ef2019c01513ed0046008804e805318bc7a380531711009e00e802680470cec9c5401b8ed2004a005c1070072013c000800b0023005431d86651fca010c559400b8072002c000827a800f001c01b8022801f02746408575088620c42c14007801e001c441809913d5003e00383cb009e005c27284b7000a16fc441800f13ce00444e4801b1245008e0038c970046356444180408047008c4fc8baf1826001c00281e1252a1c143c9809280472ebc6098007000a36544f58c9722b200046ac8023007e357a011c6350ef210947874007806e008c02480071ab2001c62e8029167600cc215804e806700ec2128d088053001c5d78c5d03c201b459d905700d61c144fc879322b2192c3168057007641e468484c71abd008e0248007006e00046aa802300160292011c023000e00048ac800111ee00cc05485b51abe27e42b780290121008e00380011aaa31741408aa71a120134690866300ae0ce4011806d19a90136000800b22b101260038c13006f005401b4007800e005c02684df13ae005c0268049096e0144491898b050216fc36c89e703c2016a028c017009a13944e4404d813227ac04b85bf13cd012600b84e90712026402b40418002456201bc66113d5009e09990a3004e3cd200cc9d1006e010400b84b7003201f4024401993a2161c01b80190082005c25b833d12f6013450c929d00a901364bd80ab040101062c38019067a00546b78ab91d6225ec0048b510102080201bc0150b8a004a019c0150c4a004a00fceb9011a092c76040159106005400f8051001a00a632f8044804338e47078036802b220c0208015003e00840148037017200042e08032806f0df41a9808880530084020801f226200a496b8e388053010402880151106165403040218152010200fc04100020104060904700a2005472981d90c76007c902806305ee16d444185c10b2a1664030865f11860e04014807d00f2068c0108939061603fc73640298cca03040ec8007133a00a401b87070ec201340218aa308f229fa026c0070c96015c0268a7080c7002c0204061a26215a404d93f280a301040008041015218b4317860f008200540058665000e267415f80290172190417487c7150e2ab47258aae8083220c01cc76900c207fc2f1402f805e001a00ac03900a2150400a8003110607fc02084b7014e0eb496c40418072150400a888303fe314c001866511f201040034051800600e42a08015110607fc332800718be26740148aab1a7a0b6422640458cb210a4411402b824600aa01cc015007218ca020cc5f16fa267201cc65d0cae10a4301825b162900ce332800700520afc4ce8dbb05d228b45388a9901be284a00ac003001600cc005863b00ee00540ec80030cca001c014829d052e17d446540338cca001c75d8028802b000c01986031106003400a830b00ce196a00ac00b018218ec03b813300720d3c00184f50dce00cc30584530b2601d4181830902c64e5400a80451e5a3de400382d927fe453434c805101ad00ce31d800b018201dc01c8003069e13d42c986e70082018c3188355026601d41879327121a00cc75f8f7900f2022a019c243048e00cc14740758c760f9a031c25b00bf10a458a4041818200e430680410d9e219a020c0c10072196c2a38e8d10cd00e6060800b0c7601dc001859b0c0e18042bc857304b600e437380410cb6017c44194a880bf017c441844e80bf166c30085730af204cc31d94371d3a0a6c796804581161994050404185fe0c2415d8b1501fe016201cc00309de13d42a086b1096900b62229205226201ec76a8e168057199401c402580fa00f2011c4cb098a3482010ca1b140a281c5048af716f9002e00585bf0b260d442da8e9f005a004a005c0010b6a002c15992d90b8216fc279400b800200942cd8883001a16fc00580210046180c898812f015d008e2f88022804b008405b40238cb2195c18180b28043002c441800d0b7e00042f885b5005602a4795862f1186490c22184290b82021c440883d019a46e42cd80c100be1654171804f0b1628a421e400b910600342df80010be216d401580a91e56008401280230c02195c04380bb0cbe230c21485c1066a0b8c0428881107a0e040058595122a018c060858b0246011403a858516a22c840208b068177008c05bc6010cae19641818883001a00042f880b39dce2112011c8830046008414685bf000217c405485c1119e497471c80b706061384059830680bf)) (q (ReplayFast.packedGroup 4 0x56291851b13b1004e2dc8004802316fc002400f80de0012003c007007100361c6804e801713dc0b440078896001a004c39f0061000e293826f0169000644180050c4a000c00b84db0002003c05187750606153432b4003800a005c00785c50006197c2764003800a18940068045000a00242df81eb06b2013c00b8647004a009a000c0050b8a001400b8013000a000c00580110c4a16fc0008015088a1c7c2884015800a000c00580110efa003c2764013800a000c0058011012a151c28740118c4a0a9c038400b800a16fc004801300e60012004c5c50009000e00286250cae196400185d925e2175c13685030219000e00286250cb2181c6e580050b7e07ac31285db031a17140278f470cb2000c000800f11020194184858b004a007c5638ac9159a2b441fc8ace80070744000c0110b6a16ec02785b90002002400a80291e8e000c0038f210f2a1d54011800a802b003c2da884905fe16ec2dc81eb0012006c17184f310be42a2009d36704c9004620c805f1091003e04f8004800300044fa400b8002270a004c001052500160008012800700044fa8b51001202040028d6f000232940008003000e2ae44bd929502b21c1437f852524fe1e4c8f2807f05de3f7c28a8034800b00045a88081001227d44bd8ab91216155c00c8ca5252a) (q (ReplayFast.packedGroup 3 0xd641f8842507c638240f884bd026a48ac0038025001d001e0028001002e52ac005800709d9003e05880c3202237b4752904302f603c470182e70159003600e8f3480074294851800d1bd9000600280170c8e003c9158013004a001400780172406118c04780010b7e07ac32180110622000c6e5858b003500460028017001e480c231808f121a0b7c02c400f800a005c2738711001e00440f5400f800a005c3238025011e006401d800f00021bc42df801d002a42aa00dc01f1c09006600285b90dee00641088005002e191c2df81eb00b1006600280170c8e16e437b808f0b7e07ac025820f00b1005600a93f713e5) (ReplayFast.packedGroup 2 0x5002e191c00285c5007a00142df800103d6001400b8565020206d44868e1d0b7206440c9858b0106084a000c005002e16fc2dc8007251607ac188800100fa162ca0d81cf001200740014001800a16fc0f58001026600947b3800c800f4a2c00280010b7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34886 : (runProg 6 (evenMask 217) (s34886,get4 s34886 0) p34886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h104 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s34886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3995 u12 12) u76 76) u93 93),Z7298,(R u1 Z3 1)⟩,⟨Z938,(R (R Z4903 u12 12) u76 76),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z5377 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6811,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4187 u84 84),Z7494,(R Z165 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5007 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5528 u93 93),Z2204,Z2204⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4687,Z7644,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 Z1588 96),(R (R Z5107 u84 84) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z7052 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R Z5249 u86 86),Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3750,Z7146,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4024 u12 12) u76 76),Z7329,(R u65 Z21 65)⟩,⟨Z978,(R (R Z4922 u78 78) u86 86),Z978,Z978⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5407 u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3033 57),Z6842,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,(R Z4308 u90 90),Z7522,Z247⟩,⟨Z1352,(R Z5028 u78 78),Z1352,Z1352⟩,⟨Z2230,(R Z5576 u93 93),Z2230,Z2230⟩,⟨Z3390,(R Z6945 u119 119),Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R (R Z4742 u12 12) u76 76) u78 78),(R Z7699 u88 88),Z436⟩,⟨(R u65 Z1692 65),(R Z5146 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z5766,Z2412,Z2412⟩,⟨Z3608,Z7073,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5278 u86 86),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2634 u52 52),Z6739,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,Z7179,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u78 78),(R Z7400 u88 88),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z4944 u78 78) u90 90),Z1049,Z1049⟩,⟨(R u57 Z2102 57),Z5452,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6878,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z4480,Z7569,(R u7 Z306 7)⟩,⟨Z1384,(R (R Z5058 u84 84) u86 86),Z1384,Z1384⟩,⟨Z2248,Z5667,Z2248,Z2248⟩,⟨Z3454,(R Z6982 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4760 u12 12) u76 76) u84 84),Z7741,(R Z517 u12 12)⟩,⟨Z1733,(R Z5173 u84 84),Z1733,Z1733⟩,⟨Z2439,Z5798,Z2439,Z2439⟩,⟨Z3658,Z7095,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4854 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1873,(R Z5315 u90 90),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6760,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3840,Z7209,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4136 u84 84) u93 93),(R Z7438 u88 88),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5489,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6900 u119 119),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,Z7599,(R u71 Z330 71)⟩,⟨(R u96 Z1427 96),(R (R Z5079 u84 84) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2276,Z5687,Z2276,Z2276⟩,⟨Z3512,Z7016,Z3512,Z3512⟩⟩,⟨⟨Z625,(R (R (R Z4779 u12 12) u76 76) u86 86),Z7776,Z625⟩,⟨Z1763,(R (R Z5201 u86 86) u90 90),Z1763,Z1763⟩,⟨Z2487,Z5837,Z2487,Z2487⟩,⟨Z3713,(R Z7118 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R Z4874 u12 12) u76 76),Z882,Z882⟩,⟨Z1923,(R Z5354 u90 90),Z1923,Z1923⟩,⟨Z2836,Z6786,Z2836,Z2836⟩,⟨Z3931,(R Z7245 u88 88),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4006 u12 12) u76 76),Z7303,(R u1 Z7 1)⟩,⟨Z956,(R (R (R Z4907 u78 78) u84 84) u93 93),Z956,Z956⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5384 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),(R Z6817 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4221 u86 86),Z7503,(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),(R Z5013 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5542 u93 93),Z2210,Z2210⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z395 1),Z4715,Z7654,(R u1 Z395 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5127 u84 84),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨Z3570,(R Z7057 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4804 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5254 u86 86),Z1818,Z1818⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6720 u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3757,Z7152,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4030 u12 12) u76 76),Z7339,(R u65 Z26 65)⟩,⟨Z987,(R (R Z4928 u78 78) u86 86),Z987,Z987⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5419 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3047 121),Z6848,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z267,Z4340,Z7527,Z267⟩,⟨Z1364,(R Z5035 u78 78),Z1364,Z1364⟩,⟨Z2235,Z5653,Z2235,Z2235⟩,⟨Z3422,Z6952,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4746 u12 12) u76 76) u78 78),(R Z7709 u88 88),(R Z462 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5150 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,Z5772,Z2425,Z2425⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4839 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 Z1854 116),(R Z5285 u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2643 116),Z6744,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3808,Z7185,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u78 78),Z7405,(R u1 Z42 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4950 u78 78) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z5466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6886,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4516,(R Z7581 u88 88),(R u7 Z317 7)⟩,⟨Z1388,(R (R Z5064 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2256,Z5672,Z2256,Z2256⟩,⟨Z3471,(R Z6988 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z535,(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z7747 u119 119),Z535⟩,⟨Z1743,(R Z5179 u84 84),Z1743,Z1743⟩,⟨Z2444,Z5810,Z2444,Z2444⟩,⟨Z3666,Z7099,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4860 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z5319 u90 90),Z1894,Z1894⟩,⟨Z2719,Z6766,Z2719,Z2719⟩,⟨Z3859,Z7220,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),Z7449,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4991 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5494,Z2177,Z2177⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩,⟨⟨Z334,Z4596,Z7608,Z334⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5086 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,Z5692,Z2285,Z2285⟩,⟨Z3522,Z7037,Z3522,Z3522⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R Z7793 u119 119),(R (R Z650 u78 78) u93 93)⟩,⟨Z1768,(R (R Z5207 u86 86) u90 90),Z1768,Z1768⟩,⟨Z2507,Z5842,Z2507,Z2507⟩,⟨Z3719,(R Z7122 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4881 u12 12) u76 76),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5358 u90 90),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2846 u56 56),Z6794,(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨(R (R (R Z3975 u12 12) u76 76) u78 78),Z7254,(R (R (R Z3975 u12 12) u76 76) u78 78),(R (R (R Z3975 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u12 12) u76 76),Z7310,(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R Z4913 u78 78) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5392 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6829 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4247 u86 86),Z7508,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5017 u78 78),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2219,(R Z5552 u93 93),Z2219,Z2219⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),Z7675,(R u65 Z418 65)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z5131 u84 84),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5745,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3585,Z7061,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4808 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,(R Z5266 u86 86),Z1833,Z1833⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6727,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z7159,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4042 u12 12) u76 76),Z7355,(R u65 Z30 65)⟩,⟨Z1024,(R (R Z4933 u78 78) u86 86),Z1024,Z1024⟩,⟨(R u104 Z2078 104),Z5443,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3057 121),Z6856,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z271,Z4368,Z7539,Z271⟩,⟨Z1372,(R Z5040 u78 78),Z1372,Z1372⟩,⟨Z2239,Z5657,Z2239,Z2239⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z7719 u88 88),(R (R Z488 u76 76) u78 78)⟩,⟨Z1712,(R Z5156 u84 84),Z1712,Z1712⟩,⟨Z2429,Z5782,Z2429,Z2429⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4843 u12 12) u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 Z1858 116),(R Z5291 u86 86),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2659,Z6749,Z2659,Z2659⟩,⟨Z3823,Z7194,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u78 78),Z7416,(R u65 Z63 65)⟩,⟨Z1088,(R Z4956 u78 78),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5472,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z6890 u88 88),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z321 71),Z4547,(R (R Z7587 u88 88) u119 119),(R u71 Z321 71)⟩,⟨Z1392,(R (R Z5068 u84 84) u86 86),Z1392,Z1392⟩,⟨(R Z2266 u12 12),Z5678,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3491,Z6995,Z3491,Z3491⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4769 u12 12) u76 76) u86 86),(R Z7753 u119 119),(R Z543 u76 76)⟩,⟨Z1752,(R Z5188 u84 84),Z1752,Z1752⟩,⟨Z2451,Z5817,Z2451,Z2451⟩,⟨Z3674,Z7104,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4864 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z5328 u90 90) u93 93),Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z6770,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3864,Z7228,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4164 u84 84),Z7464,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z4995 u78 78),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5508,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),Z4620,Z7619,(R u7 Z339 7)⟩,⟨Z1564,(R Z5092 u84 84),Z1564,Z1564⟩,⟨(R Z2292 u76 76),Z5697,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3531,(R Z7042 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z657,(R (R (R Z4790 u12 12) u76 76) u90 90),(R Z7822 u119 119),Z657⟩,⟨Z1777,(R Z5216 u86 86),Z1777,Z1777⟩,⟨(R u57 Z2522 57),Z5849,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3729,Z7130,Z3729,Z3729⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4887 u12 12) u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z1951 104),(R Z5364 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2851,Z6799,Z2851,Z2851⟩,⟨(R (R (R Z3982 u12 12) u76 76) u86 86),Z7261,(R (R (R Z3982 u12 12) u76 76) u86 86),(R (R (R Z3982 u12 12) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4019 u12 12) u76 76),Z7320,(R u1 Z17 1)⟩,⟨Z972,(R (R Z4917 u78 78) u84 84),Z972,Z972⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5398 u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3029 57),(R (R Z6838 u88 88) u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4272 u90 90),(R Z7515 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5022 u78 78),Z1341,Z1341⟩,⟨Z2224,(R Z5566 u93 93),Z2224,Z2224⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R Z7690 u88 88),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z5136 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z5756,Z2403,Z2403⟩,⟨Z3594,Z7068,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1845 104),(R Z5271 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2602 116),Z6734,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3784,(R Z7169 u119 119),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4047 u12 12) u76 76),Z7364,(R u65 Z34 65)⟩,⟨Z1041,(R (R Z4940 u78 78) u90 90),Z1041,Z1041⟩,⟨(R u57 Z2091 57),Z5447,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3069,Z6865,Z3069,Z3069⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4419 u93 93),Z7549,(R (R Z297 u78 78) u86 86)⟩,⟨Z1376,(R Z5052 u78 78),Z1376,Z1376⟩,⟨Z2243,Z5663,Z2243,Z2243⟩,⟨Z3445,Z6972,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z7729 u88 88) u119 119),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1723,(R Z5168 u84 84),Z1723,Z1723⟩,⟨Z2433,Z5790,Z2433,Z2433⟩,⟨Z3649,Z7088,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1862 104),(R Z5297 u86 86),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6754,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3833,Z7202,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u84 84),Z7427,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z4961 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6894,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4560,Z7591,(R u71 Z326 71)⟩,⟨Z1398,(R (R Z5073 u84 84) u90 90),Z1398,Z1398⟩,⟨Z2270,Z5682,Z2270,Z2270⟩,⟨Z3503,Z7001,Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R (R Z4775 u12 12) u76 76) u86 86),(R Z7767 u119 119),Z609⟩,⟨Z1759,(R (R Z5197 u86 86) u90 90),Z1759,Z1759⟩,⟨Z2461,Z5826,Z2461,Z2461⟩,⟨Z3707,Z7110,Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z4869 u12 12) u76 76),Z864,Z864⟩,⟨Z1919,(R (R Z5338 u90 90) u93 93),Z1919,Z1919⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6779,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3881,(R Z7240 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z160,(R Z4174 u84 84),Z7489,Z160⟩,⟨(R Z1205 u56 56),(R Z5000 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2193,(R Z5524 u93 93),Z2193,Z2193⟩,⟨Z3333,Z6919,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),Z4648,(R Z7633 u88 88),(R u71 Z362 71)⟩,⟨Z1579,(R Z5098 u84 84),Z1579,Z1579⟩,⟨Z2310,Z5703,Z2310,Z2310⟩,⟨Z3547,Z7046,Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R (R Z4794 u12 12) u76 76) u90 90),Z7837,Z705⟩,⟨Z1790,(R (R Z5233 u86 86) u93 93),Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z5868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z7139,Z3737,Z3737⟩⟩,⟨⟨Z926,(R (R Z4896 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5372 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6806,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),Z7293,(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7299,(R u1 Z4 1)⟩,⟨Z940,(R (R (R Z4904 u78 78) u84 84) u86 86),Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z5380 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6812,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4214 u86 86),Z7495,(R Z166 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5010 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5530 u93 93),Z2207,Z2207⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩,⟨⟨Z387,Z4688,Z7646,Z387⟩,⟨(R u96 Z1589 96),(R (R Z5109 u84 84) u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2332,Z5716,Z2332,Z2332⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4801 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,(R Z5251 u86 86),Z1815,Z1815⟩,⟨(R u121 Z2551 121),Z6716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3752,Z7148,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4026 u12 12) u76 76),Z7333,(R u65 Z22 65)⟩,⟨Z981,(R (R Z4925 u78 78) u86 86),Z981,Z981⟩,⟨(R u104 Z2069 104),(R Z5411 u90 90),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3034 57),Z6844,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z262,(R Z4311 u90 90),Z7523,Z262⟩,⟨Z1358,(R Z5029 u78 78),Z1358,Z1358⟩,⟨Z2232,(R Z5579 u93 93),Z2232,Z2232⟩,⟨Z3412,Z6946,Z3412,Z3412⟩⟩,⟨⟨Z440,(R (R (R Z4743 u12 12) u76 76) u78 78),(R Z7705 u88 88),Z440⟩,⟨(R u65 Z1694 65),(R Z5147 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z5768,Z2413,Z2413⟩,⟨Z3610,Z7074,Z3610,Z3610⟩⟩,⟨⟨Z758,(R (R (R Z4824 u12 12) u76 76) u93 93),Z758,Z758⟩,⟨(R u104 Z1851 104),(R Z5279 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2635 u52 52),Z6740,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,Z7181,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4080 u78 78),Z7401,(R u1 Z39 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4945 u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),Z5453,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z3105 116),(R Z6880 u119 119),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4484,Z7570,(R u7 Z308 7)⟩,⟨Z1385,(R (R (R Z5059 u84 84) u86 86) u93 93),Z1385,Z1385⟩,⟨Z2250,Z5668,Z2250,Z2250⟩,⟨Z3456,(R Z6984 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4761 u12 12) u76 76) u84 84),Z7742,(R Z518 u12 12)⟩,⟨Z1734,(R Z5174 u84 84),Z1734,Z1734⟩,⟨Z2440,Z5800,Z2440,Z2440⟩,⟨Z3661,(R Z7096 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4857 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R Z5316 u90 90),Z1876,Z1876⟩,⟨(R u116 Z2706 116),Z6761,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3841,Z7212,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z87,(R Z4142 u84 84),(R Z7441 u88 88),Z87⟩,⟨(R u7 Z1145 7),(R (R Z4973 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5490,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6901,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4584,Z7601,(R u71 Z331 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2279,Z5688,Z2279,Z2279⟩,⟨Z3517,Z7018,Z3517,Z3517⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4782 u12 12) u76 76) u86 86),Z7778,(R (R Z646 u78 78) u93 93)⟩,⟨Z1764,(R (R Z5202 u86 86) u90 90),Z1764,Z1764⟩,⟨(R u104 Z2489 104),Z5838,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3715,(R Z7119 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z885,(R (R Z4875 u12 12) u76 76),Z885,Z885⟩,⟨Z1924,(R Z5355 u90 90),Z1924,Z1924⟩,⟨Z2837,Z6787,Z2837,Z2837⟩,⟨Z3939,Z7250,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u12 12) u76 76),Z7307,(R u1 Z9 1)⟩,⟨Z958,(R (R Z4909 u78 78) u84 84),Z958,Z958⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5388 u90 90),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),(R Z6818 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4224 u86 86),Z7504,(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z5014 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R Z5544 u93 93),Z2213,Z2213⟩,⟨Z3359,(R Z6931 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),Z4716,Z7661,(R u1 Z398 1)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5128 u84 84),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5732,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4805 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5256 u86 86),Z1820,Z1820⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6721,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z7154,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4031 u12 12) u76 76),(R Z7346 u88 88),(R u65 Z27 65)⟩,⟨(R Z992 u52 52),(R (R Z4929 u78 78) u86 86),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5421 u93 93),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z3048 121),Z6849,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,Z4344,Z7528,Z268⟩,⟨Z1365,(R Z5036 u78 78),Z1365,Z1365⟩,⟨Z2236,Z5654,Z2236,Z2236⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4747 u12 12) u76 76) u78 78),(R Z7712 u88 88),(R Z464 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5151 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,Z5773,Z2426,Z2426⟩,⟨Z3633,Z7079,Z3633,Z3633⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4840 u12 12) u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u104 Z1855 104),(R Z5287 u86 86),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2647 116),Z6745,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3809,Z7189,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u78 78),(R Z7412 u88 88),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z4951 u78 78) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z5467,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z318 71),Z4520,(R Z7582 u88 88),(R u71 Z318 71)⟩,⟨Z1389,(R (R Z5065 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2259,Z5673,Z2259,Z2259⟩,⟨Z3472,Z6992,Z3472,Z3472⟩⟩,⟨⟨Z538,(R (R (R Z4766 u12 12) u76 76) u84 84),Z7748,Z538⟩,⟨Z1746,(R Z5182 u84 84),Z1746,Z1746⟩,⟨Z2448,Z5812,Z2448,Z2448⟩,⟨Z3668,Z7100,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4861 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5320 u90 90),Z1895,Z1895⟩,⟨Z2735,Z6767,Z2735,Z2735⟩,⟨Z3861,Z7221,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4158 u84 84),Z7450,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z4992 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5501,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3318,(R Z6906 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4602,Z7609,(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5087 u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2289,Z5693,Z2289,Z2289⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4787 u12 12) u76 76) u90 90),Z7812,(R Z651 u93 93)⟩,⟨Z1770,(R Z5210 u86 86),Z1770,Z1770⟩,⟨(R u57 Z2509 57),Z5843,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,(R Z7124 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4882 u12 12) u76 76),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5361 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2848 u56 56),(R Z6795 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R (R Z3976 u12 12) u76 76) u78 78),(R Z7256 u119 119),(R (R (R Z3976 u12 12) u76 76) u78 78),(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4015 u12 12) u76 76),Z7313,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R (R Z4914 u78 78) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5395 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z6832 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4248 u86 86),(R Z7512 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5019 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2220,(R Z5553 u93 93),Z2220,Z2220⟩,⟨Z3376,Z6936,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86),(R Z7677 u119 119),(R u65 Z421 65)⟩,⟨Z1659,(R Z5132 u84 84),Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z5748,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4811 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5268 u86 86),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 Z2589 116),Z6731,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3780,Z7160,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4043 u12 12) u76 76),Z7356,(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4935 u78 78) u86 86),Z1025,Z1025⟩,⟨Z2083,Z5444,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6859,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4376 u93 93),Z7542,(R (R Z294 u78 78) u86 86)⟩,⟨Z1373,(R Z5041 u78 78),Z1373,Z1373⟩,⟨Z2240,Z5658,Z2240,Z2240⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7720 u88 88),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1714,(R Z5159 u84 84),Z1714,Z1714⟩,⟨Z2430,Z5784,Z2430,Z2430⟩,⟨Z3644,(R Z7084 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4844 u12 12) u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1859,(R Z5292 u86 86),Z1859,Z1859⟩,⟨(R Z2665 u119 119),Z6750,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3824,Z7195,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4123 u84 84) u86 86),Z7417,(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4957 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3237 u61 61),Z6891,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4548,Z7588,(R u71 Z322 71)⟩,⟨Z1393,(R (R Z5069 u84 84) u86 86),Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z5679,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3498,Z6997,Z3498,Z3498⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4772 u12 12) u76 76) u86 86),Z7755,(R Z544 u76 76)⟩,⟨Z1755,(R Z5192 u84 84),Z1755,Z1755⟩,⟨Z2452,Z5819,Z2452,Z2452⟩,⟨Z3675,(R Z7106 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4866 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R (R Z5333 u90 90) u93 93),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z6772,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,Z7229,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4167 u84 84),Z7465,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,(R Z4996 u78 78),Z1183,Z1183⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5521 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3324,Z6913,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z340 7),Z4624,Z7620,(R u7 Z340 7)⟩,⟨Z1566,(R Z5095 u84 84),Z1566,Z1566⟩,⟨(R Z2293 u76 76),Z5698,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3534,Z7043,Z3534,Z3534⟩⟩,⟨⟨Z663,(R (R (R Z4791 u12 12) u76 76) u90 90),Z7827,Z663⟩,⟨Z1787,(R (R Z5223 u86 86) u93 93),Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,Z7131,Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4888 u12 12) u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z1954 104),(R Z5366 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z3983 u12 12) u76 76) u86 86),Z7262,(R (R (R Z3983 u12 12) u76 76) u86 86),(R (R (R Z3983 u12 12) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u12 12) u76 76),Z7322,(R u1 Z18 1)⟩,⟨Z973,(R (R Z4919 u78 78) u84 84),Z973,Z973⟩,⟨(R u104 Z2061 104),(R Z5401 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3030 57),Z6839,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4288 u90 90),(R Z7516 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1346,(R Z5023 u78 78),Z1346,Z1346⟩,⟨Z2225,(R Z5567 u93 93),Z2225,Z2225⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4739 u12 12) u76 76) u78 78),(R Z7691 u88 88),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),(R Z5137 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2404,Z5757,Z2404,Z2404⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1846,(R Z5272 u86 86),Z1846,Z1846⟩,⟨(R (R Z2611 u118 118) u122 122),Z6735,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3786,Z7173,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4048 u12 12) u76 76),Z7366,Z35⟩,⟨Z1044,(R (R Z4941 u78 78) u90 90),Z1044,Z1044⟩,⟨(R u57 Z2093 57),Z5448,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4420 u93 93),Z7561,(R (R Z298 u78 78) u86 86)⟩,⟨Z1378,(R Z5053 u78 78),Z1378,Z1378⟩,⟨Z2244,Z5664,Z2244,Z2244⟩,⟨Z3446,Z6973,Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R (R Z4757 u12 12) u76 76) u84 84),Z7734,Z493⟩,⟨Z1724,(R Z5170 u84 84),Z1724,Z1724⟩,⟨Z2434,Z5794,Z2434,Z2434⟩,⟨Z3651,Z7089,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4849 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5302 u86 86),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6756,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3835,Z7203,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),Z7428,(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z4964 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5481,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6895,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4562,Z7593,(R u71 Z327 71)⟩,⟨Z1403,(R (R Z5076 u84 84) u90 90),Z1403,Z1403⟩,⟨Z2271,Z5683,Z2271,Z2271⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨Z620,(R (R (R Z4776 u12 12) u76 76) u86 86),Z7769,Z620⟩,⟨Z1760,(R (R Z5198 u86 86) u90 90),Z1760,Z1760⟩,⟨(R u64 Z2464 64),Z5828,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3708,Z7111,Z3708,Z3708⟩⟩,⟨⟨Z875,(R (R Z4870 u12 12) u76 76),Z875,Z875⟩,⟨Z1920,(R (R Z5339 u90 90) u93 93),Z1920,Z1920⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6780,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3882,(R Z7241 u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4176 u84 84),(R Z7490 u88 88),(R Z162 u12 12)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5001 u78 78),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2194,(R Z5525 u93 93),Z2194,Z2194⟩,⟨Z3337,Z6920,Z3337,Z3337⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4651,(R Z7637 u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u96 Z1584 96),(R Z5100 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5704,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,Z7047,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R (R Z5234 u86 86) u93 93),Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z5871,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,Z7141,Z3738,Z3738⟩⟩,⟨⟨Z928,(R (R Z4897 u12 12) u76 76),Z928,Z928⟩,⟨Z1977,(R Z5373 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6807 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7294,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4002 u12 12) u76 76),Z7300,(R u1 Z5 1)⟩,⟨Z942,(R (R (R Z4905 u78 78) u84 84) u90 90),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5381 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4218 u86 86),Z7497,(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5011 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z5531 u93 93),Z2208,Z2208⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),Z4691,Z7648,(R u1 Z389 1)⟩,⟨Z1598,(R (R Z5111 u84 84) u93 93),Z1598,Z1598⟩,⟨Z2334,Z5718,Z2334,Z2334⟩,⟨Z3568,Z7055,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4802 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,(R Z5252 u86 86),Z1816,Z1816⟩,⟨Z2556,Z6717,Z2556,Z2556⟩,⟨Z3754,Z7149,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4027 u12 12) u76 76),Z7334,(R u65 Z23 65)⟩,⟨Z982,(R (R Z4926 u78 78) u86 86),Z982,Z982⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5413 u90 90),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3045 121),Z6845,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z264,Z4328,Z7524,Z264⟩,⟨Z1359,(R Z5031 u78 78),Z1359,Z1359⟩,⟨Z2233,(R Z5582 u93 93),Z2233,Z2233⟩,⟨Z3413,Z6949,Z3413,Z3413⟩⟩,⟨⟨Z459,(R (R (R Z4744 u12 12) u76 76) u78 78),(R Z7706 u88 88),Z459⟩,⟨(R u65 Z1695 65),(R Z5148 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z5769,Z2415,Z2415⟩,⟨Z3611,Z7075,Z3611,Z3611⟩⟩,⟨⟨Z773,(R (R (R Z4825 u12 12) u76 76) u93 93),Z773,Z773⟩,⟨(R u116 Z1852 116),(R Z5283 u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2637 u52 52),Z6741,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,Z7182,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4088 u78 78),Z7402,(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z4946 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),Z5457,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),Z6884,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4488,Z7572,(R u7 Z314 7)⟩,⟨Z1386,(R (R Z5061 u84 84) u86 86),Z1386,Z1386⟩,⟨Z2253,Z5670,Z2253,Z2253⟩,⟨Z3469,(R Z6985 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z519,(R (R (R Z4762 u12 12) u76 76) u84 84),Z7744,Z519⟩,⟨Z1735,(R Z5176 u84 84),Z1735,Z1735⟩,⟨Z2441,Z5803,Z2441,Z2441⟩,⟨Z3663,Z7097,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4858 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5317 u90 90),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6764,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3854,(R Z7216 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4148 u84 84),Z7446,Z88⟩,⟨(R u7 Z1146 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z5492,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6902,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4588,Z7605,(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5081 u84 84) u90 90),Z1461,Z1461⟩,⟨Z2280,Z5689,Z2280,Z2280⟩,⟨Z3519,(R Z7026 u119 119),Z3519,Z3519⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4783 u12 12) u76 76) u86 86),Z7779,(R Z647 u78 78)⟩,⟨Z1765,(R (R Z5203 u86 86) u90 90),Z1765,Z1765⟩,⟨(R u104 Z2498 104),Z5839,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3716,(R Z7120 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z888,(R (R Z4876 u12 12) u76 76),Z888,Z888⟩,⟨Z1931,(R Z5356 u90 90),Z1931,Z1931⟩,⟨Z2838,Z6789,Z2838,Z2838⟩,⟨(R (R (R Z3973 u12 12) u76 76) u78 78),Z7251,(R (R (R Z3973 u12 12) u76 76) u78 78),(R (R (R Z3973 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4011 u12 12) u76 76),Z7308,(R u1 Z10 1)⟩,⟨(R Z964 u84 84),(R (R Z4910 u78 78) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5390 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6819,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4230 u86 86),Z7505,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5015 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2216,(R Z5545 u93 93),Z2216,Z2216⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z401 1),Z4720,Z7667,(R u1 Z401 1)⟩,⟨(R u96 Z1638 96),(R Z5129 u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5733,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3574,Z7059,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4806 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5257 u86 86),Z1822,Z1822⟩,⟨(R (R Z2584 u52 52) u58 58),Z6724,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3775,Z7155,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4032 u12 12) u76 76),(R Z7347 u88 88),(R u65 Z28 65)⟩,⟨(R Z994 u52 52),(R (R Z4930 u78 78) u86 86),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u104 Z2074 104),(R Z5422 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3055 121),Z6850,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z269,Z4347,(R Z7530 u119 119),Z269⟩,⟨Z1369,(R Z5037 u78 78),Z1369,Z1369⟩,⟨Z2237,Z5655,Z2237,Z2237⟩,⟨Z3425,Z6955,Z3425,Z3425⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z7714 u88 88),(R Z466 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5152 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,Z5778,Z2427,Z2427⟩,⟨Z3635,(R Z7081 u119 119),Z3635,Z3635⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4841 u12 12) u76 76),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5288 u86 86),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2649 116),(R Z6747 u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3818,(R Z7191 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4115 u78 78),Z7413,(R u1 Z44 1)⟩,⟨Z1079,(R Z4954 u78 78),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z5468,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3220 64),Z6888,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4524,(R Z7584 u88 88),(R u71 Z319 71)⟩,⟨Z1390,(R (R Z5066 u84 84) u86 86),Z1390,Z1390⟩,⟨(R Z2264 u12 12),Z5675,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3473,Z6993,Z3473,Z3473⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4767 u12 12) u76 76) u84 84),Z7750,(R Z540 u76 76)⟩,⟨Z1749,(R Z5185 u84 84),Z1749,Z1749⟩,⟨Z2449,Z5813,Z2449,Z2449⟩,⟨Z3670,Z7101,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4862 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5321 u90 90),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6768 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,Z7223,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4160 u84 84),Z7455,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z4993 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5502,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3319,Z6907,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),Z4608,Z7614,(R u7 Z336 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5088 u84 84) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2290 u76 76),Z5694,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3525,Z7039,Z3525,Z3525⟩⟩,⟨⟨Z653,(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z7814 u119 119),Z653⟩,⟨Z1771,(R Z5212 u86 86),Z1771,Z1771⟩,⟨(R u57 Z2512 57),Z5846,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z7125 u88 88),Z3725,Z3725⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4883 u12 12) u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5362 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2849 u56 56),Z6796,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7258,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u12 12) u76 76),Z7314,(R u1 Z15 1)⟩,⟨Z969,(R (R Z4915 u78 78) u84 84),Z969,Z969⟩,⟨(R u104 Z2057 104),(R Z5396 u90 90),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3021 57),(R Z6833 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4252 u86 86),(R Z7513 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5020 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,(R Z5557 u93 93),Z2222,Z2222⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R Z7688 u88 88),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R Z5133 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨Z3591,Z7064,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4812 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1842 u52 52),(R Z5269 u86 86),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2590 116),Z6732,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3782,(R Z7162 u119 119),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4044 u12 12) u76 76),Z7358,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z4936 u78 78) u86 86),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z5445,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6862 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4399 u93 93),Z7543,(R Z295 u78 78)⟩,⟨Z1374,(R Z5049 u78 78),Z1374,Z1374⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨Z3441,Z6965,Z3441,Z3441⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7722 u88 88) u119 119),(R (R Z490 u76 76) u90 90)⟩,⟨Z1717,(R Z5163 u84 84),Z1717,Z1717⟩,⟨Z2431,Z5785,Z2431,Z2431⟩,⟨Z3645,Z7085,Z3645,Z3645⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4845 u12 12) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u116 Z1860 116),(R Z5293 u86 86),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6751,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3825,Z7196,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4124 u84 84) u86 86),Z7419,(R u65 Z65 65)⟩,⟨Z1129,(R Z4959 u78 78),Z1129,Z1129⟩,⟨Z2131,Z5475,Z2131,Z2131⟩,⟨Z3256,Z6892,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z324 71),Z4552,Z7589,(R u71 Z324 71)⟩,⟨Z1394,(R (R Z5071 u84 84) u86 86),Z1394,Z1394⟩,⟨(R Z2268 u12 12),Z5680,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3500,Z6998,Z3500,Z3500⟩⟩,⟨⟨Z545,(R (R (R Z4773 u12 12) u76 76) u86 86),Z7756,Z545⟩,⟨Z1757,(R (R Z5193 u86 86) u90 90),Z1757,Z1757⟩,⟨Z2453,Z5821,Z2453,Z2453⟩,⟨Z3677,(R Z7107 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4867 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R (R Z5334 u90 90) u93 93),Z1911,Z1911⟩,⟨Z2764,Z6773,Z2764,Z2764⟩,⟨Z3868,Z7232,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4168 u84 84),Z7468,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1194,(R Z4997 u78 78),Z1194,Z1194⟩,⟨Z2189,(R Z5522 u93 93),Z2189,Z2189⟩,⟨Z3326,Z6914,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4636,Z7627,(R u7 Z342 7)⟩,⟨(R Z1574 u32 32),(R Z5096 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2294 u76 76),Z5700,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3545,Z7044,Z3545,Z3545⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z7829 u119 119),(R (R Z675 u30 30) u46 46)⟩,⟨Z1788,(R (R Z5225 u86 86) u93 93),Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z5858,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,Z7133,Z3733,Z3733⟩⟩,⟨⟨Z917,(R (R Z4892 u12 12) u76 76),Z917,Z917⟩,⟨Z1957,(R Z5367 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6802,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z3984 u12 12) u76 76) u86 86),Z7275,(R (R (R Z3984 u12 12) u76 76) u86 86),(R (R (R Z3984 u12 12) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4022 u12 12) u76 76),Z7326,(R u65 Z19 65)⟩,⟨Z975,(R (R Z4920 u78 78) u84 84),Z975,Z975⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5402 u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3031 57),Z6840,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4291 u90 90),(R Z7518 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1347,(R Z5025 u78 78),Z1347,Z1347⟩,⟨Z2226,(R Z5568 u93 93),Z2226,Z2226⟩,⟨Z3386,Z6942,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4740 u12 12) u76 76) u78 78),(R Z7693 u88 88),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),(R Z5138 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2407,Z5759,Z2407,Z2407⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1847 116),(R Z5273 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2613,(R Z6737 u88 88),Z2613,Z2613⟩,⟨Z3787,Z7174,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4050 u78 78) u84 84),Z7373,(R u1 Z36 1)⟩,⟨Z1046,(R (R Z4942 u78 78) u90 90),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z5449,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3077 64),Z6870,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4473,(R Z7567 u88 88),(R u7 Z304 7)⟩,⟨Z1379,(R Z5056 u78 78),Z1379,Z1379⟩,⟨Z2245,Z5665,Z2245,Z2245⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4758 u12 12) u76 76) u84 84),Z7737,(R Z514 u12 12)⟩,⟨Z1726,(R Z5171 u84 84),Z1726,Z1726⟩,⟨Z2435,Z5796,Z2435,Z2435⟩,⟨Z3653,Z7091,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4850 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1864 116),(R Z5308 u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2700 116),Z6757,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3837,(R Z7204 u88 88),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4132 u84 84),(R Z7436 u88 88),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z4967 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5486,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z6897,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4564,Z7594,(R u71 Z328 71)⟩,⟨Z1409,(R (R Z5077 u84 84) u90 90),Z1409,Z1409⟩,⟨Z2273,Z5685,Z2273,Z2273⟩,⟨Z3506,Z7005,Z3506,Z3506⟩⟩,⟨⟨Z621,(R (R (R Z4777 u12 12) u76 76) u86 86),Z7770,Z621⟩,⟨Z1761,(R (R Z5199 u86 86) u90 90),Z1761,Z1761⟩,⟨(R u64 Z2473 64),Z5830,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3710,Z7112,Z3710,Z3710⟩⟩,⟨⟨Z877,(R (R Z4871 u12 12) u76 76),Z877,Z877⟩,⟨Z1921,(R Z5352 u90 90),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6782 u88 88),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3887,(R Z7242 u88 88),Z3887,Z3887⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4183 u84 84),Z7491,(R Z163 u12 12)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5003 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2196,(R Z5526 u93 93),Z2196,Z2196⟩,⟨Z3339,(R Z6921 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z365 71),Z4660,(R Z7639 u88 88),(R u71 Z365 71)⟩,⟨(R u96 Z1585 96),(R (R Z5103 u84 84) u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5707,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1799,(R Z5247 u86 86),Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7142,Z3739,Z3739⟩⟩,⟨⟨Z932,(R (R Z4899 u12 12) u76 76),Z932,Z932⟩,⟨(R u7 Z1990 7),(R Z5375 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6808,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7295,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4004 u12 12) u76 76),Z7301,(R u1 Z6 1)⟩,⟨Z943,(R (R Z4906 u78 78) u84 84),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5383 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4220 u86 86),Z7502,(R Z189 u76 76)⟩,⟨(R u57 Z1253 57),(R Z5012 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2209,(R Z5540 u93 93),Z2209,Z2209⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),Z4704,Z7649,(R u1 Z392 1)⟩,⟨(R Z1605 u93 93),(R (R Z5113 u84 84) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2336,Z5723,Z2336,Z2336⟩,⟨Z3569,Z7056,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4803 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R Z5253 u86 86),Z1817,Z1817⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3756,(R Z7151 u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u12 12) u76 76),Z7337,(R u65 Z25 65)⟩,⟨Z984,(R (R Z4927 u78 78) u86 86),Z984,Z984⟩,⟨(R u104 Z2071 104),(R Z5417 u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3046 121),(R Z6847 u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z265,Z4334,Z7525,Z265⟩,⟨Z1363,(R Z5034 u78 78),Z1363,Z1363⟩,⟨Z2234,(R Z5586 u93 93),Z2234,Z2234⟩,⟨Z3415,Z6951,Z3415,Z3415⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4745 u12 12) u76 76) u78 78),(R Z7708 u88 88),(R Z461 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5149 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,Z5770,Z2423,Z2423⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4838 u12 12) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1853,(R Z5284 u86 86),Z1853,Z1853⟩,⟨(R u116 Z2642 116),Z6742,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,Z7184,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u78 78),Z7404,(R u1 Z41 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4947 u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z5464,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z6885,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4508,(R Z7578 u88 88),(R u7 Z315 7)⟩,⟨Z1387,(R (R Z5062 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2254,Z5671,Z2254,Z2254⟩,⟨Z3470,(R Z6986 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z531,(R (R (R Z4763 u12 12) u76 76) u84 84),Z7745,Z531⟩,⟨Z1740,(R Z5177 u84 84),Z1740,Z1740⟩,⟨Z2443,Z5809,Z2443,Z2443⟩,⟨Z3665,Z7098,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z5318 u90 90),Z1893,Z1893⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6765,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3858,Z7217,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),Z7447,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4978 u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5493,Z2171,Z2171⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6904,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4592,Z7606,(R u71 Z333 71)⟩,⟨Z1464,(R (R Z5083 u84 84) u90 90),Z1464,Z1464⟩,⟨Z2282,Z5691,Z2282,Z2282⟩,⟨Z3521,Z7031,Z3521,Z3521⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4784 u12 12) u76 76) u90 90),Z7791,(R (R Z649 u78 78) u93 93)⟩,⟨Z1767,(R (R Z5206 u86 86) u90 90),Z1767,Z1767⟩,⟨(R (R Z2503 u110 110) u128 128),Z5841,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3718,(R Z7121 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z889,(R (R Z4877 u12 12) u76 76),Z889,Z889⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5357 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2839,Z6793,Z2839,Z2839⟩,⟨(R (R (R Z3974 u12 12) u76 76) u78 78),Z7253,(R (R (R Z3974 u12 12) u76 76) u78 78),(R (R (R Z3974 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u12 12) u76 76),(R Z7309 u88 88),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z4912 u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5391 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4238 u86 86),Z7506,(R (R Z193 u76 76) u84 84)⟩,⟨Z1302,(R Z5016 u78 78),Z1302,Z1302⟩,⟨Z2217,(R Z5550 u93 93),Z2217,Z2217⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),Z4732,Z7674,(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5130 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5737,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3579,Z7060,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4807 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z5258 u86 86),Z1827,Z1827⟩,⟨(R (R Z2585 u54 54) u58 58),Z6725,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R Z7157 u119 119),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4036 u12 12) u76 76),(R Z7349 u88 88),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4931 u78 78) u86 86),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5424 u93 93),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z3056 121),Z6852,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z270,Z4356,Z7533,Z270⟩,⟨Z1370,(R Z5038 u78 78),Z1370,Z1370⟩,⟨Z2238,Z5656,Z2238,Z2238⟩,⟨Z3427,Z6961,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4750 u12 12) u76 76) u78 78),(R Z7715 u88 88),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5155 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z5781,Z2428,Z2428⟩,⟨Z3641,Z7082,Z3641,Z3641⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z4842 u12 12) u76 76),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u104 Z1857 104),(R Z5290 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2655,Z6748,Z2655,Z2655⟩,⟨Z3822,Z7192,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u78 78),Z7415,(R u65 Z62 65)⟩,⟨Z1082,(R Z4955 u78 78),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3221 64),Z6889,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4540,(R Z7585 u88 88),(R u71 Z320 71)⟩,⟨Z1391,(R (R Z5067 u84 84) u86 86),Z1391,Z1391⟩,⟨(R Z2265 u12 12),Z5676,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3489,Z6994,Z3489,Z3489⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),Z7751,(R Z541 u76 76)⟩,⟨Z1750,(R Z5186 u84 84),Z1750,Z1750⟩,⟨Z2450,Z5816,Z2450,Z2450⟩,⟨Z3672,Z7103,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4863 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R Z5322 u90 90),Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u61 61),Z6769,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,Z7224,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4162 u84 84),Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4994 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z5504,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),Z4616,Z7615,(R u7 Z337 7)⟩,⟨Z1553,(R Z5090 u84 84),Z1553,Z1553⟩,⟨(R Z2291 u76 76),Z5696,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3527,Z7041,Z3527,Z3527⟩⟩,⟨⟨Z654,(R (R (R Z4789 u12 12) u76 76) u90 90),Z7820,Z654⟩,⟨Z1773,(R Z5215 u86 86),Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3727,(R (R Z7127 u88 88) u119 119),Z3727,Z3727⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4885 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5363 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2850 u56 56),Z6798,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),Z7259,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4018 u12 12) u76 76),Z7317,(R u1 Z16 1)⟩,⟨Z971,(R (R Z4916 u78 78) u84 84),Z971,Z971⟩,⟨(R u104 Z2058 104),(R Z5397 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),(R Z6835 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4256 u90 90),(R Z7514 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5021 u78 78),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2223,(R Z5564 u93 93),Z2223,Z2223⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4736 u12 12) u76 76) u78 78),(R Z7689 u88 88),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),(R Z5134 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5754,Z2402,Z2402⟩,⟨Z3593,Z7065,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5270 u86 86),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2596,Z6733,Z2596,Z2596⟩,⟨Z3783,Z7167,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4046 u12 12) u76 76),Z7359,(R u65 Z33 65)⟩,⟨Z1038,(R (R Z4937 u78 78) u90 90),Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z5446,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6863,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4415 u93 93),Z7548,(R Z296 u86 86)⟩,⟨Z1375,(R Z5050 u78 78),Z1375,Z1375⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨Z3443,Z6967,Z3443,Z3443⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z7727 u88 88),(R (R Z491 u78 78) u90 90)⟩,⟨Z1720,(R Z5166 u84 84),Z1720,Z1720⟩,⟨Z2432,Z5788,Z2432,Z2432⟩,⟨Z3647,Z7087,Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R Z4847 u12 12) u76 76),Z811,Z811⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5294 u86 86),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u116 Z2694 116),(R Z6753 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3830,Z7199,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4128 u84 84) u90 90),Z7420,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z4960 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5476,Z2136,Z2136⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6893,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4556,Z7590,(R u71 Z325 71)⟩,⟨Z1396,(R (R Z5072 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2269,Z5681,Z2269,Z2269⟩,⟨Z3501,(R Z7000 u119 119),Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R (R Z4774 u12 12) u76 76) u86 86),Z7763,Z599⟩,⟨Z1758,(R (R Z5196 u86 86) u90 90),Z1758,Z1758⟩,⟨Z2454,Z5822,Z2454,Z2454⟩,⟨Z3679,Z7108,Z3679,Z3679⟩⟩,⟨⟨Z859,(R (R Z4868 u12 12) u76 76),Z859,Z859⟩,⟨Z1914,(R (R Z5336 u90 90) u93 93),Z1914,Z1914⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6775,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3875,(R Z7238 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4170 u84 84),(R Z7485 u119 119),Z141⟩,⟨(R Z1203 u32 32),(R Z4998 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,(R Z5523 u93 93),Z2191,Z2191⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),Z4644,(R Z7629 u119 119),(R u71 Z361 71)⟩,⟨(R Z1577 u32 32),(R Z5097 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3546,Z7045,Z3546,Z3546⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z7831 u119 119),(R (R Z677 u30 30) u46 46)⟩,⟨Z1789,(R (R Z5228 u86 86) u93 93),Z1789,Z1789⟩,⟨(R u121 Z2541 121),Z5862,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z7138,Z3735,Z3735⟩⟩,⟨⟨Z922,(R (R Z4893 u12 12) u76 76),Z922,Z922⟩,⟨(R u104 Z1963 104),(R Z5371 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7289 u119 119),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4023 u12 12) u76 76),Z7328,(R u65 Z20 65)⟩,⟨Z976,(R (R (R Z4921 u78 78) u86 86) u90 90),Z976,Z976⟩,⟨(R u104 Z2067 104),(R Z5403 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3032 57),Z6841,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R Z7519 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1349,(R Z5027 u78 78),Z1349,Z1349⟩,⟨Z2228,(R Z5571 u93 93),Z2228,Z2228⟩,⟨Z3388,Z6943,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4741 u12 12) u76 76) u78 78),(R (R Z7696 u88 88) u119 119),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5142 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z5760,Z2409,Z2409⟩,⟨Z3606,Z7072,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1849 104),(R Z5276 u86 86),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2632,Z6738,Z2632,Z2632⟩,⟨Z3789,Z7175,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4052 u78 78) u84 84),Z7398,(R u1 Z37 1)⟩,⟨Z1047,(R (R Z4943 u78 78) u90 90),Z1047,Z1047⟩,⟨(R u57 Z2100 57),Z5450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z3090 64),Z6871,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4476,Z7568,(R u7 Z305 7)⟩,⟨Z1381,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1381,Z1381⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z3449,Z6978,Z3449,Z3449⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7740 u119 119),(R Z515 u12 12)⟩,⟨Z1729,(R Z5172 u84 84),Z1729,Z1729⟩,⟨Z2437,Z5797,Z2437,Z2437⟩,⟨Z3656,Z7092,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4853 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5312 u86 86),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6758,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3839,Z7207,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4134 u84 84) u93 93),(R Z7437 u88 88),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5488,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6898,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R Z7596 u119 119),(R u71 Z329 71)⟩,⟨(R (R Z1419 u12 12) u32 32),(R (R Z5078 u84 84) u90 90),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2274,Z5686,Z2274,Z2274⟩,⟨Z3509,Z7012,Z3509,Z3509⟩⟩,⟨⟨Z623,(R (R (R Z4778 u12 12) u76 76) u86 86),Z7772,Z623⟩,⟨Z1762,(R (R Z5200 u86 86) u90 90),Z1762,Z1762⟩,⟨(R u104 Z2485 104),Z5833,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3712,Z7114,Z3712,Z3712⟩⟩,⟨⟨Z879,(R (R Z4872 u12 12) u76 76),Z879,Z879⟩,⟨Z1922,(R Z5353 u90 90),Z1922,Z1922⟩,⟨(R (R Z2771 u119 119) u125 125),Z6783,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7244 u88 88),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4184 u84 84),Z7493,Z164⟩,⟨Z1235,(R Z5005 u78 78),Z1235,Z1235⟩,⟨Z2198,(R Z5527 u93 93),Z2198,Z2198⟩,⟨Z3341,Z6922,Z3341,Z3341⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4666,Z7643,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u96 Z1586 96),(R (R Z5105 u84 84) u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5708,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1813,(R Z5248 u86 86),Z1813,Z1813⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,Z7145,Z3741,Z3741⟩⟩,⟨⟨Z935,(R (R Z4900 u12 12) u76 76),Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z5376 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6810,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),Z7297,(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34886 ok34886)
