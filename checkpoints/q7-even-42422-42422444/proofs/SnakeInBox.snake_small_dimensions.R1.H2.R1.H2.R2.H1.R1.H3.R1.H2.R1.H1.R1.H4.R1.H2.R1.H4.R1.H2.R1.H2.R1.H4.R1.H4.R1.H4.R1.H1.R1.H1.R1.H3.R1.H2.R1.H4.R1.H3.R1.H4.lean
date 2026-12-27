import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s27933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646433427467) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 1053962166686482522) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714439) (lf 828752501456273430) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 79174032212100) (lf 1053942375476805660) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 7453205256490795139080) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 936849888300892192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342661)) (node (node (lf 1204243) (lf 8053653548) (lf 1204243) (lf 1204243)) (node (lf 104465551409306) (lf 8191029985643268849676) (lf 104465551409306) (lf 104465551409306)) (lf 15101206689) (lf 3408249)) (node (node (lf 18143888236557) (lf 119853479051316) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 6272631656766815633428) (lf 113263053914246) (lf 113263053914246)) (lf 2023651) (lf 6845464587))) (node (node (node (lf 1335429) (lf 128649974349848) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 6493884492663606050824) (lf 12282355879) (lf 12282355879)) (node (lf 1008921229322190992) (lf 7305766419586253045782) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277083)) (node (node (lf 112709673787525) (lf 6845923356) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 6494019600652427411464) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 855785095276511268) (lf 122610245066955) (lf 122610245066955)) (lf 3342667)) (node (node (lf 14161240211) (lf 1144030862041055276) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 7453223273088327909388) (lf 140200551833775) (lf 140200551833775)) (lf 13208400242012121219142) (lf 117656804573195)) (node (node (lf 4228112407) (lf 963870382527004726) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 7453250299084138692628) (lf 120410416455883) (lf 120410416455883)) (lf 7986667575) (lf 100062269456395))) (node (node (node (lf 1409392645) (lf 112156897542168) (lf 1409392645) (lf 1409392645)) (node (lf 1515697) (lf 7674512142180183867400) (lf 1515697) (lf 1515697)) (node (lf 14698569875) (lf 8191102050933888303130) (lf 14698569875) (lf 14698569875)) (lf 3211559)) (node (node (lf 1695889) (lf 8053489708) (lf 1695889) (lf 1695889)) (node (lf 11437260579116744491030) (lf 7305766411889671651336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364418591) (lf 7305793449980110340134) (lf 69825364418591) (lf 69825364418591)) (lf 3391835)) (node (node (lf 1237015) (lf 128649974808620) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 909828289194442764) (lf 15235326147) (lf 15235326147)) (lf 876589) (lf 9060532248)) (node (node (lf 35736342732825) (lf 119853479051328) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167996941) (lf 7305793440084505690132) (lf 5167996941) (lf 5167996941)) (lf 140204310257855) (lf 6711476235))) (node (node (node (lf 73735) (lf 112155286667292) (lf 73735) (lf 73735)) (node (lf 3020201997) (lf 5903651732698609958920) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248672278) (lf 7305649331493499338784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424565)) (node (node (lf 3288473609) (lf 116553870213164) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 7231790286609372577804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699579551) (lf 8191237171017337569328) (lf 140202699579551) (lf 140202699579551)) (lf 3359079)) (node (node (lf 18143619768341) (lf 116553870278708) (lf 18143619768341) (lf 18143619768341)) (node (lf 112163408068740) (lf 6125012668180596998164) (lf 112163408068740) (lf 112163408068740)) (lf 17114718415) (lf 3490021387)) (node (node (lf 15033704592) (lf 139646433280072) (lf 15033704592) (lf 15033704592)) (node (lf 6376005711) (lf 7305604289999667413014) (lf 6376005711) (lf 6376005711)) (lf 3178761) (lf 119854821228555)))) (node (node (node (node (lf 548869) (lf 119852807454744) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 1053965465221365856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 53331750395977) (lf 7305658333195195957270) (lf 53331750395977) (lf 53331750395977)) (lf 3162391)) (node (node (lf 352267) (lf 128649974513692) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 6272631650169745866760) (lf 16040452263) (lf 16040452263)) (node (lf 15034138836) (lf 7674728328156437577760) (lf 15034138836) (lf 15034138836)) (lf 3260743)) (node (node (lf 5570207763) (lf 981896874993221676) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956087) (lf 6272586616372495335436) (lf 69823350956087) (lf 69823350956087)) (lf 7181492323) (lf 3506553)) (node (node (lf 1279039888305635348) (lf 123152013983796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453701) (lf 7674584206371291693076) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 9060679724))) (node (node (node (lf 1597575) (lf 112155286732824) (lf 1597575) (lf 1597575)) (node (lf 12416589991) (lf 7453115184498247565320) (lf 12416589991) (lf 12416589991)) (node (lf 6107619411) (lf 8781532967083465801750) (lf 6107619411) (lf 6107619411)) (lf 3391773)) (node (node (lf 253969) (lf 128649974824988) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 828759097586614280) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 7674728330355460833316) (lf 122060489244826) (lf 122060489244826)) (lf 3260753)) (node (node (lf 29139004497941) (lf 117655797940268) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 7453232280287582666764) (lf 175926223028272) (lf 175926223028272)) (lf 61030076604459) (lf 9059926040)) (node (node (lf 10805829783) (lf 981884781170737206) (lf 10805829783) (lf 10805829783)) (node (lf 129207314784459) (lf 7453277320681902964756) (lf 129207314784459) (lf 129207314784459)) (lf 139654554370230) (lf 117656804573248))) (node (node (node (lf 4630683653) (lf 119853479051288) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 5903633718300100444168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531270608053633044) (lf 828759098794573850) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326247)) (node (node (lf 1433735) (lf 918834384642424876) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 7674737322161552801800) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658223678075989245982) (lf 828759099868315690) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244383)) (node (node (lf 47830836387863) (lf 139646433280044) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161633475) (lf 5903633724897170210836) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 2953019403)) (node (node (lf 53330676293661) (lf 8053882944) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082885) (lf 8781532965983954173972) (lf 114912724082885) (lf 114912724082885)) (lf 140204243140798) (lf 139647037456456))) (node (node (node (lf 1122439) (lf 123151745122332) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 7231817306008113594376) (lf 4228259887) (lf 4228259887)) (node (lf 14430134471) (lf 7305658338692754096160) (lf 14430134471) (lf 14430134471)) (lf 3211583)) (node (node (lf 5436219409) (lf 6711410732) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 8191020978444014092300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 909834889216999492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3441003)) (node (node (lf 1261025489527685140) (lf 139646433034292) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 47833655337027) (lf 6051252713483388846100) (lf 47833655337027) (lf 47833655337027)) (lf 1958097) (lf 9060286508)) (node (node (lf 2886000675) (lf 112158239916108) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 6051252714582900473878) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 123154362843232)))) (node (node (node (node (lf 548875) (lf 4295327768) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 1144042956669255786) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502292496) (lf 7453250300183650320406) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293463)) (node (node (lf 1400971) (lf 112156897542172) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 7305649318299359805448) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 7674737335355692335136) (lf 1794139) (lf 1794139)) (lf 3424585)) (node (node (lf 10134659219) (lf 1053954470104891436) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719620923834398) (lf 8781343810401557757964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 6778806309) (lf 3416479)) (node (node (lf 1302559) (lf 139646433263668) (lf 1302559) (lf 1302559)) (node (lf 1477224663142154308) (lf 7231871355800711905300) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8523817079) (lf 9060286516))) (node (node (node (lf 1335443) (lf 6711410712) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 6051198663690790535176) (lf 1368201) (lf 1368201)) (node (lf 14430150867) (lf 828750302701420570) (lf 14430150867) (lf 14430150867)) (lf 3178785)) (node (node (lf 385055) (lf 4832264236) (lf 385055) (lf 385055)) (node (lf 29140480991253) (lf 855785093397463048) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 7305703377987562766374) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 46732801187861) (lf 1053962166686400556) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 7305676342096147333132) (lf 4765294659) (lf 4765294659)) (lf 131407411765419) (lf 4832034827)) (node (node (lf 12819095707) (lf 1053942375477182518) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 882806691967041556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3080313) (lf 8053587979))) (node (node (node (lf 13221568645) (lf 128649974808600) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 6493929528659879837704) (lf 15771984035) (lf 15771984035)) (node (lf 14295802005) (lf 909828290133966874) (lf 14295802005) (lf 14295802005)) (lf 3309867)) (node (node (lf 1695919) (lf 1008906378532012076) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 5682263784414951669772) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162911) (lf 7674737340853250474026) (lf 123710025162911) (lf 123710025162911)) (lf 3375457)) (node (node (lf 84023517546408279848181766) (lf 918834384642424884) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734412161093) (lf 6493929535256949604372) (lf 46734412161093) (lf 46734412161093)) (lf 69826438291503) (lf 117656804573212)) (node (node (lf 87046200935750735069642768) (lf 116554944118856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114362968260804) (lf 8781541973183208931348) (lf 114362968260804) (lf 114362968260804)) (lf 3195139) (lf 116554944118795))) (node (node (node (lf 1122313) (lf 8053424156) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 6051252706886319079432) (lf 7449468971) (lf 7449468971)) (node (lf 14967038103) (lf 7453250305681208459296) (lf 14967038103) (lf 14967038103)) (lf 3350935)) (node (node (lf 14026940557) (lf 139646432968748) (lf 14026940557) (lf 14026940557)) (node (lf 1564827) (lf 6124994649384040972300) (lf 1564827) (lf 1564827)) (node (lf 53332689952801) (lf 936857586492899398) (lf 53332689952801) (lf 53332689952801)) (lf 3309935)) (node (node (lf 10404098780955983101962) (lf 112158239719476) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 56630687899719) (lf 828750302298767380) (lf 56630687899719) (lf 56630687899719)) (lf 15973613744) (lf 116553870049291)) (node (node (lf 11476967587) (lf 1008922871475208276) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 7010483406417541988374) (lf 14027448523) (lf 14027448523)) (lf 3244301) (lf 6845923339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653515894808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 5903588682303826657288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206735) (lf 891813891356016662) (lf 15101206735) (lf 15101206735)) (lf 3522841)) (node (node (lf 80999653353768227677749252) (lf 1053959967663112220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474381430800) (lf 828753600028393480) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558297154224275482) (lf 7305658340891777351716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 10403111059) (lf 1008922871206674476) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 7453205258689818394636) (lf 12819292319) (lf 12819292319)) (lf 61029808365607) (lf 9059926027)) (node (node (lf 6375612447) (lf 1053942375476887606) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 8781397857995132813332) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 139647037456436))) (node (node (node (lf 872488965) (lf 6711476248) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 7010429355525432049672) (lf 12416491657) (lf 12416491657)) (node (lf 14698602707) (lf 6272640667264605274138) (lf 14698602707) (lf 14698602707)) (lf 3326241)) (node (node (lf 1187979) (lf 119852807651372) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 936849886690279432) (lf 1499191) (lf 1499191)) (node (lf 69825498701903) (lf 909828290939273254) (lf 69825498701903) (lf 69825498701903)) (lf 3359063)) (node (node (lf 14228299922) (lf 123152148201516) (lf 14228299922) (lf 14228299922)) (node (lf 6644359235) (lf 7231916387398939181068) (lf 6644359235) (lf 6644359235)) (lf 130857655943338) (lf 119855827861528)) (node (node (lf 14966841503) (lf 6711476288) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 999900282278887444) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563640382) (lf 117656804573256))) (node (node (node (lf 11074183301) (lf 3490021404) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 7453160220494521352200) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 8781587012478017601562) (lf 47834326425623) (lf 47834326425623)) (lf 3260721)) (node (node (lf 2214731789) (lf 100063611633708) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612375) (lf 909828291610361904) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 963857191810515078) (lf 112155286831156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747289283) (lf 7453160227091591118868) (lf 117111747289283) (lf 117111747289283)) (lf 110621361574202983892762670) (lf 128651921014812)) (node (node (lf 123156108132496) (lf 123152013983816) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968211596) (lf 8781587009179482718228) (lf 114362968211596) (lf 114362968211596)) (lf 3350935) (lf 117656804851798))) (node (node (node (lf 79791760533807327459983364) (lf 119852807651356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 828750301493461000) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 7674638256163890004000) (lf 122609976631495) (lf 122609976631495)) (lf 3522881)) (node (node (lf 11879587985) (lf 119852807815212) (lf 11879587985) (lf 11879587985)) (node (lf 12819259563) (lf 7231799293808627335180) (lf 12819259563) (lf 12819259563)) (node (lf 193520556703776) (lf 999913478834339920) (lf 193520556703776) (lf 193520556703776)) (lf 3391859)) (node (node (lf 14698143899) (lf 981902372551442484) (lf 14698143899) (lf 14698143899)) (node (lf 98531217821732469624815622) (lf 7674566191972782178324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811091) (lf 123151745122315)) (node (node (lf 12013887651) (lf 1053959967663226966) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 8191075027137100775446) (lf 13893198023) (lf 13893198023)) (lf 3162383) (lf 139646433263627))))) (node (node (node (node (node (lf 90117) (lf 2953019416) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 119854821310554) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 7674584207470803320854) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 1138699) (lf 4832362524) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 7674566185375712411656) (lf 12819226795) (lf 12819226795)) (node (lf 15101255893) (lf 999900283084193824) (lf 15101255893) (lf 15101255893)) (lf 3162439)) (node (node (lf 1543675923) (lf 139646433034284) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 8781325796003048243212) (lf 1564735) (lf 1564735)) (lf 123709957996704) (lf 3424633)) (node (node (lf 15944730714125) (lf 119853613269044) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661100425350) (lf 6493992585651732906004) (lf 117661100425350) (lf 117661100425350)) (lf 2023635) (lf 128649974349831))) (node (node (node (lf 1597573) (lf 8053424152) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 828739306377019400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 8191210135125922136086) (lf 1728595) (lf 1728595)) (lf 3293467)) (node (node (lf 79174300680324) (lf 128649974808604) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187619) (lf 828755799051681800) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 891813892295540772) (lf 122610245066907) (lf 122610245066907)) (lf 3178833)) (node (node (lf 7748434236364146507923) (lf 1008923970718318636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 8781388846397831544844) (lf 140200551833759) (lf 140200551833759)) (lf 13208400242012121219110) (lf 123154362793995)) (node (node (lf 6375596055) (lf 963870382661222454) (lf 6375596055) (lf 6375596055)) (node (lf 129206509478091) (lf 828759098391920660) (lf 129206509478091) (lf 129206509478091)) (lf 17114783959) (lf 100064887078966))) (node (node (node (lf 2483134469) (lf 981901273039798296) (lf 2483134469) (lf 2483134469)) (node (lf 1450121) (lf 8191020976244990836744) (lf 1450121) (lf 1450121)) (node (lf 1744981) (lf 6494019610548032061466) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 1302667) (lf 139646432870444) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 7305793433487435923464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 7674728331454972461094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440987)) (node (node (lf 30238247673875) (lf 8053882924) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624729795) (lf 936849886958714892) (lf 13624729795) (lf 13624729795)) (lf 827469) (lf 9060679704)) (node (node (lf 53328528777241) (lf 1144034160575987776) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436448837) (lf 7453367392674450538516) (lf 5436448837) (lf 5436448837)) (lf 140203773386943) (lf 9060532296))) (node (node (node (lf 188423) (lf 116553870049308) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 6125012661583527231496) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 7674584212968361459744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522869)) (node (node (lf 5435957257) (lf 117653516058668) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7305577262904345001996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371954918371161194702) (lf 7674737344151785357360) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408231)) (node (node (lf 13745439023113) (lf 119852807815220) (lf 13745439023113) (lf 13745439023113)) (node (lf 116561454579844) (lf 7305604288900155785236) (lf 116561454579844) (lf 116561454579844)) (lf 17114718383) (lf 9060220972)) (node (node (lf 1335331) (lf 954875277900152908) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 7453178242589612261398) (lf 7449747535) (lf 7449747535)) (lf 3211529) (lf 1144034161180262490)))) (node (node (node (node (lf 548871) (lf 6711115800) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 8053899364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750363153) (lf 7674593214670058078230) (lf 53331750363153) (lf 53331750363153)) (lf 3211543)) (node (node (lf 614411) (lf 116553870278684) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 6493992579054663139336) (lf 16040583343) (lf 16040583343)) (node (lf 1753300) (lf 8191237162221244547104) (lf 1753300) (lf 1753300)) (lf 3293511)) (node (node (lf 1812127763) (lf 1008918473160097836) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 828747003226963980) (lf 69823350956079) (lf 69823350956079)) (lf 15772442819) (lf 3539321)) (node (node (lf 1279039888305635340) (lf 6845923380) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 40136939708425) (lf 6272640663966070390804) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 8053424139))) (node (node (node (lf 1204363) (lf 119852807651352) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 5534689829625983565832) (lf 1450151) (lf 1450151)) (node (lf 5839151171) (lf 7674737329858134196246) (lf 5839151171) (lf 5839151171)) (lf 3440925)) (node (node (lf 647185) (lf 1144042956669141020) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7231916385199915925512) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 7674737337554715590692) (lf 122060489179290) (lf 122060489179290)) (lf 3293521)) (node (node (lf 46731190542357) (lf 1144031961552699436) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028256) (lf 6494019602851450667020) (lf 175926223028256) (lf 175926223028256)) (lf 13355938164155175485482) (lf 9060057112)) (node (node (lf 12819112095) (lf 1008906378800791606) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 7674638249566820237332) (lf 129207314768067) (lf 129207314768067)) (lf 25233924214) (lf 123154362794048))) (node (node (node (lf 9463472261) (lf 1144034160575987736) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 6051207670890045292552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 186922681532436) (lf 7305703371390492999706) (lf 186922681532436) (lf 186922681532436)) (lf 3162411)) (node (node (lf 1695879) (lf 954863182198259756) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 8191246156226359771144) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 882806693443436586) (lf 123710025195735) (lf 123710025195735)) (lf 3277151)) (node (node (lf 47832447000599) (lf 128650914381868) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 6051207677487115059220) (lf 15235375299) (lf 15235375299)) (lf 69826438324327) (lf 100064618266652)) (node (node (lf 35736342700049) (lf 139646433263680) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912724082829) (lf 7453376399873705295892) (lf 114912724082829) (lf 114912724082829)) (lf 140203706269886) (lf 112156897542155))) (node (node (node (lf 1237127) (lf 6711246876) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 7305604282303086018568) (lf 7449485359) (lf 7449485359)) (node (lf 14430134423) (lf 7674593220167616217120) (lf 14430134423) (lf 14430134423)) (lf 3244351)) (node (node (lf 9731940489) (lf 6845628460) (lf 9731940489) (lf 9731940489)) (node (lf 1515702) (lf 8781316788803793485836) (lf 1515702) (lf 1515702)) (node (lf 9371954918370892693662) (lf 936856486981271620) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162479)) (node (node (lf 1261025489527685128) (lf 981896874993221684) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 56629748359235) (lf 6125039689778361270292) (lf 56629748359235) (lf 56629748359235)) (lf 1958065) (lf 112155286667271)) (node (node (lf 3422871587) (lf 1144026463994675276) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 6125039690877872898070) (lf 6375989319) (lf 6375989319)) (lf 3326217) (lf 123154362990688)))) (node (node (node (node (lf 286739) (lf 4832198680) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 5460866824533992112136) (lf 56628540137507) (lf 56628540137507)) (node (lf 12396644407632502259728) (lf 7231916392896497319958) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326231)) (node (node (lf 1663115) (lf 981901273039798300) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 7674584199774221926408) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909840411) (lf 8191246169420499304480) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 10403094675) (lf 112158239719468) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 6272613637970259607564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6778560549) (lf 3359103)) (node (node (lf 2214846491) (lf 128649974825012) (lf 2214846491) (lf 2214846491)) (node (lf 1477220814650114056) (lf 7305658332095684329492) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121147495) (lf 112159514787892))) (node (node (node (lf 1597587) (lf 116553870278680) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 6124985639985762959368) (lf 12416589989) (lf 12416589989)) (node (lf 14698586323) (lf 7305631313796454940698) (lf 14698586323) (lf 14698586323)) (lf 3211553)) (node (node (lf 647199) (lf 112155286732844) (lf 647199) (lf 647199)) (node (lf 169328347856932) (lf 882806691161735176) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034767) (lf 855785095410728998) (lf 53332690034767) (lf 53332690034767)) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 119854821228588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 7453250294686092181516) (lf 5033730115) (lf 5033730115)) (lf 129207851638955) (lf 112159246352408)) (node (node (lf 14966579355) (lf 100063612010550) (lf 14966579355) (lf 14966579355)) (node (lf 8634058123378647646346) (lf 891813891221798932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2089087) (lf 139647037456448))) (node (node (node (lf 10000375941) (lf 8053882904) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 828744803935240200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112082825364) (lf 7674737332057157451802) (lf 117112082825364) (lf 117112082825364)) (lf 3178801)) (node (node (lf 7600842271574581133446) (lf 100062269456428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 5903624713299868942348) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 7674755355251759988778) (lf 140202833862863) (lf 140202833862863)) (lf 3408225)) (node (node (lf 84023517546408279781031942) (lf 100062269456436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 828744804740546580) (lf 55530505183301) (lf 55530505183301)) (lf 13503516619794991923246) (lf 123154362794012)) (node (node (lf 87046201075363972919820304) (lf 1144030862041055304) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 936861435992506508) (lf 7674755343157132083220) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227907) (lf 116556286296075))) (node (node (node (lf 40133852209157) (lf 139646432804892) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 6125039683181291503624) (lf 4228243495) (lf 4228243495)) (node (lf 16577650887) (lf 828759099197227040) (lf 16577650887) (lf 16577650887)) (lf 3408193)) (node (node (lf 10805715081) (lf 112155286896684) (lf 10805715081) (lf 10805715081)) (node (lf 1466539) (lf 6272568601973985820684) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 999907981276201030) (lf 193520556818512) (lf 193520556818512)) (lf 3342703)) (node (node (lf 85232590831888008332066826) (lf 1144026463994478644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687883331) (lf 7231844334202947633172) (lf 56630687883331) (lf 56630687883331)) (lf 974947) (lf 117656804573228)) (node (node (lf 12013838499) (lf 1053958868151599188) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 7231844335302459260950) (lf 14027448519) (lf 14027448519)) (lf 3260685) (lf 128649974808587)))) (node (node (node (node (lf 1106053) (lf 119852807585816) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 6051162634893771505672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15101206733) (lf 936849887629803542) (lf 15101206733) (lf 15101206733)) (lf 3162395)) (node (node (lf 81000833945388945089052676) (lf 119853479051292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450159) (lf 7231871349203642138632) (lf 1450159) (lf 1450159)) (node (lf 1558297154224209946) (lf 828755800930730020) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 12013723795) (lf 116554944118828) (lf 12013723795) (lf 12013723795)) (node (lf 17114325175) (lf 7674566187574735667212) (lf 17114325175) (lf 17114325175)) (lf 56631493189671) (lf 100064618266635)) (node (node (lf 2080595991) (lf 918834386253217846) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 6494019607249497178132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631) (lf 100064618414134))) (node (node (node (lf 1409359877) (lf 139646433034264) (lf 1409359877) (lf 1409359877)) (node (lf 1515685) (lf 7231790284410349322248) (lf 1515685) (lf 1515685)) (node (lf 14430134467) (lf 828753601236353050) (lf 14430134467) (lf 14430134467)) (lf 3195173)) (node (node (lf 1187975) (lf 123151745187884) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 999900281473581064) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701855) (lf 936849888703545382) (lf 69825498701855) (lf 69825498701855)) (lf 3424599)) (node (node (lf 116558232961156) (lf 1053965465221333036) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277955) (lf 7305703363693911605260) (lf 13356277955) (lf 13356277955)) (lf 129207784521898) (lf 119852807421963)) (node (node (lf 1318945) (lf 112156897542208) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1071957876316946452) (lf 44535388921869) (lf 44535388921869)) (lf 1720444884563509310) (lf 123154362794056))) (node (node (node (lf 13221666949) (lf 100059182366748) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 7674521149379438624776) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 8781650062872800903194) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 3288473613) (lf 1144014369366392876) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 6493920523659648335884) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099679) (lf 936849889374634032) (lf 122610245099679) (lf 122610245099679)) (lf 3539297)) (node (node (lf 963870385950048390) (lf 119852807749684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747289221) (lf 7674521155976508391444) (lf 117111747289221) (lf 117111747289221)) (lf 17114718443) (lf 9060679708)) (node (node (lf 15033704606) (lf 6845923400) (lf 15033704606) (lf 15033704606)) (node (lf 1695823) (lf 5903651740395191353366) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 117655797940235))) (node (node (node (lf 9740205138888510980100) (lf 6711312412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 7010483398720960593928) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 882806692772347936) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 14027071633) (lf 123151745351724) (lf 14027071633) (lf 14027071633)) (node (lf 12819259547) (lf 7305586270103599759372) (lf 12819259547) (lf 12819259547)) (node (lf 15101321425) (lf 1071971072872398928) (lf 15101321425) (lf 15101321425)) (lf 3506547)) (node (node (lf 14698111123) (lf 117654455762996) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848774) (lf 8191075026037589147668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811059) (lf 6711246855)) (node (node (lf 15235113123) (lf 1008926170010091610) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 6125057705276382412822) (lf 14966972619) (lf 14966972619)) (lf 3211535) (lf 9060679782))))) (node (node (node (node (node (lf 155653) (lf 4832067608) (lf 155653) (lf 155653)) (node (lf 55528357404677) (lf 1144034160576086106) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 828753600967917590) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 106507) (lf 117653516058652) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8191075019440519381000) (lf 16040452267) (lf 16040452267)) (node (lf 15034138836) (lf 7305766425083811184672) (lf 15034138836) (lf 15034138836)) (lf 3211591)) (node (node (lf 1812111379) (lf 954875276826345516) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 6051225687487578062860) (lf 35738356211759) (lf 35738356211759)) (lf 1859683) (lf 3449251)) (node (node (lf 18143888187405) (lf 119854821228596) (lf 18143888187405) (lf 18143888187405)) (node (lf 117661570228358) (lf 7231862348601457147924) (lf 117661570228358) (lf 117661570228358)) (lf 2023603) (lf 128649974349835))) (node (node (node (lf 1204359) (lf 139646432804888) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 7010393326728413020168) (lf 12416508069) (lf 12416508069)) (node (lf 5839167571) (lf 7305793441184017317910) (lf 5839167571) (lf 5839167571)) (lf 3326235)) (node (node (lf 918813498284261508) (lf 8053882908) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 7453250292487068925960) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 936849888569327652) (lf 122610245001371) (lf 122610245001371)) (lf 3211601)) (node (node (lf 1220629) (lf 117654455762988) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 828753600296828940) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13208400238163494748198) (lf 139647037456395)) (node (node (lf 6375858207) (lf 963870383869182006) (lf 6375858207) (lf 6375858207)) (node (lf 120410282221763) (lf 7231916391796985692180) (lf 120410282221763) (lf 120410282221763)) (lf 17114783927) (lf 9060286528))) (node (node (node (lf 4630618117) (lf 116554944118808) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 8781316786604770230280) (lf 1515657) (lf 1515657)) (node (lf 186922681647172) (lf 828755800259641370) (lf 186922681647172) (lf 186922681647172)) (lf 3260711)) (node (node (lf 1695883) (lf 100059853537324) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 8191237149027105013768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658228184424664121374) (lf 8191237165519779430438) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539291)) (node (node (lf 47830433718291) (lf 139646433263660) (lf 47830433718291) (lf 47830433718291)) (node (lf 14161600707) (lf 7305766414088694906892) (lf 14161600707) (lf 14161600707)) (lf 827437) (lf 8053260299)) (node (node (lf 35736342732817) (lf 123152013983808) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388872717) (lf 7674728321559367811092) (lf 44535388872717) (lf 44535388872717)) (lf 140204243271902) (lf 128651921014856))) (node (node (node (lf 319495) (lf 117653515894812) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 6272586614173472079880) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248573974) (lf 828753601639006240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359031)) (node (node (lf 3288604689) (lf 119852807749676) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 7453151215494289850380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265145767599913156766) (lf 909831590682116158) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457383)) (node (node (lf 18143619768329) (lf 6711476276) (lf 18143619768329) (lf 18143619768329)) (node (lf 116561924366468) (lf 7453178241490100633620) (lf 116561924366468) (lf 116561924366468)) (lf 140203773485231) (lf 4295327755)) (node (node (lf 2617548835) (lf 963882478497087564) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 8191048005539336503318) (lf 5302214727) (lf 5302214727)) (lf 3227913) (lf 123152013983751)))) (node (node (node (node (lf 155659) (lf 128649974218776) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 128650914381924) (lf 11074289796) (lf 11074289796)) (node (lf 101553310987325458780586000) (lf 6494019608349008805910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 1155211) (lf 6711476252) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 828752500516749320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1835222) (lf 8781532972581023940640) (lf 1835222) (lf 1835222)) (lf 3342663)) (node (node (lf 3422740499) (lf 112156897542188) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956063) (lf 7305604284502109274124) (lf 69823350956063) (lf 69823350956063)) (lf 15772442787) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 128649974808628) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 6494001592850987663380) (lf 44535120453641) (lf 44535120453641)) (lf 135255098540210) (lf 9329115180))) (node (node (node (lf 1335435) (lf 6711312408) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 5682263782215928414216) (lf 12416508041) (lf 12416508041)) (node (lf 5839151123) (lf 6125039693076896153626) (lf 5839151123) (lf 5839151123)) (lf 3490077)) (node (node (lf 253963) (lf 100059182432300) (lf 253963) (lf 253963)) (node (lf 1466531) (lf 7305703361494888349704) (lf 1466531) (lf 1466531)) (node (lf 120410617757850) (lf 828755801064947750) (lf 120410617757850) (lf 120410617757850)) (lf 3342673)) (node (node (lf 46732801155093) (lf 1008926169741606956) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926222913568) (lf 828755799320117260) (lf 175926222913568) (lf 175926222913568)) (lf 131407411962059) (lf 9060220952)) (node (node (lf 14966595743) (lf 1008906380142968886) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 8781442893991406600212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25233924214) (lf 6711410699))) (node (node (node (lf 10000343173) (lf 123152013983768) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 6124994647185017716744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916741) (lf 7453277323980437848090) (lf 14295916741) (lf 14295916741)) (lf 3195179)) (node (node (lf 1433759) (lf 963870381587218476) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 8781541966586139164680) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 7674728333653995716650) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 1144042956669141036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 6124994653782087483412) (lf 1613893) (lf 1613893)) (lf 61030076833839) (lf 9060220956)) (node (node (lf 53330676293657) (lf 1144042956669141056) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 7674737328758622568468) (lf 112713566560397) (lf 112713566560397)) (lf 3162371) (lf 112158239719435))) (node (node (node (lf 1368199) (lf 6845464604) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 7453178234893030866952) (lf 3154468903) (lf 3154468903)) (node (lf 14967038151) (lf 8191102054232423186464) (lf 14967038151) (lf 14967038151)) (lf 3309887)) (node (node (lf 10805715085) (lf 128649974513708) (lf 10805715085) (lf 10805715085)) (node (lf 1564851) (lf 5903633720499123699724) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 1071964475802632260) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260783)) (node (node (lf 1261025489527668744) (lf 1008918473160097844) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 47834058006599) (lf 6272613642368306118676) (lf 47834058006599) (lf 47834058006599)) (lf 16040730801) (lf 112155286667275)) (node (node (lf 6644097059) (lf 981901273710936148) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 6493974572352735019030) (lf 7449731143) (lf 7449731143)) (lf 3178765) (lf 123153356161035)))) (node (node (node (node (lf 548883) (lf 112155286667288) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 5534653800828964536328) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573325) (lf 7674638250666331865110) (lf 123709085573325) (lf 123709085573325)) (lf 3408153)) (node (node (lf 1155085) (lf 116554944118812) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 6272640657369000624136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 7674755349754201849888) (lf 50033349713947) (lf 50033349713947)) (lf 3490121)) (node (node (lf 12013707411) (lf 1144026463994478636) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070564040734) (lf 828750301761896460) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1603336999258325028) (lf 3383707)) (node (node (lf 2214846487) (lf 128650914381876) (lf 2214846487) (lf 2214846487)) (node (lf 1477224663142154248) (lf 7453232284685629177876) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 8121147479) (lf 117656804573236))) (node (node (node (lf 1597603) (lf 119852807815192) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 6493920521460625080328) (lf 11879620745) (lf 11879620745)) (node (lf 14295916739) (lf 7453205266386399789082) (lf 14295916739) (lf 14295916739)) (lf 3244321)) (node (node (lf 647215) (lf 116553870114860) (lf 647215) (lf 647215)) (node (lf 169328347856916) (lf 891813890416492552) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701915) (lf 882806693175001126) (lf 69825498701915) (lf 69825498701915)) (lf 3490133)) (node (node (lf 10000416900) (lf 1144034160575987756) (lf 10000416900) (lf 10000416900)) (node (lf 5033746499) (lf 7674611223571009454092) (lf 5033746499) (lf 5033746499)) (lf 130857656139978) (lf 116557292929048)) (node (node (lf 12819095703) (lf 1144014369366769718) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 909828289731313684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826438225983) (lf 116557292929096))) (node (node (node (lf 11074117765) (lf 139646433263640) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7231799291609604079624) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 8191246166121964421146) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 1187857) (lf 100062403674156) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 6051198665889813790732) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862815) (lf 882806693846089776) (lf 140202833862815) (lf 140202833862815)) (lf 3440993)) (node (node (lf 118209782145171) (lf 100063611633716) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 7231799298206673846292) (lf 55531042054213) (lf 55531042054213)) (lf 13503584176538449985582) (lf 9060515868)) (node (node (lf 87046201075363972919787536) (lf 117654455763016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114362968260748) (lf 8781559987581718446100) (lf 114362968260748) (lf 114362968260748)) (lf 3260675) (lf 981902375571374166))) (node (node (node (lf 40133852274697) (lf 4832264220) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468967) (lf 6272613635771236352008) (lf 7449468967) (lf 7449468967)) (node (lf 14430036119) (lf 7231916398394055458848) (lf 14430036119) (lf 14430036119)) (lf 3440961)) (node (node (lf 11879456905) (lf 116553870278700) (lf 11879456905) (lf 11879456905)) (node (lf 1466523) (lf 6493929530858903093260) (lf 1466523) (lf 1466523)) (node (lf 193520556818464) (lf 1071965575314260038) (lf 193520556818464) (lf 193520556818464)) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 981901273039798324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98530627489893313900199942) (lf 7305631310497920057364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974931) (lf 119852807585799)) (node (node (lf 15235063971) (lf 1144030862041186388) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 7305631311597431685142) (lf 14966989007) (lf 14966989007)) (lf 3293453) (lf 9060679780)))) (node (node (node (node (lf 1138821) (lf 123151745122328) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 6124949611188743929864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432081) (lf 999900282413105174) (lf 14027432081) (lf 14027432081)) (lf 3195163)) (node (node (lf 81000834017446539126980612) (lf 1144034160575987740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450129) (lf 7305658325498614562824) (lf 1450129) (lf 1450129)) (node (lf 1558295504352788506) (lf 7453250307880231714852) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260747)) (node (node (lf 14161207443) (lf 1053958868151468076) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 6272631652368769122316) (lf 17114325167) (lf 17114325167)) (lf 61029808136231) (lf 9060286475)) (node (node (lf 4228112411) (lf 918834387595395126) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 828755799856988180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798679) (lf 963870384875814966))) (node (node (node (lf 2483101701) (lf 954875276826345496) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 7305577260705321746440) (lf 1351817) (lf 1351817)) (node (lf 14430134419) (lf 7231871359099246788634) (lf 14430134419) (lf 14430134419)) (lf 3227941)) (node (node (lf 1302673) (lf 6711312428) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1071957875511640072) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 999900283486847014) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 116558232961156) (lf 123153356161068) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 882806691430170636) (lf 13624713411) (lf 13624713411)) (lf 876645) (lf 123154362794008)) (node (node (lf 35736342749213) (lf 1008922871206674496) (lf 35736342749213) (lf 35736342749213)) (node (lf 5167996997) (lf 7305766418486741418004) (lf 5167996997) (lf 5167996997)) (lf 140204310388959) (lf 6711476231))) (node (node (node (lf 13221798021) (lf 4295327772) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 8191029983444245594120) (lf 3288703013) (lf 3288703013)) (node (lf 65426780905495) (lf 828752502127362080) (lf 65426780905495) (lf 65426780905495)) (lf 3375413)) (node (node (lf 5435957261) (lf 4832362540) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 828743704692031500) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 7305793455477668479024) (lf 140202699612319) (lf 140202699612319)) (lf 3375461)) (node (node (lf 963870386419851398) (lf 6711410740) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 116561924366530) (lf 8191029990041315360788) (lf 116561924366530) (lf 116561924366530)) (lf 16040943823) (lf 8053293067)) (node (node (lf 123156108132496) (lf 8053882952) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436465227) (lf 6125012669280108625942) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 1144031962157006934))) (node (node (node (lf 9740205143286557491204) (lf 100059853537308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 7231844327605877866504) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068439) (lf 891813892027105312) (lf 135804653068439) (lf 135804653068439)) (lf 3195205)) (node (node (lf 14027202705) (lf 6711476268) (lf 14027202705) (lf 14027202705)) (node (lf 12819194011) (lf 7453160222693544607756) (lf 12819194011) (lf 12819194011)) (node (lf 15101321377) (lf 7674737351848366751806) (lf 15101321377) (lf 15101321377)) (lf 3252619)) (node (node (lf 981871590588432522) (lf 1053959967663112244) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 8781370836397368541204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 679987) (lf 9060515884)) (node (node (lf 8338730055520019054755) (lf 1008926170144309338) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 6272631657866327261206) (lf 16040714443) (lf 16040714443)) (lf 3244303) (lf 139647037456486))))) (node (node (node (node (node (lf 286725) (lf 116553869918232) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1144034160576233562) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750412361) (lf 7231871356900223533078) (lf 53331750412361) (lf 53331750412361)) (lf 3227925)) (node (node (lf 221195) (lf 6711410716) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 6125057697579801018376) (lf 12819226791) (lf 12819226791)) (node (lf 15034138836) (lf 7305793446681575456800) (lf 15034138836) (lf 15034138836)) (lf 3227975)) (node (node (lf 3422724115) (lf 963882476215304236) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211743) (lf 6125012663782550487052) (lf 35738356211743) (lf 35738356211743)) (lf 6913040483) (lf 3473785)) (node (node (lf 10477894764999764770828) (lf 1144034160575987764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 963883583311200390) (lf 7305649324896429572116) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859795) (lf 8053424135))) (node (node (node (lf 1335431) (lf 4832264216) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 7305541231908302716936) (lf 1368229) (lf 1368229)) (node (lf 6107603027) (lf 7674728322658879438870) (lf 6107603027) (lf 6107603027)) (lf 3375389)) (node (node (lf 112159850864778) (lf 139646433263644) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499315) (lf 7674611221371986198536) (lf 1499315) (lf 1499315)) (node (lf 122060489244874) (lf 7305793448880598712356) (lf 122060489244874) (lf 122060489244874)) (lf 3244369)) (node (node (lf 29139004465171) (lf 1053959967663112236) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356162593) (lf 7305658327697637818380) (lf 35738356162593) (lf 35738356162593)) (lf 1925227) (lf 1879244807)) (node (node (lf 10805829787) (lf 981884781036519478) (lf 10805829787) (lf 10805829787)) (node (lf 129206375243971) (lf 7305703368091958116372) (lf 129206375243971) (lf 129206375243971)) (lf 16577650871) (lf 4832362507))) (node (node (node (lf 2483200005) (lf 117654455762968) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 5682272789415183171592) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 186922681647124) (lf 7453250302382673575962) (lf 186922681647124) (lf 186922681647124)) (lf 3309863)) (node (node (lf 1302663) (lf 100060390408236) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503480342) (lf 8781532959386884407304) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658228184424395685918) (lf 7674737338654227218470) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162463)) (node (node (lf 30238650343447) (lf 8053899308) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235342531) (lf 7674737324360576057356) (lf 15235342531) (lf 15235342531)) (lf 630829) (lf 139647037456408)) (node (node (lf 53328528777233) (lf 128649974808640) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436448781) (lf 8191237155624174780436) (lf 5436448781) (lf 5436448781)) (lf 140204243271870) (lf 9060679752))) (node (node (node (lf 581639) (lf 119852807585820) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 828747002958528520) (lf 3288719399) (lf 3288719399)) (node (lf 14967038163) (lf 7231871362397781671968) (lf 14967038163) (lf 14967038163)) (lf 3162431)) (node (node (lf 5436088337) (lf 123151745286188) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 7674512144379207122956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9371954918371161194654) (lf 891820490707484740) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3391851)) (node (node (lf 18143619751945) (lf 128649974579252) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 8191048004439824875540) (lf 1630279) (lf 1630279)) (lf 1144045712696787118) (lf 4832198663)) (node (node (lf 2885984291) (lf 1053954470105088076) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 8781343815899115896854) (lf 6375989323) (lf 6375989323)) (lf 3260681) (lf 123154362826848)))) (node (node (node (node (lf 286731) (lf 3490021400) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1144042956669141092) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 7231889371298733047830) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079)) (node (node (lf 1269899) (lf 128649974579228) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7231862342004387381256) (lf 1450033) (lf 1450033)) (node (lf 1835220) (lf 7453376406470775062560) (lf 1835220) (lf 1835220)) (lf 3408201)) (node (node (lf 5570224147) (lf 112157031759916) (lf 5570224147) (lf 5570224147)) (node (lf 11732417495893667069982) (lf 7453178237092054122508) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 128658095751330) (lf 3219847)) (node (node (lf 1279039888305586188) (lf 8053882932) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120437257) (lf 828753600833699860) (lf 44535120437257) (lf 44535120437257)) (lf 2023543) (lf 9060220980))) (node (node (node (lf 1597579) (lf 100062269456408) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 5903624711100845686792) (lf 1515687) (lf 1515687)) (node (lf 6107586627) (lf 6272613645666841002010) (lf 6107586627) (lf 6107586627)) (lf 3522845)) (node (node (lf 385035) (lf 4295393324) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 7674638242969750470664) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 828759099599880230) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 29139004465157) (lf 119853479051308) (lf 29139004465157) (lf 29139004465157)) (node (lf 1597507) (lf 7010528436916257636364) (lf 1597507) (lf 1597507)) (lf 131407411962027) (lf 9060286488)) (node (node (lf 10671579287) (lf 100062404050998) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 855785094202769428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 25233924214) (lf 9060679744))) (node (node (node (lf 11074084997) (lf 6845923352) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 6272568599774962565128) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 855785094605422618) (lf 14295916693) (lf 14295916693)) (lf 3244331)) (node (node (lf 1695903) (lf 981884780365135916) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 5534689831825006821388) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202833862871) (lf 7453376411968333201450) (lf 140202833862871) (lf 140202833862871)) (lf 3342687)) (node (node (lf 84023517438318590189256710) (lf 139646433427500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734143692867) (lf 6272568606372032331796) (lf 46734143692867) (lf 46734143692867)) (lf 69826438291535) (lf 9060286492)) (node (node (lf 87045020344130017658339344) (lf 112156897542216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912724033677) (lf 8191246162823429537812) (lf 114912724033677) (lf 114912724033677)) (lf 3187075) (lf 1008922873824018516))) (node (node (node (lf 1630343) (lf 128649974349852) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 8781343808202534502408) (lf 4228243499) (lf 4228243499)) (node (lf 16577716439) (lf 7305676353091263610912) (lf 16577716439) (lf 16577716439)) (lf 3326271)) (node (node (lf 11879456909) (lf 8053588012) (lf 11879456909) (lf 11879456909)) (node (lf 1564843) (lf 6051207673089068548108) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 909835988728627270) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 1269787) (lf 112156897542196) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 6493974571253223391252) (lf 56630151028807) (lf 56630151028807)) (lf 1712305) (lf 116557292929068)) (node (node (lf 11208532131) (lf 981901275053113428) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 828750302432985110) (lf 7449862223) (lf 7449862223)) (lf 3195149) (lf 1144037459715145824)))) (node (node (node (node (lf 548899) (lf 116553870049304) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 5682227753418909384712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448525) (lf 882806692101259286) (lf 14027448525) (lf 14027448525)) (lf 3490073)) (node (node (lf 42334217805837) (lf 1053958868151468060) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 6494001586253917896712) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558297154224275530) (lf 828753601907441700) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 14161191059) (lf 981901273039798316) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 7305631306099873546252) (lf 12819292335) (lf 12819292335)) (lf 61029808365639) (lf 9059893259)) (node (node (lf 4228128799) (lf 100062269538358) (lf 4228128799) (lf 4228128799)) (node (lf 1477224663142137864) (lf 7674593213570546450452) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8121147447) (lf 6711312395))) (node (node (node (lf 7158066364012550996100) (lf 123151745351704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450149) (lf 828743704423596040) (lf 1450149) (lf 1450149)) (node (lf 14295916691) (lf 7453223280784909303834) (lf 14295916691) (lf 14295916691)) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 117653515960364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 909828288926007304) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 891813892429758502) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 116558232961156) (lf 123152013983788) (lf 116558232961156) (lf 116558232961156)) (node (lf 5570617411) (lf 828759097855049740) (lf 5570617411) (lf 5570617411)) (lf 130857656139946) (lf 117656804573208)) (node (node (lf 14966579351) (lf 117653516124224) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 936849887495585812) (lf 1679437) (lf 1679437)) (lf 1720444884563640414) (lf 117653516124167))) (node (node (node (lf 13221601413) (lf 1144042956669141016) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7305586267904576503816) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 8781541976481743814682) (lf 52232641470487) (lf 52232641470487)) (lf 3244337)) (node (node (lf 1140957193) (lf 1053942375476805676) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 6124985642184786214924) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 891813893100847152) (lf 122610245099727) (lf 122610245099727)) (lf 3490145)) (node (node (lf 819742003734659206) (lf 4832362548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926090784102505085681668) (lf 7305586274501646270484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13503584176538181550126) (lf 9060532252)) (node (node (lf 10805821584) (lf 119853479051336) (lf 10805821584) (lf 10805821584)) (node (lf 112713499443340) (lf 8191291198819703324692) (lf 112713499443340) (lf 112713499443340)) (lf 3318163) (lf 1008923973335646294))) (node (node (node (lf 9739988966106397196292) (lf 112155286732828) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 6493974564656153624584) (lf 7449600047) (lf 7449600047)) (node (lf 16577650839) (lf 7305703374689027883040) (lf 16577650839) (lf 16577650839)) (lf 3506497)) (node (node (lf 14026940553) (lf 117653516124204) (lf 14026940553) (lf 14026940553)) (node (lf 1400987) (lf 828744804203675660) (lf 1400987) (lf 1400987)) (node (lf 1585320401457250336) (lf 936859785516154954) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091)) (node (node (lf 10671579283) (lf 116554944118836) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 7453205263087864905748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 119852807585803)) (node (node (lf 11476983971) (lf 981902373356781654) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 7674566193072293806102) (lf 16040730831) (lf 16040730831)) (lf 3326221) (lf 8053882891)))) (node (node (node (node (lf 1204357) (lf 6711246872) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 6272523563778688778248) (lf 12282290339) (lf 12282290339)) (node (lf 15101206673) (lf 7231979443291280621590) (lf 15101206673) (lf 15101206673)) (lf 3244315)) (node (node (lf 81000834017453136398098442) (lf 123152013983772) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 7674593206973476683784) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 828759099465662500) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293515)) (node (node (lf 12013756563) (lf 116556286296108) (lf 12013756563) (lf 12013756563)) (node (lf 17114325151) (lf 7010501415318493364236) (lf 17114325151) (lf 17114325151)) (lf 65427854647335) (lf 112159246352395)) (node (node (lf 6375596059) (lf 954863183272247350) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 7231889370199221420052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798647) (lf 1008906381149601846))) (node (node (node (lf 4630585349) (lf 963882476215304216) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 7453151213295266594824) (lf 12416589961) (lf 12416589961)) (node (lf 14698569923) (lf 7674593216869081333786) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 1433745) (lf 128649974415404) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 7231979435594699227144) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364418639) (lf 1071957877524906022) (lf 69825364418639) (lf 69825364418639)) (lf 3359067)) (node (node (lf 14228299908) (lf 6845923372) (lf 14228299908) (lf 14228299908)) (node (lf 14161584323) (lf 891813890684928012) (lf 14161584323) (lf 14161584323)) (lf 876621) (lf 9060515864)) (node (node (lf 53330676293663) (lf 116554944118848) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336231399437) (lf 7674701299961603538964) (lf 42336231399437) (lf 42336231399437)) (lf 140204310388927) (lf 9060515912))) (node (node (node (lf 1105927) (lf 4832198684) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 8781325793804024987656) (lf 3288702989) (lf 3288702989)) (node (lf 12618104422856248672326) (lf 7231862355198526914592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391797)) (node (node (lf 2214731785) (lf 112155286831148) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 7010429357724455305228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699579599) (lf 7674728336952530599984) (lf 140202699579599) (lf 140202699579599)) (lf 3391845)) (node (node (lf 7896026205551422750854) (lf 112155286896692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 954875284410613892) (lf 8781325800401094754324) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040943791) (lf 139647037456412)) (node (node (lf 123156108132496) (lf 139646433263688) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436465223) (lf 6272586621870053474326) (lf 5436465223) (lf 5436465223)) (lf 3383707) (lf 119853479051275))) (node (node (node (lf 9740205143287027277830) (lf 100062269456412) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 7305631303900850290696) (lf 16040468655) (lf 16040468655)) (node (lf 135804116066455) (lf 909828290536620064) (lf 135804116066455) (lf 135804116066455)) (lf 3227973)) (node (node (lf 7674638256168252833928) (lf 128649974579244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12013887643) (lf 7674521151578461880332) (lf 12013887643) (lf 12013887643)) (node (lf 123710025113761) (lf 8191291225207982391364) (lf 123710025113761) (lf 123710025113761)) (lf 3375481)) (node (node (lf 18143888236565) (lf 117655797940276) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583311200390) (lf 6125057704176870785044) (lf 963883583311200390) (lf 963883583311200390)) (lf 1666396739890462770) (lf 6711246859)) (node (node (lf 1351717) (lf 9371954915616207143002) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 6493992586751244533782) (lf 14966972615) (lf 14966972615)) (lf 3260687) (lf 128650914381835))))))
set_option maxRecDepth 524288 in
private def p27933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88a129c09104a5055e035815682bb01ac0ae415f80d6057a052c08d0149028e04680a2814f0234053415b80d6056a0acc06b02b1342e0478d0a82fb023c0be438380de0e0a1c2c06f07090dfe1a1837e9caf01446914d0580da34126ecc28b1bb136360358d8c9cab021c082817f02e1394e28580369b9303846e44e5180d606a40ab4d2d82360c022fcc4ff1a5902de05b83e109e217e43868e4f8d461042726c1ad1c9713f40ec4e4989fa076a1c3c06f070d391e306866a9c8b13a427584390959390e2ad85ca8cdb1b3433646a18ce21a8230dc70d0c35390604280db04b6010c04c4e3f820605840a64e3d811e06cc71a4e3b8352034a326c64d049938e60288d169c6f0a142b3421980ca086205bc0e907c202da2ffc5ff016d38d607e8e3387ea034a718cd9b013938be1c6840e9c5b02246e54e2b8d0617826b5c0b71ad617e2714c29b01a5389e30e86849c4b0cd47014d9f9b3e02da6bfc26d1afd388e34286998e1e1a621d8c0930761388603080b70bf21c342f0807b000e36026d0c3b7081d1a1e05b8da1029d17f605b85f90bfa1c3437e85e10d0e01e400483749c3702dc2fc85fd0e1a1bf42f086871c360dd21dac0930769387e036827b01a538761c7840c9c2f06740438e169c37002403d4883864e220a70cc2bd0c8d385e0858e15857a372a300c51d0c01384e01c809c8c0302dc3008e118d9a1bc42ab4e0d87ba018419a8e0c9c1f0184706c38d06ed36166c280b68c07180c05b4e0b8b6a0c52704c0b70bf21c342f0807a9c0f11442474e0580c205940a74e038a520e7a68ec4f11a3938062f286a69bff17e405b4d819b02086237cc7110df215fa6fcc0611bf137f62f286569bf7037c03fc06100fd37e601e80769bef059406f82670c8d37d60308d969b5f0c9c14c4d8b89e2104a323c0611b5e1b3432382170026001c6c54daf80c217a43088dae9b3f367c10d4df38c1a187a6c8c019016e36442e846518d9a19426f8c06b036e11c40ac467f8dfa19fa346c6710d19366e6cd80b68bf717ec05b4d1d816e104c68e85f89bdf018406b809900f237b62f285f09bd710a42588498849302241244de98d5a19c42fb4de78e0619d235ac4271af117762ee86b49a8b351427a46c18e221b02381c7050e05379630080b68d631c443584de382c20ad26f0cd6f0565377e20d85709bbb15144e34ddb81da36626ecc3f701a5375e20184e89bab03ac2ec4d7b817a030c6bd4dd380d606d416681568c9b02dc6c8864c8c971c343254dd183d2147410e46438dfa190a6e7c6350bcb1bf42f24dcd82fe073a6e4c0651b91372e03180b71b42054a6d4cd6f0b5917be2f78da9052d372601d80769ae335c42d64dc78e1e17ba6e2c70f0c99367e6cf86429b6f01946db4dc38326060405b809b1b3717e438685ec8c7f036c12d82968bb3023402580a28baf1a3405b85d90c05173e31f86470b9e175c2f0868b1b3537062fe80b69b37366c03d4dbf8dfa1a1a6dec6470d9a1a2a6ddc65b052d36e61fd84ec9b6f07a410c4db5866a116c1be4db381f614040ef4db1816e17e42e78653052d36be03b8005029936b604c82951b5717bc6d4c70f0ca9369e0498da587e2034a6d1cda1016d36766ce80b68c1b1bf43064da18c1a367e37e85fc9b3b17fc699814c8cb7175c32d4d9b80120dda6ccc08d1af5182638686089b2f01dc6bec0b71afa1782310c6ef0c41361e6c3863e9b2b066c0a64d938e1a18fa30ec70f0c391a0e38686829b231c3c2fd4d8f8c6207426c2cd850c01363608881568c1f183c37786449b17053403b8d898c12361e38685e08c0b1c3c302408180960202698c0931a61361610b8d838bae191a373c7110dcd360632380b70bae18026bfc1e9042d35f638685f89af7014c0514d118b2234426bcc4470d6a16bc2eec5dd0e111c4e2c88d730bbf177c3894d77838613d26bac5930b5535ce2c885ba9ae30ad46b7c7010cbf1c4432f45db8e06176c33a83288d731ae42efc5df0dfe16ba6b6c28f065135ae2e786a3081d35a621284469acf16741b8845e9acb049415a4d638afa0ad26b0c5910b5d357e0f980369abb072427a46b389ea109436a86b3088d356e2cd85ba9ab3073419546658e2a19926abc1c906551986330832b0bb619d26aac2a10569354e0a582c28d671c1435946178bba185a35fc7150d7d1abe22f86af1aa31c5435c4d4f8e0a19826a6c0310066143a6a5c28104a535261d483d09a8f13cc6a2c7030e0a1b526a1c4250889350600f803306bd11e623d8479024534fe08a81349a370d0c68d4d3d81260fe41a183b49a770a5c69cc63f0e1a194a333c70d0ccd34de06080cf03b10e0603783809a6b1a24699c6ef0c1d07d606280cb006d07ce0f981f50b190dfe03783f906fd34c61fd83b4810301a407d80809a5f100c0694d2d87ea34ae0d684e49a530f7420844f7896a13da693c0f31a4b06a40ec4d2381e6348603480808d8f1c3436341e18176031c0ee41db83c202f40ed4d1f8d06347638686a29a37024c1fc83ac9a2b024c19e8d149a330fcc273c06f06760e02271c4e7019e138a68bc06901ee020268ac3c907e20eb2689c3f306fd1b7e38886de9a2316b42dc86ff1a1f1c543894d0d8b2a16ba685c12102f934262cb85ae9a0f10d421b80369a0b07dc14082229a0712c4680c429092d) (q (ReplayFast.packedGroup 6 0x3e06184832a9eff33b455e838b19e93df654c8cb5071632da7bdccad197214a465f4d69825635a27bcc25b16593dde19a8d909eeb09843804f73825a35c27b8c2a102520ad27b7c6cd1bc93db6049808d08360f526a9c427088d16862d08d529ed7111c7b4c2b50cc61ada74ec09301223a727b3c4b509313d9601c80791bda1baa7b1c55b0ae13d866c4814c8ae715cc2bc845e84c3197c13082b69ebf07e40fd858c9ebb340c25886c10da613d27adc08904ca37927acc3e5066a0df4711839e9eaf13f42754f5580ca07942e64f5387d20cd428e837c9ea314741bd4f4f82161a1a7a6c13f07693d2e04583e70db13d2606d80e514313d1e07780a49e8b149c1294f4381f23d060d580d29e7f03e479ec1ad01a53cee20083849e73013c69049478a8a251a79bc3bb07722b8279acee71a112c6658c8374858f03ec0768ae685830b042bb82c69733099c1358b989e6700e41dd809a9e63124c1cd4f2f8c4217cc04d4e9383363a4a796c0791e5738042074f299c7e17c2793cded01313c96712814e9e47024414180d29e43040c0858ad09e3f17442f1468780c61a1a78ec25703d2092278dc05d006d3c6613281e704aa092a78bc25b0bde027278ac4751e2706bc08c815e9e2311b41ff838486cb0fe41b24f0f96ba11b45ab4da3832a368c0a84f0d89060d7a785cd4f0ce93c262c886b4827f10e42544139827e007c09c436586860e021aec35d00460d92783c0f101493c1625a84f49e070ea475b4f018866114a77fc5a709013bf62d382e285870a8418482c29df70ea42534ef9896a126a77bcedd0da93bd636986d50d621c0c22385750b5d3bce0e684f89de30ad42bb85ae9ddf10cc2534eed8ac6034a775c2f109513ba62d78ee79bce0caa3f8c429093d0636098818c8f031fc42a287809dcb07c41294ee3810e0214770c1c903153b7e6f586c31dbb1c0c2d74edb87ea107c0694ed9884e127276bc0650d1636fc6c18ed59b82003c10c4ed381160fa436c4ed1811a03b40694ecf80ae0292766c3b1076a0cf41ec4ecb9b8e1a12764c3771c5601ea763c1ad01f638ca762c6090bd90c3e1348327061d3b0e13483271bca19b41874b199c5601e2514ca291502035c58c4a2981be03645144ec18096029275fc1191ca1134e04784d3099a034c75ec02502f9135e26b8ebb8872129a75cc1a1057a053275bc4390996129a75ac0dd008a0f1404e4dbb9b761842759c5e100f53616043806504e606746c24e538a1a394a1a3c347068a1632758c68d06e91936044826f0c993abe15e81031afe183c0a64ead87e60e02755c5610b893aa623a815a9d4f07946fc8d879b0e085a752c3e10db13a8e03581b501a53a8601c838f078a01e474fcded0135363e3048d8e9d3b156c29c4e3b80d638ea74dc0cd03ad3a6606b803900ed3a5e06884209d2b12440ba4e93821605c2748c27d037238d2697c1b91a5d3a3e19883748abb15740694dd9836a01ac6ec4e8d82b200cc1c34e8b83a2026c6e386329d130d041b14e8785ba0b5c2c64d2f851634ba742c3ff08f60e12741c6070be13a066e781d09cff0ffc1c34e7d878a026a73dc14f1a66006273cc3f3084139de19d835e9ceb00d41b04e7388b6054a738c6d91b1d39be018820c9cdb1b342aa4e6b88e20572734c53b0a1a0832733c33b070d399622a83869cc707cc1064e618bca01ea72fc6d91c9d39762d185c49bdf170c14583248d7b37bc352457f8d7a15fa72dc5e500fd38fe2f280769c6303c41e780a49c5f36ec2f44e259b1201da1a0c341067e163270ec19f0db1385e2d184cf0b8936b606d804304b636b2709c0fb084137fe6ff81589c1f11d41c24e0588aa1232701c1651b2937fe2d382e085cf190c10b42df85be16141734df7857207a46bf86411bdf371412640b781d202da6d6c0851b5937460428e309b0301946c04d9f80ca367a6e1c0d91b8536d60748e2e8b9f019c2e74d8b81c6387238ac3e11b151c461348dae8e1f022c701470d81163892382c2731c2d1bf60338dd08df70f9c6da46f7810a37ba37ac1951c7d1bce0ca8e048de306546fb46ef87be383a375c0851c2501ee030807a80ef018403b407d80c201f203cc06100f105c60438170842f019410b409d810a0272125c089049505ce043817282eb021c0ba437980ce0de21bbc06706ed02660428098873b022c1ce437580ce0dd21bec06706f90dee033837a843b019410e421b80ca086a0a9c06302a5053e031814e82a3018c0a8414d80c605321cdc08b0735026e042809a813f021404f424d811209321cfc08b073d1aee38286ba8d231c1434846298e2218a22e9c6fd0ba518f637e863c8c0f1bf430346d98e1a37fa2e6c70d0b991a5e38686ea8cf71c3434b46798cf619e2331c67b0cc518be33d862e8c3319ec30c46d78db21b5a35ec6d90d791a5636c86948c5b1b6431646e58dea1b92349c6f50d25175638a85d48dc31c5437046718ce21bca367c6710d9d1ab633886ac8d0319c434046cd8d9a1bc2365c6ef0d9518de37786368ba31c3c2e8467d8e1e19f231dc70f0c7515fe37d857e8bab1bdc2bf40198baa00622e9c5d3003117462e880188b9b173400c4d7f80ca35fa6cac10b00c6365272ac1931ca9352e0488d4a9cb3016469f4d1380de344a1d6c09307590ebe04983ae8767024c1d9422380da) (ReplayFast.packedGroup 6 0x1b4519806b1456017c39087d9066e0ce413982bd1b82372c6df8015021a043c1be851f0a362e6219cc069172a291219bc51d04ea37046df837d002a0ce419b8dcb057e0aec5ccc5ab0baa1bfa5caca391a22170c3ee469180d213bc612869114d2175c5204b8b8d1236fc6998dc1001a053a2ebc0cb01761084034806d146601ac515806f147a017c247848d08aa10c40f08453145e0f241e78195147e284c04583e501b215bc2b48a35148a2e642eb8f528d2b16c41cb86950e11050e133805f0bf637947d885d11b06147c28d810d021e085c2ea81430dfe16ac3a14b89810e370a5c3c1e119111a465348690970b1a643204b7784e638625b0cd110b861d1a36ac65f056d1a465ce8c2516c22ddc67787f509e61b54348851307212df61e58ae296ef01bc5c34b61973a30941c58a2916c22db611d8b8896c32d7c5eb806d172e099c07081e500d62d6c06381e116f23f140ca86f11bf2386415c85e1177e364c6f782190a3a2f625afc241175528a606580bb08420edc2b7856900da28a45c88bc9174a0fb45b08bc307962b8404281e116be096c11d8b8496c301b45c8851d04ea0fb406580bb08420edc0648027066a3e6c293852904a62e7a514c3b70ade0f241e78a2896bf01ac02f80e104ce36c414b86551b8e1bac5accad3032a2b3a5a7c195185928a606380bb00da01ac02f81dd14522dac5c68b4d172a2b5c06f81951732022c1f280391ba2370c12b8b6105ee2e2a514c06b00be28a45af8bad16fa2f5457580e104ce05940ca808b07ca00e46cb4a2980d601a402f83ed169e28a45bb8b5917522b940b28195010a00e45da4b4f8a3a09d41f680c900d6017c013808b066a3e6c293852904a62d3c56c8b9b16da00e406b8165032a2ed603b85e51f392e7661280cb019202ec037806d004e3fac5db8bb3171e10841c583b717620f242b48bb517760f9419a82750a3a3e6c293852904a62e727f5c1e100d63fac7df838b091e114460b8fed82ca31ea7f5cc251fcf1d0c677cd470b61335e1db806f00da01ac02f838b007e32dc60c8c7d19ae09d406f819500ee17842f185e91da6371c32d8cef05320f2c0e4809b167d3f966788fb3871633aa7bbcfb300220df25c3c23b170d3ca601c8f2901353a0e0c28e829eeb3dd46198183162d3dd60c2817f16193d3e014801b06c13c3e2be857708bd30962468a75071e1804037806b158e3c3c0f08e07184a05946434f0f8c0229d4563806b1e1e078475e4f0f82ce05947874ebd80de01ac5fa816316e92b1e563873e9b4716442db4ac78a8a1caa55fc3a90a6929d6037860100d2031c05d8a7503b229fa53ac0690c0201bc0358a57032a123422a806d153a101c2058a69147a040c0b08fe504ea099c566856b155929a6012801b026928960f28fb08eab35142d8460187120e34203840b0196031c03480250eaa2b142478a2509ca13a422a860102fa29a2300c5b300d201ac52a806d1536017c043819b0e0a2afc2e18ac704ea1802512c025003610cc09a84528f5f0cd41cd478f83363d3a3b1c0c71d791d6e014801b06c51d56014801b0eaa0d8a3acc0c9018e0c923abc2410ae11c6e02f82bd04e61c6c6d147559fce0e34203840b080a1d8c3ad85b10dfe1d5468782410ae21d5c2a485930b6e1d7c29e855b0eb11d8e06380bb03ba114405d801b0146031c036806b00d2017c012876314c20bc417b817d0f1e287450a8a1f14322894081808904de06540b082bd1b391e3e036806b00d2017c0428041030a2a145398a4914ea29ec252810304de07a40d08f7715011d8e0348a2f142607243d787630f1e3dd42d84a619fd628640c18a609fd706140bf8a169fcf0e241c6806915661144203840b1fd201b40348a991fc63f9a7f4c0c70176077c7e94fe780d201ac5298a370206031c05d848d08aa3f940ef819514f13a0e04d8e8302653f9638b86869fc709d41338abd0ad62aa27f0cce715693b2600b80071d913f7e0378fdf071a0e3c5e04fdf80de01a451e838914753f4e03580691fa5050e0a381431b21339e1c6838f19cd3f762f0868306e93f6e765809a99e70e346794fd99bf2178410a86d89faf0c0c1744fd39f9e3f4c51b806b00d23f560b08a529fa701ac7e7806914f13f46012801b026d3f3e7e7816502ce2d4a7e7cb7102c62fba7e6c21d0c1e054a7e5c16302ca2dea7e4c06b00d22974542816114853f1e32f82b48e5f1eec39781cd0f493f160b2816716b53f0e036806b06363f0615382e89f7f01bc035806918322ad40b28c7c9f7b1d0439783710e6d3eee2ce857f1acd1b466a886d09f7314a41264fb78bce1a241c68375001201e2187c197061d3ed66c481509f67099c76b4fb184ce36022e7c5cf04313ebe0d78fad88ea05627d5c1e51f5309d410c4e61881a398435341f583ea0e027d3c40107013e9606080bf0b86159a7d1c3cd1f430cf41d64f9f8b4a171a7cec26b01b637027cdc39d0aa61b3434f4f99892605d2705c1a504ee382a7cbc19b0216054a7cac063034637927c9c0ed014510ee21d8f91869616327c7c26d04393e360d0815289af0e8426b4f6f9ede154a7c5c1cd1dcf3b9c2d84f8987fa14b41a583ae9f0f3e1c7c4880b025a22527c4c129026221127c3c82d10f604ac4bb4f8580d6056401580d29f0710c47b5c5a70b1915d62ba85771ed5))) (q (q (ReplayFast.packedGroup 6 0xfac04b806d0346116c0b287210fb208ec12083371986084e6548cdf03ca084a19bc06d00be15a42808c67066e32322ebc38d0716025c06580bb00de01ac7f28c170bae108430cc1650a0231ea2ebc1ed071a0e2c04b810d00de01b40358fe5182e32d45ea856f19a907b61c6838b012e043422a81ed07d601b4035805f17622f145aa8b911452068c280856f176a2dcc5d28ae102ca02145e741ed821a12bc22a838d07160fac04b806f00da01ac0f68c271986068c5b3848f089e12042d385a3170e017c06f81650e2e1d0c38d8bc90e8d084e109836b1f6107b606580bb16ce108204bc02900360d843e78096816f01ac03481990346292204bc0b703da01a404b841b1481025e35b810d012e02dc0f6861908b6068c1f5806d0482175c36e83cf079a2e5c5d58bd301160cd410946dd80da017c5738ad715b60f242808ae515a6022c0b28bce8baf0fac1db86190346090422d806d00be021406b85d70792140411d8733171a2dbc5c186dd02ca37e47ec8fb48e67035c01c808500da017c3998165179e01dc5bf85e304b6371c04e473380da017c5b5836f16d11b7602f8b6f17522e0c0b286fb1c5637e22ebc5d7175518661db806b16b60f3c2808acf1692066430c824116a1186603580691456035c01c806d169a017c1b7823b169507b605b8069012e1adc1a6810d00d607b422d8a2b14522d6a0f6c0b7021a025c1f586b7069a01b403581ed14522d6c5cb81a30c322b9c1e68bd3066a09045d5808b0427099c070805f179e37040398dbf02860df400982131b9518661a68a29076e2d7c2ebc0d7007201b45cb805f06de2db20f6c06907d601ac5208a2b03da0f241e781a3147e284c034806d1466017c2b4856f148a28d47a98dbf1f3907b6042808b14260f3451f40b7812e0e3435b8069021a01ac515845b076e0fac014801b06c602dc03486dd00d628ac0d180cb00be07b451780e708221a8c3638f4b0db2130c51f808509223e8c50941ed8376078424187370fb205b430c870b0b6102de04b8069071a043406380bb09de13c40f640978d6e043406380bb00de025c3e78bcd016e13bc27881df16e902de0378069147a2e8c0358b5703460f84071805f0052006c05b87330c061ab41b083b7082102de0378bd916ea175c03784af076e02dc57183cd0f5502de037806b16ae2e8c0d1805f010a02dc5a94bd9818e02ec0eb4ba783ca085a5d1c06d00de2e4c1338b5384822e9a399c0cb00de02140458ae31f462f2a04bcb530f9e01bc034850100d6006c51e8b5716ea059420d8f0715c61ccc39480970e552d4e08684af019602ec21083c91c0e1d6c22684a700de01ac5ab8069147a12bc0f0848d16ea12040b285a30e721cf425a87468d6f00a400d8b5306c5198e35b8663056d2d4e5ec810d00de01ac2288bb316a60fac0d1845b17462dc4644c50103c12e8e0368b8f00d62d4c0348a3700be059438b8bcf0ade2e8a5ecc06f00d21d6c2288bd7946e2ecc1c68bb68bbb17742224bd587d6017c0d1845b0e422f3e07082670db21a1c2f0800500ed2f2619b8d10978f14747d54bc383d236025dfc26d1b6d195631d8654976b006c783436f84ce079412d836e975b02ec00d80a286df374404e836f0be2190c10c4b9f8b2e2e766d48d5496f30ae40428d9e8ae715cc2904b6789063f425b0c2b905d5290e2d28fc29473017c38b87430e6e1d1c2ca8d610dfe343c6a885bb0b6e117c13982bd07c610b46ce4a2d99020e3463e47e9990e0e3464447e799fe140464547d7848233823e7c4510eb51a4622883628a3f169c7e0410d94d2147c086806f00d228f40358b570d221cf40b281e116e9147e086806f00d228f428f8bcd071e038c034806f147a01ac5ab8bcf09fa2dd40b2806d17261d0c3e7848b0e6a133c3a38d610e021ac422547cf8e2e017c24187370e7e16542d587010dfe1b7c6a8857308be1454215842d007a079478f8df88baf3d3c7ef451f80de04345e784fb0d22043420287e70fd21fac2c985ab0e0e1bfc3498d5107220d341aa87cf08a6108c2188d670fad0436086838b0d22147c2eb806d0ad228a45dd8b8f0feb14743f445d7871a031c05d806b16b61cf40b281df16f1147e086838b071a01ac28f85d709f613f45bc80df1f8a01b45cb806b16b61cdc38b874306e2116422e836d0b561bfc19c8b9504ea09cc5ec8b61177d175e0358bd716ba2f1c2808b7b1f963d3c1e485d716ce1d8c3d5c4a7089a1d6a2ebc0df076e0f3c57481811e51147e241851f0eb62f1a28fc48309f61d6c5e2410d821a01a4521869108aa01a40368a3300d628ac51b851f099e132c27e84fb145e29040ca80e707be1b743b18a2d010e042c3828dcb14720ae43ac451f80d201b4519806b145628dc063805f0e461cf43f585d714820f7c36e87f5173a0cdc6f28a451b061fa428f85ab0e12185c0b68241146a08ec51881e50f56085c19382b91bde28e25cec0c7017601a407381ec8feb01ac0348a2b018e02ec0ca81ed83be28ba086c06914861234034806d146601ac5158a37019613f4517819509f629047ef83df0712039c086837108b211740f686dd172a02140458087142628fc51684a51f451b76034806d1466099c1208a3483db01a40368a3303ca07b419c86dd0dfe14542d587f4972b06546c0433983da07ac2ea410d80d2) (ReplayFast.packedGroup 6 0x26c58b823b18c23d54045871f0796323a519c06f0052006c1af83b7079e026c58b4a3180de00a400d8405071e0d8c3f4475389de28c238dcdc904ce35f215dc2bb021a025c0b380df00de02ec00d87530a0628cc38d8a39146a028c7ba4a3980de2eb45a3471b85761d4c277810d012e037c01d806f00d628e461581950e3528e6086809702ce1d4c15d8503146613bc06f803b00de01ac51a80770bce18dc0e8819503262f8251ac4af00de01b40358763175a132c2668b2715f6065451c4a33821a025c0b381850e51289e2ca86b98d72117a3a9c2bb021a025c0b380df007601bc51a8a33147602540c28753144e28c462980770bc2186c7494a3b821a025c0b380df007601dc2f38637175a0aec51a8a33021a025c0b380df00de1d4c7ba8b47032a28c40e84a33821a025c0b380df00de01b45d68753032a28cc593824116760bc41338e19168928d615d810d012e059c0378cf114621cf2519c097030a2eb43a98195021a059c06f803b00de01b45138a31198e0bdc1788cd119fa09b470c4a27832a037c38d4753812e01bc0358c2b15f6113e51881850ea50aee037806b057606540c9819717c20bc461042bf8ff637b46e442bb819602ec15d8421076e043404b8bad0ade059c06f803b00de01dc2f085e30bd2186c6e3865b0ff62cec3888b4505e2395458642bb821a025c0b380df00760aec71f8634857713bc086809702ce037c037806d00d607440c28bad164e3dd457d82f105ee2d147578b30821b01bc034809700362f6453f810d05762b2415f80d9144e0e5620d8f06857f13bc034806f00d6295c0b08394857713bc034806f00d6295c0b0844e821b01a4037806b14ae025c0868bd914fe06540818161029e183431a860b05762b240738a31057e0742518c4f118490aee034806f14fe032c05d8421057601040248a27079e2b0a15dc3b71b8e01a403782bb0ff706143fd4a29811207a42e847fb81b2026a3e7c041030604ca28cc6070c3d0436034806f012e01ac52b810d02c22f6453f410d97b2025c034806f1c0a13bc53f810d1592113e073839580d201bc0358a57032a040c0368a9d072a074431a86330c1a187475c8ac105e23954535439580de01a415fc18505772eb45134213830a3a2a0f6c04101b23a0a086c09700d201bc0358a571c0a140453f840509de01b454e841b0ade15a45568acd021a0aec15f84fb072a2b2c347869308ae1be438385190b561fea086c06900de01ac52b80bb00be006c0b0819501ca1bd4306863503a206140528a26812f043404b821303da12bc22787ab891e12343bec43108a507b63be81ed012e0434037806d00d601a402f8ab51532294c55983eb0346116c19885690ade3dfc554851d06fa1a345158a328efb07b404b87ce8edf01bc034872394fa2a0c1c48a7e842707b404b810d00de01a410987ab145201a43be80690f9e1404391824114ed1c8e034806b0f9e1404524845b04762eb4391876e8f9f29a43e74a2b810a099c06d86028f57084c0f6809700de01a455a8ab314f20e242808ab88427084c0f68097021a01bc03481990f562ad455983eb07120cc455c8a2b146228ce5d68a22946301a402f808501b23f8c3014a2f85fa299a515c06900de2ad40358a5308b60fac346837d0a3a15a455e47ab83da01bc03487ab145329a451e47d980d601a452a838914b51eae04b81ed0f5604323e7c0691fbe29023d5c06b00d21eac5348a2a8f5708ec22d8bad0f5609040348a6914691eae03487230ede1df65348a3a8edf1dcc241876f06aa1df2391c06914d228c412d8a12842707b40368069004a006c09a8a3283db0434257806f00da01ac0f68213071e1c8c65b8b931812331c227850118d20594036806f04762eb4120872b19322c9c12d8cb08e47084c01f81ed021a01bc3d587230a021f3c0cc87d914d22eca3ecc4ef14d201bc05d801b01462b8c0358b5702ca2e8c06f871b1c3206045de82f116c51f3e0378025003604d45ba472383da043425787230f9e01bc0f0844f16e91f3e0f6806f03c231f2391c0cb0f5602ec2108213007e07b4086806f00be06ec06f81990f9e3efc2b4856f00ee33d466b85e107de09d439186d88f9f066406f80cb01761084037806b00be1f3c5ab8165174615a45e883ef00ee17847a586d9179602145be47cf895e113a3d5c213071e07b40378a6917991c8615e86f08e37059436ece8100ed18662f08076866f096c04e421383da025c0378a69178107b604b806f00d60e2c1c683370dba07b47f28619182d07b636e833700ea0e341c5810d07d6025c036806b03da309c6618bc50346116c5b387210476090410941ed8dba106c0f646dd866e0e341c580970e3629a436e444f889e123238dc06b182e07847f64337871a0e2c08683eb012e01bc036806900be0cdc0d1845b0e363f9465a85690ade3dfc66a851d01c23ddc5e7471b821a025c1c5838d03da0cdc22d84af0e6e1c6c20d8b6717891c6e38d86dc8e67090466f471b8e6e113e037806b091e113c24085a705d51b765148bc48baf130c3678612866f01ac613806b00da301c2b48c290a3a1d020f6c1ed1f7a043404b838b071a07b42eb848d07d601b40358075066e309c60385690a022ed46148bf315f209d428e819916f20baa35bc2b91b3d0cde03a81ed0bae12341c6838b021a)) (q (ReplayFast.packedGroup 6 0x25c01d8161032a040c245833988aa3c92173cbd90422009c1a6810d012e00a400d82e70e863ef43a084550b2616ac38087070e121ac434986d7072e0ce43008f0d0d2e1cd41e48eb70e720db62138444867313e439e42e78206049406580bb00da01a402f816314e62a0c1a78241143229dc0208f49042610841db82e6842701a40368a7304ce021402f84ef09f63f240d183eb08b628ac6e586cf05720af42638a7b0b661d62064c5df0b6d009e014801b06c2025c01381610ea6039c0ca83b70192050e02082128193025c013816104221d0c3a9873d0e2e039c0ca810d07be0e34081805f0052006c1b1860106e20da422e84590b561bfc385867904760324023814306723d541b6863104e60ca40ea433980da01a45174143832a01b40348a25175a2872064c06d00d22a1c12083391516099c5ca4027821a0e34108806906de009c0f08a19048229dc7a783b7079a2a040458335019204341c6806900da29cc07483df012e040c02381e51eaa050c35181a314ea1042013c36f021a084404b8bd90052006c1b0838d00d2009c02380c8804f01a41c68a19079a2a0419a83b707be040c0458069048229dc07484ef08221a9411d802686df0dbc014801b06c2025420283d486df025c086821101ba01041c6806d00d20dbc7a783b703c229cc120823b14ee29c4269c2671e2d0b9e17380c886df2f6404b810d042200a400d8361071a01a40368a7301ba010404a840500be0edc281824114ee08ec53882e709a612943b142e783ca099c19b836f0be2051c1734a2f84822a5a1b6c0e7032a0f7c1b68d9d03aa0af41944a2989f612442724a17894a05f2064c23b14e1009e036806900be1a642e8839d0a4e009c06481e903ce2a1a064c06d00d22a540f28a88804f032401382528feb065407286868fd7021c042808900d22eb450b82f7143d0db631a86310c1a1b641b6814e8f3f0654081879f0c1a18d40e8818504822ce23ebc0df069e38943cfca330fad1d6e042808b16511c7e13586d88deb065406f81031b92099c2f085e50c12364c379837106da3b5234bc38b071a00ec081806f00da017c3f48c6b0dea2c6c04280d70476318c0f286971bf20da478f46f58dea08ec63146f580da31ac01d805f03ca3d3c1e68241192a31e404583351e3e372234bc1e5010a035c6fc85e10c12364c7aa814f06d602c410c45dd8b62109c2ee44d380d2298439442118422025c0928bd91fa50846034869700d6294c38f8ab9021a0e2455984d308b608443ad80c701760764300c4830e6d134e108869700d2043438f8ab900da2a640358abb09fa18043f586f50f3e0b7c18184d28deb1fac0348abb00d6294c0368a99057a2ac4269c7130fde170c3fa8abc84231a5c034871f157204341ef809700d6294c081806d1532032406380bb00be29e438b819501ce1d4c39e8a290c1a3ae437a814f15620ae41b4845b157608442ff863703a205fc19284d314cd084638b806900d6294c081806d1532017c13382111552174c0238237151928a6034806b14a606540368a9900be18d46e081d104e609b40bf8ab1145e2a8a38fc0690d2e28a438f86110c2634cc366868d146229e438b806900d6294c0ca810d00da2a64037805f0ad23f8c2b78f7f15520fb407285fe946304340348ab3066201ac529806d1532032c063806f0ad23f8c7bf83ed0a3a155c1be85b308aa116c7ab8aba8e3f32240348697012e01ac529810314f206540a784550e3e1232514c09700d201ac34b8a53020601b454c810d069e288c0208a31076e0f2455b83e5066a28a43058eb9146a2ac40cd82f114cd28a603680691532032402f80270d3228a41ce8f45154528d634b806900be025c0368a9900d6294c1a78a2314620edc08683c9156e0f9419a8a3914f228d40818eb9029e2ac422a845b157617e4242843305e212b251cc041010a040c0ca87fb01b217c42f6860d0ba61b64108814c946b28c41db809700d21a5c1a78a23008201ac52981030a0229e438f81950ff611542f8860d029d28c606580bb0052006c210835f09061c7e034806b0d2e294c086873708b613ec55d46978d2e038406b810d071a0e2c38f8cdb19aa0d3c59b471f8ade1a5c06b810d071a02ec00d80a316851a5e04b803b00ee1784304810d071a025c03586970e3e28c460d810303c213f45198cf894631a5c644871f9462025c03587170bc218242f1810d071a00ec036805f1902306c65d86f5032a040c0a7836906da1c7c2e84a31812e01ac2f18dc7021a0e3401d80cb017628d4210873d076e0f3c51c8a31095e3f9a51ccbef0ff62bda51ac5e70c6e025c03584ef09f628c45f78c1d033207440c28bad15ed28c604b87170bc2182408681031462320c519c1a308b6053a518c0970206178430485e300760434036805f0de61bd40ca836908b60db42e88cbd0e3f084436c4697821a0e2c0368cb5071a33ac2f086971b2603240378069004e15a42b78f7f19aa0fb428e826b1b6e154c7a28cca869f006c71842bb84b60262086cbd900de0aec63e810d048231da086c09700de01ac15d8bf5020601b46348c7d024a043475e8dc904ce178432586091d7232141a78bad162e3dd417e8f1d18dd0d3e037806b17ea040c0928ebd00da31a46e485e10bc618146e380e1007604cc2218a31192228cc6438351069e) (ReplayFast.packedGroup 6 0x29862d1858c94bf07240e0884c948f291c2d74a5d9ade16c224bc4bd092d1a560498037026a1a52515ca2b110d296e77b84f494b3070452a49f99402228c4e38a3b13f1295e01387c68f4b009c3d24a5586123cd23e2c0270f89293e0148a4e94a7166c18485b894a300cc011813a949f032c1da4a4d86163742525c1af023205f23fdc5af0e02197c35887fa8cc319846aa4a498392063a523c6d50e01291621e81551dfd290625a8712947f03a46b54a35946a0cb251ec5a3090928ee0e48f5c8d6b04ac35a4a39884a28e22a5c5090a9614aa51cc5951af128d676e867494632ebc5dd85b5177128be0d380d28f23009c3c84a2b838620c250ec0270e9d198e331844a8f6b009c3da4a198392062250ac113027907760d381dc8ff7358c22347eb81c639823f3c3e91f351f6602e83608c9b0674326434f87fa0d3a0a1c0d902851f5e0718fb68f9f02147ce479f81d20a623c4c3e31b691df607c8d248ee704143e7433780860cda3b7c19f1f311d8e1f68f508eb3037473e475384fa3d0a3a1c1ad1ead1d0606e8ea08e7f09bc124473d81ce1c52388c0e50e211c3e1f4870e8e1b0f9438646fd84e21bf237dc0670df51bde01c86f686d70f741b542bf83660afa39ac1b3142d1cce07782088e5701043fd471b8352056238bc1191f5d1bd61848d5a8dd706e46f746dd81ae1baa34bccd1199a0e2c5534695867a114a349c51d0b9d18f605f80c104a600d41d7463b87fe11b47334601854e0b822fec5fd0006004458c45df82ca2dda2eec0e10b9d17466c48078814f03c405345cf9d92173a2dbc4030372170c274451b83d23e3a269c4d9027d0b9e01c82e688bb07941398216889f03ac7604445886612a2064c59101910e5619d8d1286d70ccc1dc839a869f14c47a6433983ee352a173c0d71e4e01da15fc3fb094a13a215dc1191ba5084e28583a70a6908466f981748413015c05141e180a23482086c507173102de28e8fa8812f065c38940278412009c108810d012e032c05d806b00d20784109834d071601243ec84210ad2297c1f68bad00d201ac0368a4d048229441338a4901ca0edc1ca805f142a0f5c0c28dc305ce291c05b8763094a2972109c211041207840358069004e043404b80cb0176084c5248a550576296c210834f076e0f2450a8a59008206141f283350ff617b430d867b073612443b18a47020a064c0b842bb80d2009c03582bb175a285215dc44f012d084e0f0806b024a00ec1c682130476300c5fb8fc501be37e42f18dc7067201ac15d8bad15fd0aee0c282ba842700ec03580cb017601b42108c89076e084c1a782bf17d62bb4120823b01ae2fb42698be8857f0d3c06580bb08420edc120823b0ad20afc0b380df007601b403580770bc2178c6c98dc70ff62bc45e38b02857f059c01d806d00d62bbc5fd82bf17fd084e0358c8900da2fcc60380df02ce09042b48c131852099c6e4851d0bc217a46c9865b1b6e1c4460782ef183d08260138211021a025c109836b09f614040358209088a064c0cb819917ca0bc4611444580d62fe40cf81a517b60bc45f84209871600ec27d850100d601b402f844517e62fac5fc834f04820fac5768bed010a035c13385fb0db2371c31d85e100ee08ec5f481e504b60aec0948208888b0e2c27d806b01be059c222845d0a362eb457c451b80d601b402f834f07922bc45808afd04820fac045871b15e91176035801b1e0e3d3c57c444582ce037c01d84ef030a1b721b5c06b00d2009c5d687eb142a01ac034802704260434108850109f6297405b83eb1492025c02080d9030a0b9e034806b00da293402f824114a2099c2fd8dc7057608ec5254213804e0b9c086821300d601a452d8211012e0904528806d149a08ec52581e5072a011c07483df00be00a400d8bad142a096c3c4872b06d61dcc2418362872f17c431e820a872b01ac0348089010e293c17b8a4686d7099c1b883690b2a3ec410c85ab0c821bfc38485d11aa2185c084816b03321182173c10d004e01ac04b8125071a2f645fb8fc501be009c086806b071a08443a182e70673090460a42e78e2e009c035810d071a01b460580970076084402f82671b92178411d8d931806079475382190b2e0dac28d85ab0b9a1c0408481070df1084e03587d907160e346134027821a01bc013821307160e341738339072e1fa427e87e703460e521cbc211021a084c1c5838d004e0b9c0368cc3012e058c02f86f50e650ce60138339012d0b9e6448097004e04943d580970426058c38b810d071600ec0138103042201b402f84ef09f60b9c0ca80df072a331437a87d70f3d0e5627780970426058c086838b02060fac22d8a330c02184c39a86cf0e86177426142e780da017c6458c6703460fac22d8241179e31d2109c027012e040c108810d024a01a400d82e702c20ce41cb8501048229dc1ca80690a02084a1cbc027012e0b9c0b08bd90edd084e50c8f4904250dbe3be848e85cf009c04b82e70673123424781250ef90b9e3a1810d1f7a009c04b8103021a120c39a85b10e021ac4173838907be0db422a84ef00d21ce42658ac50346175c51942e78b621c1c34984830e6a0e5c1aa873e804f025c1a6802705ce05843a18695012e0b9c0b08195020600ec06f836f067212321b7c2e7012e0584086836f09063ef21b7c2e701be)))) (q (q (ReplayFast.packedGroup 6 0x2e2e0318b8a978b14747a98dbd04352f060ca8b68977b0e3c01f8078963305943eb838d1a661bcc00a800516311e3e043878e9777013c6af46c384be09843614bb980b6350409b4bb5809a34825d9c05b06bd2ec626a8502975f04a46b84bad8ac23bb25d5c27f1e7d2ea6047809309592e961b28ead07a12e8e171822505d10b3e167858c9733187c3068f96972f18742f14b9587e210825c9c05b02752de6593857085ab0b542c644cb8abe2de42b8413f899604fa51bcfcf14f23f5451b436d86da2392240c38109d212025c8ccc91ef2326a5b6c09316d92e365818b7e970f0fd42754b7f88723daa5bece4509552de613c827f0a6d253605e894c96e706bc0ac4759808a1d625b7c1af0232055a5b6c33d006d19be2aa86710cdd2da6081814e96cf0d241d64b6388a6120c2c1858b086e341c0f78b5f85ca0b840da8158943302f450c459b8516159a161c59b05852d6e22d878e96af37fc16f4aaf955e337c1c58ce296ab00ec03c4b5385ca2d4608e858c969b119c23781f296970db44964b0385522c0a5a4c0571c612c9e05f80c10acd2c0e155803696030fd421047ef80ca2f3a3f1c7ef0fc612c43ee4aff885212f46b34af7895e03222fec0670bf92bc608a81170b192b3615582e0956f07a43264aa7885212723b4c0270ed10b9e12d82e694bb07fc1234a5b87721faa527c33b070529361848328947737a42084a19818213b24b5c54312d528462a18914941b0d642294a0181ce35aa4a5c94b1401271e2a089c69403250c2a08a0c93f337a420649f38cf617b24a5c5450a7a252a4f3c597160127362ff86cb098526661aa836c932b356478582b493270fec272498d87fa279c1da4663825a198a4bec0c109d5259e2ca8ede929b033c210493f87f60eba279c405095e13ca49dc4af0b9124c62c285c6925f073419649279a8e16ba492c4271ecd16a616f85a89223030427248ed855a0abc01b48a384f2094a440c0d109c921be19e83ae8933358c24c4821884615f44104857897a368a428c401070d20866b28452892f10a424b46c38ce60cb235dc25d1411110609482b68763117c35d86c285db297415b412f85b20c0201ac12f076200d4097839910420bb4220893a85db168c75582ec904300d4097894d156e24ec2c88b270b5e1c2436b88210a8a24c43bd886e90432804451877b896a3572220c9f90a8a23b4498886f1476249a097c9f3025e10cc2548179088200d43bd8b4b0836140c0eb80bf01f215c42b38a7515ee163c45f8ab70b561f16380865f159a1f142a288d71ee220823e2c9b11ee221423c1c1c3031104be01a891113e610cc2548179006a024c1d087c510ae29d45788af70a92158c2c785a301a604bc4c6899512ce264c4be850715f104be21984a9076e05bc55b893b0b5e1c04384870b0c52197c36b867911022c9c566812f0c5203540e48ee11aae13d419684f904d206941f0825f0f063742440c2b50542266450c888090af00d44f983b7127622fc21984a902de215c55b8b27159a16440e485af0e021c2c31486791dc20cb412f87831499215e4e68a11115616c43808629143204a442b46958a8a23b2330c29b048d176e09481c10cc100d629e803489a7014c07780a2806b00d4553443b839a296a01ac03515850ece1538f82806b14f42698a4f13e610ec1d980330692008c01a869488770e641d88aff0a822b244978937127e07242c98f5d0bb624941fe85a305db0ed42e482ed08752bfe1d88aff0b221504564892f126e072425a8a5a87630ec42818b030ef7033c5a444d38a7a2a9c4f98a870a7e2b0c56483b7086612a40b7853d0a821dec47e84d3128a164452689370836140c0dd85af103e1c0409486290311134e578893f0a92134c284859315f22492526c1c90b2216bc38087090e1618a436b867914323b8427a84f91aae04bc1f084bb01ba29325a5cb49075e00d401480230d292d2606083f114cd2d1e0e48f80968b017458dc05908a5176e2e58b1b060629ec14785db0b592cee2a48b39851e15c259bcd471ac12ca61538300964f37744764b1b876a0cf452780930b960c7418f80d3083a15c407783d8962f04b422343b187e20ec2581c3b51d9a008c7c94b0185422e62507c12d0ae90ec620d83b0929b283c2a2894c95ff15044a24afd9ed2112a57cc37115f216ba57dc6e10dfd2be638386e50a41134e2d184d315ef0bc42e44ac98a7a2b222cfc2a10b3e1752578c5cb0b8a160c7754aed860635b2554c9bf0a8a23824f9caa9123b2474576854513e52bb62a0891d923614f448e4acb941209741944ac1958214f45654ac19582228a562c12d10092aa65548ac5159b2b2c4514a6994d23422565c54510dd2b262a088e8958b2aa4561c53d158315044354aa9952e2aa43fd8ab7941a15144a54aa995462aa2558c41b0a052aa629e8aa78a82250a551c7fb152f2a1c45fc8bf0a8a263254ac29d1c512a1e29e854111792a0e20285490ae1282615082b293cf0d247c849418a7e24464a085450a8624424a0c9410a8e279a29fc53f0a7a1504486493b9412151449d47fb826215d62ba87fa8cc30c243304a818696143a53fc1c9146929ee1f883fd0ae11106220817b095129d618d8a738b4a1722224cd6308911ace25b86b294e312d418487128f77009c3dd4a6985423782533c1d70a05) (q (ReplayFast.packedGroup 6 0xff45748ae51e961cdc0d1819f08aa2b3c7898ad085b335bc56d80e9007a01ec2f0868307b63494575840307fa2ba4572808b0e6e115422d8acf18522dcc16c8ad115be06746654da581e60b1c5098d6f007a35e26cec15f159d1ce61f5873915d1345e19a83e50e6e0ddc68b8aeb0a3a08c456b4d1788aa36746d28acf0352345a6d2c0f308b6368e7268ae89a2f03cc0ac8b7302ba3e1400f8ad1057209fc14582850512345c56d8adf15b22b5c57380e903d236126cec455019e100c574845b159e05646bec01f1a4535e6071807a9aef2b6c11f8adc9aeb03a42094d6f871a0e245098e5715c135b612a829685a30b4456e434987f60d2266fc2cb15b92f0e1bf8ae28b8302245e144a380ba06440cc8197032a064c5748adf159e2b441fa84fb08e201ac047811909d6139478985c109460b5c0f98cde9acb356c6a14d63802e02da6adc0e904ea0e34349486f879221ba39cc3e507be2b9457380930e71352e1e48ae09a8f02240438ad905fa2b426a2c5270aa5350e509823984722b726a0c5c30e851af61db86bd15be06740d08ad10e522b3a35ec3fb015202c42e1859b0a4e14c420786bd15b134ae1128adc9a4b2b6c13580e9071a1a4c67fcad719fb08bc56e4cef836a39aa670c19119c22b4c728811902ba2b440cf8ce388e22ba2670c19316de2b4266fc341006d336e1228adc99af147419883ed06f9335666a881f0a8e2102508c545142133562a2854310292ffe66685451f0d2bd668489b495df2bbc12c825515e92bbe577825717fd33462a1891288ff11fc2c64ccd999a3344431812d10b13346094812b1169333640b88030262203a665c2690e9505460b2815099930fbc36c4cc581ae3d92658c05302791e761dc879c993737a42074c998d0e2e2c649c01506e90db62a2835506d92e0e27480c301a52df607b8bb49517151446e48f38a8a150c4794427884e04ac22340c58b0e324a061c0c50186024c0478b7c9513096412b8b82944300e47158c0294372a245458a1b04aa2882545c25704b22a2a64ac091011e0c6c5944c938126024429d4c8f83020742646c45502b11bee37d8aa19c4e1dba544ca1f1512096c5504c8b86ca3ab41ea4127854a049c15a4c898206068c0a74c87894a34aa0f5c1e503d60aca642ce2b0e6d320e00b821898f3371c3954c6f879e3b3a636c5070b3d31a66e3809a98c706845b44bbd81c62ef2629c3bb0fd530ae01a84a689bf137c7554c2982ae309e0188222984b11b41bf4c23864605621a4c34909420ed2610cf5f04a5307e0108e74983b03846fc4c1781e607625d5c403175530562d184e10b91304e21c8b66981f0a8c15a41d389e2074a605c06101c209942ff4c09864e09a46d64295852a37e2357c4b51b4510966a184250d5d045e08981170951301e20d83d08d270fb43494c0381ae01ea5fdc3f307092fe62be8462872f010c12d8397066d2fde085814e97eb042c0b94bf387f612947d04bf18c66187472a4bef87f63e8214acdfd05292fb601c807890df0fc44374bd5803e2f525f4c1b702b92c26044808716112f560198360979b058456e4b7b8d0217da5b9c11916e5056e0ae815b017a2d7600f8d20950b004452ec0171b0124ee19e893e8ffb0fbc2ac42c580c60194162442b8c1a174c2158b688fbb0ea425647d5899a12a23d9c11102b51ea60708e2f00f51e761ee840e8f330174106444b8256112a3cac3fb07591d7e02e8b6c8ea3069c04780fb1b491d36074840e8e9701847044747807604140bf80df02e62e5c03c473981ee01a40dc8e328e6f0f9419a83748e5b04140c981728e53046439a4725834639ca38cc0f709f62c022eec55b0a6d163e1478a5c88770c0c49d414581c201ea065c06b1f92032c5bd816516b9032e0b1816717f100a652b87a5028a1eec01480cb0e7212c425a87368197051401480cb0b1e1eec3c885af0e1619e40368069039a0cb414782eb1fd2049452e8a468197169c2d287d4805300a43dd81cd03921ca2014c1450b1e1eec2d7870b0cf20cb438486d709f203a402f832b04d206941f08583095e1c04314843b095205bc2538027019600a46b583b7075e17741e38ee08bbb0c0c2578e430ebe12dc18487510b4e1d2a21dcee30e3110b6081842d08c105163dd858f0196031c05d806f00da01a40ef81450b6610ec013872517d2169c3d484eb0bb91c960a280c7087602ec0ef858f0f7616bc38486d71aee009c06585b3018e1154275806f00da01a43a685dd8e26032413b81cd18da324c5428a3507da2f542ee443b8f76163c39685af0e121b5c5f64145828a1c94175843b1fd21cde3a385a30e6d10ee0a287250b1e049421d85a30f2a2e743ce443b8b1e10ec3dd47258b4e16943ee41458176031c0ef87bb0b1e032c037806d00d601a422a8be90b4a1ff43d984eb0f321c943a381cd004e2fe46368c93150a28d40a2837302c603845e682ec97d3163c3dd85af0e121b5c05d80c703be2fa43968bed9aba1ca25f4c2eb004a006c09a8fd288771ecc21d874697cb14c41d74bdb85422eba5eac51d01911f8e06f81cf1b9e01e23eac7bb0fc612dc25a87d497a735146ba4bd1996e2f3e22d8cbc956b2a6428e8ab4979b00f47aa8eb28faf0f7c3eb479f84d61e7a5e0c16117810cde06d8336979701947ec4bc980c636725e3c1971d85) (ReplayFast.packedGroup 6 0x1ade08c8ad1010e09b40ce8c2715ae01947048de50d9a00cc35b8ae917d214741c18ae297d316d413687fd0a4e388235bce09006639fc5718be9184e2b5c28e811915a2021c136819d0d6d388608c8ad1033a309c56b826d0062094c56c85c11c13046c08c803307de0f8c1f68ae915ce2b8c23c8d12984f0b446134dd38462284c692c22b1a49320e79f8d2484db098c018826d1906088a6bbc0af0e4a05340a98ae908aa13ac27e8e3115a5320e1368e2915b609a46414d1d95d22e2e3b78ae495430e3470747ef86720c021a7c4551cce2b8a136cad704da2b6413982ef15bd0aee25780af05760b346e98ad102ba040408d843d08aa11d423b8ae30b1a0e341a78ae515421cda1a7cdd3006602bc166815d05760d3c56d870515d609d41148ad68e0b0ff42968f4c869f09ac1328aeb069e2b62335c1a519c20b3456f460f9c0235d22efc1991a39174613a845b0a3a183a1a2c5b315a6065415c80d501722b6c057807102ca03fc56e82cb15be382419383130cd617941128e2a85ab0aac08e82d483232e2c1ba415b9b06146a057c7ef015e0d14573815b15c6033c1c784e715c102be1a28ae7015e0f7457283e115d2056c6128ae2815f1744509834515ce337c38280af19fa2b5c0c880bd1e722b545128d76815f0d145738cdf02b62b8c67e8ad7019e022c04380af15ca2b441a181af03622b3c56f8e65043917467398ad3068a2b9c66f8cfd15ae177c0438003001a2b440d781b1159e2b7c0b285d11d71177e7398ad3068a2b9c66f870519fa2b5c0c885df1c422ba41398adf1cc201fc745c5eb1d071ab439e4e818d5a1032739c34515ce337c3828cfd15ae064466d81a70356284c5688adf010e09cc7104cdf81c6383a382c7050fdf284c0ad8ae3019e02f41c080231a411c160ad8ae30322033c3f7838106ca0cec5728ae101161c123f7ccfd15ae09cc10a8adf1cc239cc66f4705807e1d2a0adc34515ce1c1456781a915a6039c0d78ad1010e064467e8ad700ca06d456f8273036e2ba40ad8a13071a34720adccfd15ae01941a28ae70e0a2b3c0d48ad301ce0f7c0d78ad1010e06440da8adf04e637043218dbf017a1fbc69082b900a2056c57084551b2b0e247474705868a2b9c1ef8cfd15ae01940c8870515a6039c6ca845b15d206e40d98adf15a23c8413982bd010e37045e4864302ca284c3f7ccfd15ae02f479c87ee9ceb09145e64d95868a2b9c3828ad307be039c58c8e0e8e0b0d1457383df19fa2b5c66d81a7035a06ac5098ad115d22b7c071845b0e091fbe22e8ad4868b383c67e8ad700ca06441a28adf035606d40d881b91cc22b4c5678ad11e422ba406f80870fde2b8c6648d951a661bcc56e845504820e5456d8ae104ce00fc6cb4d95868a2b7c0dc8ae91cc206c40d58ad301be1fbc5718cc915a2021c67e8ad700ca06442f38df915aa36542ff4cc987de0f9c5758cc915c9365667e8ad704ce39d23f7c34515be06c4568808703562b4c06f81b915d206d45678f211cc233f456b819107d6116c51987ef1a662b6c2f38df91d050d161a28df299930d0c7d34345868a2b3c0d48ad301be06bc5688087036e2ba467e8ad704e601940c885690e222bac6648652868b36541a28e7d8ad22baa6caccfd15ae0af41398e811b2a2b4c06f87211d4e39f2741c23715a93a063088d8319fa2b5c15e819116ee11740708e7d95aa39d611b8ada9ce7362403f4e61835606d45698165159d177e67e8ad7032206dc0dc81ad159e2b7c2ef8ad29c5f0384707ccdb1425095612a8e039a0a2b6214cc26b053136560d481a7159e36545684cdf835606d40d88ad31c062b3a641ccdf15bd0d1671f834515a606a40d381ad03562b3c5688ae915be33f456e8ad7048238bc730434595ba0d141178ad6868b033c71f8165159e0d1457180df032201840da8adf04ee06bc56880870bfe1b2c6f286cd1b82190c6df81b715d216d470787fd0a4e320c22a8e729907320c1be4e7395d22b440c880cf091a122c2778445098a124c57283b5067a10d4229434588ea399c1c3848b068a114a707c51d1c1e2b8a730c0cf0e0a115422d838515c538fe1f683ef07d22b8c5748c2515c938ce22d837a9c6305946fecdfd142538be0708ada9c07380c5684e2b9bf22b52714c22915b936be6d78ada9c4f399c5704e1981c61d2a0afc1b502bd3826134827715b62bac07e83f71c3d381e07c8e3a9c0b0f74199839c9bff08ac56d4dfd845a2b726f9cadb04822b7210ec1a100c60af46f98dc11b96190c009821c9be700340078fcc9a7303a4131828705062b5c56c8d6515aa2efc69c8d6c9bdf098c13d827d15ae2b7c0f482bd0c1f08743078f969bc311b45744ddd9ba207525a8c11b16a137460b28dcf82ae2b3a124c26504aa09226cec45508b636726e4c031050e337c1114d1d87c234726e1c4ad09d908e611c8ad49b7b01a407a80d29b6f0e3427d8ae69b6b065c13486d89b5b0fdc2e184fb09d536a61a18d129a2f0d0478d4ccb836e0562614c1e504ce0f7c03380e90182100c1fe8ae915ca022c6148ad3033213c436c86a319960e240f08ae099970f7c20681e11e6d30a604583df00ce35bc68b868b1b7e360c6e082170346067c15c8acf1d7e2b4216ccd6f00ce2b6c074803d00f617843418d9305b22b5c13381e51ab6085c57582b90806))) (q (q (ReplayFast.packedGroup 6 0x5d41f583e507be12445748ae515ce0ed42b284fb1bad02de67e8ad705322b3c0cd847915c609b428e83ed016e08cc56d8e2f156e0af43b78ade846702dc068847915c633f456b851d05322b3c0cd8101015e09e413e8ad915be07a46f782bd0ba2115437e8ab715d2190466f861d15ce28a40ba40b788f22b8c67e8ad70a3a0a645678101004a00ac05780b701aa337c0698ae707ea0fc457486fb15c902de23c8ae307da33f456b851d05322b3c0cd808700c609b46f286031b061a3455b823315b608e405b8a13002e001c1be814b1b2d08ce14c8acf19fa2b5c56e847915c60fb40cd826d010e018c6f28d830a3a08cc7d58ad4956f11e457183ed05322b3c0cd826d010e33f456b851d1b3d29761fa84fb09c928962e18a188ffb11e45718299159e021c0cd810104da372c22d8ae900c62f1c7248ad28edf09f41418adb15b238bc2e0470585322b3c012802b015e1c1239fcd330bce01f2382ce9101fa2b7c70f82bd15ad1bbe17e8ad888f311e415c82eb15b911e614c8acf04da0404019847907b60ffc1fc83f315d22b9457381a30116337c6e5845507051ade35b807a8ddb051435bc007042d16fe7148ad689530ffc1fc8ae909262b9223fc61f0c8607a41cfc2bd042d0a661cf829915d60a1414581191a590a661cf829915b6046413e82791a590a6614c85bf15c50a6623f8ad719b6284c030811915a20e7c1438adf1c5e12a405f808704da02bc1f68de50cb60a6419381d715a50a66717829888ff38bc23f8ae907de1ada11cce2f0a3a289411c46b78952019408c8ad1010e09b46e08dbf1bca360c05785bf15c6147405b8d9f002e0ae41be845502b916fe1cf80d1015e156623a8e8c88ff382471784a902322b44043826d073e034401980af08fe2b8c28e8d9f057239aa254c39f01a202fc08c8ad10066009401580af033e064c0ce8ae915a62b7c6978cdb0ea60a1c5758a1315b62b5c23f8ae31ab636cc573447f88f60e1a1cfc47f073e2b8c23cc03307010e7e23c8ae50b7e2bac0158025015e11fc06980d5073e2b7c6138ad700ca04645688087023a09b408080330a3a0fb435b8ad3032617fc6f286ef1dae360431086cd15d212a400b852706fa156425e817488f316fc575802b004a02bc23f80d301aa0e7c56f8c2715ae019408c8ad1010e09b408083e908f22b8c28e86b715a6064c2ff86ef0c421dbc57446b781aa336c163864d9ade1a4c509447988fe00cc1c3864d0b6616fc57583e900560094057847f01a603546138ad700ca04645688087023609b422a847915d2067c24985ff0d961322326c5bf15d60fa40158025015e11fc06980d5184e2b5c032811915a2021c08d826d0202193457186ed08f21adc57446ed8b7e2bac1f4839900560094057847f01a603546138ad702322b4408e826d02021bb46e18ae88c9b16fc5758c2715ae147438245bf815e0e7c56f8c2715ae047408d826d0b7e1cfc293864d0b1a14bc1928df715b11936057839f0c9a2b7a39fc5bf08fe0e7c2cd8ade8e0b00ac01280af08fe034c06a839f15be309c56b811915a209b408083e50dda2ba4377819315a6336c1638d6f0b9e284a377c0871b3e0ae467746ed80ca021c35bc19f0d6d16fe0158025015e11fc06980d5073e2b7c6138ad700ca04645688087023a046c1368101006616fc2e1858d15d2067c32c8ae507ce1ade2ff86210edd196629684a88c9b16fc16e832488ff11fc0578cdf15ce336c50980df098b36cc569447f873e2b7c23f8add059a338223fc3db184e2b5c032811915a2021c136801f0bfe37946e086211b0636fc23f8aeb0c9a0fe41f88ae315ce14746b180c10dde1312326c11915a2021c13683db184e2b5c03285ff0c4211fc5758dc11b7e0304080801f15ca1dbc57483ff07ea2b8c573851d1c1a13166908a1288ff040423f439f82322b4408084c50cb218841cf847f88060ff468e447d876a149c126439f8056009405780d30cb21884262869d02322b440ce8c2715ae047408d8101006611fc3fe839f15ca1c1474a8d30873f00cc26287fd0d6e2b8c34e811915a2021c136819d184e2b5c032811b023a00ac01280af01a611fc30186a11bca19440188335073e094c56c81e90e7e1504326439f80ca02bc293839f092211f42c6852f0dd911f62de847d09d91ff6262869d02322b446138ad70066046c08e802b004a02bc069847f0cb218840808ae917162b4438284a989520ed2382c0650a4e14c4376cab715b111fe3768ae907d60f9c5718ae510a21c1423f46ed815e1adc57183df15ce1bb41f28ae48ddb107420f893f1f12156c2c6847d09d51ade23d88508cb3131434e811915a206746138ad700ca021c13680330bfe1adc574865907be0f745718ae508f60dfa32cc033098a0464568819d010e09b46138ad700ca1a742ff802b004a02bc1ed80d30d6e2ba432c8ae7058e38d46d78ad28d6f0fac7d38ae28d3b009401580af01aa337c06983f715cd131608c8ad1033a309c56b826d020200940158031015e2bac35b80d519be034c57383f307ea0fc45718ae915ca14742da8493098a1bb434e87fd0e1a149c1298ad8898b337c57383f515d20fc45728493015618843658173098a13bc0e38d3715a51ade575811915a206746138ad700ca021c1368e091b8236fc35b845508ea2b8c28e8a5d06f9) (ReplayFast.packedGroup 6 0x2dc568821d15b638f4573847915c608b456b851d0aca09ec14c8acf04da08cc0ca8ad319b6193210ec47915c608b456b851d04722ba40ad856504f60a64567826d004a00ac119819515a6336c7638a131ab62b9a0adc27b045a2b5c23c8ae305322b3c136828102b60a1c575851d043a2b7c13e828315b62b6469c8bbf15ce19243468f5319ae2b9468a8ae082b7034413d822d15ae08e4574847915c60a6456781010152337c7178ae715b61c1413f827902a62bac56c86110a3a056a143c27b045a2b5c14c8acf04da0404145828515be2b640d082bd1c590a0613d822d15ae08e457480b715a20a64567826d02021294572808b05020a1c575828b15be068470a4287850202dc568823915d21294572849104f608b456b847915c60a64567826d0a3a08747ac8adf0a520a0c56c428181a209ec11c8ae905322b3c08080a919be38bc5738adb0e0a09fc13c815315d62b6430586990df509ee1168ad704722ba423c8ae3015e115413d8cdf1c5e15945738adb01a213ec382827f04f213945758ad90a3a146c5c286fa84f711e45718299159e11541168ad704722ba405b8ad1004a00ac13d819503422b4c56f8cdb09fa1ce45098aeb05023b1c5738d5b15b634dc79f428189fa02fc0ee427b850211fc13d8aea85030a64567828102960a1c56f847915c6018c1368dc10bca0c4c1168ad7016e2b4413685c10ddd0c4e1b8807f1c1d0a061438adf05322b3c22a823915d209b40808025005602bc1408aeb08fe36b439c8d2f17922b4c2b58bcd048a03fa143c47915c60a64567822d15ae018c13682bd05022bac23f8dc10bca190c143837108ba1adc6a18ad4850f09b41168d9f15ad0a061168ad708f22b8c136851d1b3e09ee23c8ae3045a2b5c28e8780845b08e457485d105022b641448aeb011209b413d8adb1c5e0a645678063050e2b7c0d086030d421bec36c86311bca19b46e0860d01a2040405785fd15a60c9c18986870de62f341168a128627068422a84e509da13bc2d981d502960c4a37dc0b715a211e45718491094a1c3457245fd8ba202fc3ec45d184722ba414c8acf04da040401885650bfa1744575847f04460ae46e581a11b922b7a2e8c5d10462284c23c8d2515c517f62e8847915c617f46e98aea8bfb0a6456785fd0292052c2e8840504722ba42b280b715a2047c23c8ae300c609b40808025005600c4057847f0806088c36c85ff01a617846998d770b8616945d182e315aa08a41168da501fd17f66fe8299159e11542e8823915d21594136810100621bec2fe819503422b4c56f876f01821f6611c8da28edf115423c8ae30e722bac012802b19051ce62018d408dfb0fec64346fb88f22b8c1c6823915d202dc5688033015e022c0018ae500f20fec25283ad0bd613941db86ad0d3b13bc20645fd97920ae411145d184722ba42b280b715a211e45718299159e018c1368033004a00ac0578ae71d8e0fd456980d3032a03dc50981650ba2115427d84e509221294572808b066a17ec6fa8699007e00f41cd8ae115aa0edc3ec45d184722ba405b8ad108f22b8c14c8acf04da040434385fd01160e2c5728ae1094a34522b2c025005602bc06a8cdf01a60fd4573423f850e088a11cccff0ba22b4c11c8adb08f22b8c2b28aeb0a3a0a64567826d15ba1a7406f823e8d3b068c22d82328ba308e456d80f9015e075a2b2c23915b602bc23f856515a603e40eb447f816e2b44019847e8acb08e456d827f0d3a0a6456781a308f22b8c22d826d02021a1c0b28bcd047f08fc50944c98a3a08ca187ce47061d08e67178299159e068c23c8ae308b602dc568826d006608cc28e8aeb047211fe044808b15b22b941fe853102f60ed211cc299159e09b40d18add08f22b8c22d810116c2372a119ced7150a0df205bc233016e2bac67e8ad705322b3c0cd808708f22b8c1368101004a00ac057827f0d3a08e40698dbd01f203f45098ad315ce05941ef8b5b17922ba415c82bd08fb1bac56f4239816e2bac14c8acf0336021c23c8ae300c609b41ed83fd08060fdc3018ae515d22b9c3468238846702dc5758299159e066c043847915c6018c1368adb1c5e11fc301868d04660ff420183f715ca2ba45738239866a116c550837484672b6c7178299159e066c136808700c611fc30186cf0bf6371467e8ad704720af456f82b9046602dc57580af0dd62ba42b28ad9064a33f456b81e908f22b8c14c8acf08b6066c13680330b661324248849308fa2b922b2c47915c60a6456780af016e2bac56d823304720ae467e8ad7057a2b7c3758ae908b600ac01280d31c5e066c136808700c611fc30186cf0bf6187408080330aca16cc264849109262b9429883b48acb2c9c2988b8a88ff0a645678cfd15ae08e415e8adf05722b6c11980b715d611e457180af07d62ba42e1832484732b6c1198cfd15ae11e45718299159e009401580af04722b7c23f83db07be1ce406982c714261bc4569447f95b608e456f8e2f016e2bac14c8acf0336021c23c8ae304da0404012802b015e372c22a845b15d2100c69785c31b5a1d0c66d80fe847308cc7178cfd15ae1ff423c8ae305322b3c012802b015e0f6c1ef80d315ce03dc1638a130e422b4a119ce2f016e2bac67e8ad705322b3c0cd847915c609b40808033015e0344145828515be2b6415e847f0ffa)) (q (ReplayFast.packedGroup 6 0x2b8c66d8a1304aa389a0f4c0d1000e2b8c0f48acf034637820f4c00702a311d457140d184362b9c0a8800715c601bc6f98cfd15ae099c66d8a131c5e02dc05781e915b20344570803f071e09543a585e10116003c6c98ae5042e0fe415c8f2304f22b7a068c151000e2b8c6f98cfd15ae099c66d8a131c5e018419d80d11b82001c571808b15ca0fe427340d1800e2b8c1c08643000e2b8c1c18cdb142601846f98e2f02a233f456b8267000e2b8c1fc8ae5011617ec30e80d103d22b64057845504f62b7c13f85b3064a0ae417e821715a2004c254817484ff37cc67e8ad704ce38bc66d8a1300c205440038ae307f22b9404586030ce2100457580d103d22b642aa852708d211cc610427b9be633f456b82671c5e336c509806102a2001c57183f915ca022c30186cf07fe2ba47a5865308022bac2da8711098e2b4c2778d3683d3086c5738151000e2b8c6f98cfd15ae099c66d8a131c5e018404481e91eb6370432885e504aa2b8419d83651f4e2b947dc8aea84ab00fc1c78d78843715a40038ae307e601bc66d8a131be633f456b8e2f015e09ec12a8f2315b23464570803f04361a6c2f2864300ee051c6bf421b800e2b8c1f98381065e2fec10d8ae515d602bc037827b04aa3c8c56c852902a202dc387839d09220edc73c827f15d2067c0be8ad084ff11ec27f8b5884f737cc67e8ad704ce38bc10d8ae50116336c509806102a2001c57180af1a322fec570803f08ea365c5678165098909e615e8dce84ab2b7c0d081a5159e3a14574421b800e077e1b28ae282a3001c571815119922ba20a8ce3f15d6001c571846d1e7502ae0038ae3016e02bc7d64007816e02bc05580b3000d02ae05b80af04360ae46e7815119b6284c6f98cfd15ae099c0558ae7047238bc2e780af034606545748ad31b6e077a0a3c2b9016e02bc0a38dce843705440558ae719b6284c6f98e2f19fa2b5c13382390ad22bac2e7838b15c2086c324867104f209545e28ae51a8a21ba12ac0b7015e11540a4825484f333f456b80ab15ce08e466d8a131be6099c10d8d930bc21924338868d02a238bc2b48aeb0b9e0e2c57080b7015e3a9c03b8ad50012128c1be8ad308aa056456781a315d20fd43a185b30aad054605b80af000f001c64681508473147473e415184720f941f58ae502a22ba211cc0ab15ce37cc67e8ad704ce38bc2648e7c82a302ac57383f519b6284c0a8838b1b6e352c210415181562b9c6f98cfd15ae099c66d8a131c5e1a4c73e4007959e37cc67e8ad704ce336c5098e2f00c20544575851d07da13243c08d811b3e1b64003814b0c310546055856915cd02ae1b38df319fa2b5c1338cdb142638bc0578d5b01560e341ef8aeb02a22b64048828501a601ac56782390e3a09b603086d91b821d2c70d85e10c86001c03f814b042d08e60d0827915bd054667e8ad719b6284c6f98d5b15d60d9c05580b704722b7c145826d04f22b3c751808f15a2067c0a8427983360bc4568426d99fa2b5c0f4808907be336c509838d1be6099c7178061016e02bc36c8dc11c361784321845500fe085c0a58254847333f456b81e901120f7c66d8a13071a37cc1338e2f00c202dc05782391b82386c3218455042e0af412ac159159d08e61ef8cdb14260e346f98cfd15ae099c05b80af03422b3c11c82170c92364c2f081450012056422a8eb08473068456782b919c108b656e866b03462b3a10ec38d1af108466e88ad283eb09ac6e041519be22ba2055cae315ae02ac56a81f515d6356c70740ab84ce019c66f83db016e02bc6b28aeb07fa100c5728ae901160cd455080ab1bca1b646e08d830bc236fc1ba8d9d05721adc6a140ab816e02bc0d18acf19b602ac50987370d161a346c185eb02a21ada0fac267051e0ff4572840315d22a840458cdf07b603440578c29142600f416c874b02b7066456941518572055a05ac33b1f4d02ae05b80af191900be5698a1302ca02ac05980b5005e01b456b815115be1bac15c864682a302ac059806d02432ddc56b402f805e02bc090827f1c6900be05b802d003a00bc0498ae507ca07d4571412195a6284c56d812107b602bc069821d15ae056c11c83451db60ae45698a1301660f6c05784eb09d208b422a84911e422b44108815084732b7c1938a1302ca02ac05a8d2b15aa095414a422d87b602bc11c84ea82b72b4c50983db015e04842e1822d09d6056c11cc2bf15ca0f942368ae282b702bc790815b15a108b60578eda843b1bc439082b908f9056e2e180b307b613ac2db845509220844379412185120a2c56b872115bd02de019847915c602dc568811f0242056c1ed83ed07d60f941ef8aeb15d22b9457384a5076a14b42c685bd09f60afa0adc0b715a20a64567826d0202009401580af04722ba413d815b043a2bac23f840301a608b457382c71c7a03dc5698adb142605943fa422d82b608e4574821d15d611fc2b2827b08f22b8c14c8acf04da04041168ad3032a2c643438e75142508b60ad821d15d611fc11c8ae90aca09ec1168ad708f22b8c14c8acf00c609b4012802b19b62eac6b78a1315b6386c13c868b0d1a360c2f586ed028e01fa13cc47915c635bc10e8aeb04722ba466d8a1305322b3c136806304f6056c2b2847f1c36100c05b8ad100661cdc1ba8ae5002e129435e83ac843b056c11c8ae9004a) (ReplayFast.packedGroup 6 0x15c1ea447d96ae055a23dc53d0d29025e0cc809685c316941708c2305c90b2622882c888f31404709446980b61a42163c2c715de2bca22ec25103f910066328c0502ca2a621edc53d11fd0e7e0bf8d5286f30f7c2074367808a0d5c5bd809a828f051c2c387dc82d7018c030816a869f394c29d4345992e328415e8c00864b11c45b9431387be2c62188c19503a10c3e0b3874685b3101c25c8b3685a316746a886e10ae50b2602d8a5106c50b1e04a8aef17fa096c60642bf812a095c5c842bb817e3a6a14cc0571d110a561f883ac85170f9c7984287843a0f7c7ee42838226069c0be428180a6029213fc55b0b46171a13dc50d028d09e602280d903023cbc0b942498ab6171a11cc55f0ab908ce1ad8452844b070477342178b26164410b8a0484330f641ea833d0769085e2c989fd0b26165c4d4859513ee08462678a7483ef00cc011813483eb07d4449812912e907d6095812d10f107be04983fb1e7907a660d8bb702c62ae20efc1a7182d056e0d9899282a300dc2868251028f0ea429d414581e2028a090c5890b020b82068c2df0c022ca42d38b72815f0f840d286d881570a2c7a0402f822605f2009c0e503e9003e0738ea48013015c5b6400799fe2b74003826704822b6a003c007001e00bc571800901560b1a004c00f19b602bc00380ff00122b9401781de801300245678cdb07d20f9c00940af801e001c07e8ae7005e2b8c055c3e1015500be0048acf000e336c1ef83ed07d62b9c163801395d600bc574400f80262b5c0078add05960baa055cf1115d1004e66d8a1301562b540f2800701aa003c05785e11b26085c068864b00262b6c1248ad9043200245678d4705fa2f2c0cd8ad081a302ac56a81e5015e17846c98217001e001c06a8cdb142601840a38d470db102be0558ad519b6284c01e8009159e001c06a80c100ee059456982c704aa08740a28ae0815708ec56e4013801e351c0048acf000e03e4569819501fa2b9c06a80c119b6284c03086d91b2e1784002803f00fe1a1c570838d069d003e0048acf000e035466d8a1315be06840078adb01f22b4c0b281211bfe003e00380d519b6284c0308009159e2b7c0d0800f1b82190c30686d90bc202ac06080d115c202bc56b82bd16ee1bb41cf815b00e6004c10e834f1f1902de22a8e66815f02ac66d8a13015e00f456a81ef000e02fc11140af815600245678adf0342336c5098061000e035400786d90bc2034457080b7015e365c6e88ad315ba08940a88ad481a3336c509803f03d1003e0558adf00122b3c00380bb016e02240458003001e2b6457280d115aa07c43af8ae103d217846c9839f1a562b5a0f4c00701aa336c50980b7015e095403b82c7042103460458ae5001a02ac0048acf15be001c0688ad303d22b5c15e845d0c8a364c69985e11f1a369422a8bc283d302ac0448e0281a3336c509808715a2022c572800d00122b3c0d0800701aa02dc0578165064e37e42f085e70e6a199c304863715d21bcc6ee84b7062102ae0048acf15be068400380d50176336c50980b7057202ac56b80d10112022c0068ad915ca07dc0f48ae10ebe2b5411982c715a6059410d4233816e022456c81f701162b9400380bb0ebe2b540438ad1001a0ae40048acf0182336c2028e2901fe05442f086091f1a11547338ae30e4a2ba4116c4fd0df9054600380c102a1086e0a68d891bf107a6068800d00060ae40048acf0342001c06a8cdb142607a456d80fd01f22b9c569838f02ca3d8403c41e981a2003415c8009159e06840038cdb142607a41638ad302ca0c3c0a641e9851e001c66d8a13080a0e3c07f81e90bd61ab46ba84ef03b507a666d82551425034615c8009159e068400380d519b6284c03086d90bc2056c068825515c1056e00380d519b6284c0308ae7058e03f45698bc715b503460048acf0342336c5098061000e035436c85e1018202ec05c80b7080a38a407f8add05920b4c0688ad502a336940a2c4e715c503460f78d16815700245678adf0342001c06a8cdb14262ddc15c8009159e2b7c0d0800701aa030466d8a1302ca2b4c16380f915b602ac0688ae11cce2b8c1c6826d0006003c6c3814481a300fc12a838f0e9617840078d93042d02ae004820f0a3d005e27884c6801300242df821b02a2005c3418007001203f4573821b08aa336c509838d0ec615ac5754017801216fc2f08007001203e456980fd15ce086c22a8cdb142611d42388ae315d20f7c0cc80d104e62b7415d8ade8013086c0a88adb02b62b5c133821b08aa00242f086831b2602ac0f482390432005c1bc41e98436115400485e10d0602ac56d815b15ae099c66d80071b2602dc57380ff07be0dd400b821705723942055c0090bc22b6c0ad8ad704ce086c22a8cdb14260e34573823908e202ac5744009816e02bc0ab8adb02b62b5c10d84550572338c1338cdb1426001c1f580d103322b4c1638d6f043a1bb40048eb10c91034600380d519b6284c030823304722b9c1c680d082b702dc05782d102ad034670d8003043902ae1f58683000e035466d8a1300c20dec1be838d00220b1c0ad86d8800f001c57180d101560ffc1168ae88157001c5718df319fa2b5c06880ab159e068456f80af00de3c8c56c82671c5e07a42f4865b1ada2b7411d8ad4843702dc057815883d307a410d8ae7000e))))) (q (q (q (ReplayFast.packedGroup 6 0x107420b80d28647169419184d50b91081610289ce928b25142a389ea92af22442a3886a924f246c2a389e2924b15247cf48fd817a030427447ef817a25f2300c04d08a50c5e18b831901a50b8e153860105c61fba14cc3d105320f5244bc591096a249a409c53d112d11ee23d8812916306e4069483984d21ea40b642e9854e0c6c53a82e909aa2dcc0ac83010062094a409c9c711d11ed613480ae85cb0444172456b8ad62d7a3cdca53167629321cfc925073e3c1238ec88d1372296441c4381854e06dc0d987ef05d10d1e1a38380851b2f5400d422184420a321edc3db08760f6c41c443b8a8a204a1edc72f0f361c7454588b10b460f6c0e089d912ca1ed4094843b0c52063c12f88fc91631c7424643db8a8a0f6c47d8a9504fd1ed651a859313b512a606584cd09511c763da848315162a8438e88b1136e23744ab8595040604a452348b1838215141ed88f31162156c20d81290ae20a3c3704aa18f6a120c54589b913ba27540e085951a1a28d4380865f12ca04a415b825d11f92a561818f8a951722342a2885e951310a46364a85824608cc01b4a658182033c0eb4a5789261c3a521ca4314a329441dd83b91679294667483c51681290e5a18cf7077e33aa51fc265195923d607a8d208ffb1da456247b58f6a27442a288f48037006c3fe48938036224a35cc01b0d7114a600d8528859f006c1674a3980362a521a7c01b069d07be00d81ee8473006c11c4a2f8036369a004c01b00111d7e00d875e8157006c055475180361d4250ec01b1759284e00d8baa93d3006c5b6490180362d8a476c01b1719209e00d8b028fab006c47647c980363cfa3a9c01b0ea51f1e00d8ed08f87006c76347bf803634ba069c01b01a500de00d80368f77006c68347b58e5e1ed42a287b990be1fec45847b592ca1e963fd888c8f372a2c4dc4791846e15c23b4c1310256209a171cb7305c508162a388fc8197156c26680cb040a390c2c185dd05fa1f523a7c54511611cbe4ee871d8a8a24021edc54507b511861ac845f86b605421b9c01b0fba05e477d83a9180e352420e89e90472093c29c426d80361f740bd8efb07520bf41a785391a5e107410dc0a107a9081626685870b02129c29680ca82a3006c1b087dd02f605420e5c01b1ca5032e26685c4818f056c29a40bb81c2086a037c11102b101b65a8815880d70e2c661406986620d5a02fc38b1921009e085802680530f7c1ba4027892205ca012c08b010e2f8a00dc027158e1e4400d81290e9d006e03480270f861f1c3d285930b5e1c2c33c87010cbe0bac3c88ac700da01ac15a829f00361eec0148fd71ab1006e03480270f860bac3e387a50b2616bc380865f0f22290c3e482b5054a15f43848617158e072c6078a470e5e1bfc6a884830f72006c2c980270e3a017c25780c908c2117c2a7855102920dcc6e085d30f7e08143b4401b8f4a01a401387c30f8e0bac2c985af14861f243848617158e072c38e80c7017601bc03680250036075c50e81350196070426084bf1dce05a45ba8b6b02da0c2c136472f804e1f1c3c88ac7141e1ed2054c0a900f11ade1818e428b1f06640e8406997b2284c0928a570f2201a42ba87b480d31e943c88bd914ae009c034872f0d6e163c3cd4069958e284c092802700da01ac03484011f7e120c3dc85951ae20a843cd82df14860c0c3e187c90a3a344235bc06d00d61adc16f4a2988a22e4a509c06b00d228dc563458f8b2e16bc380865f00da01a415082b30b1e28d2502cabf0b0e3bea4fec4331a1527de17f858c8397072c51a80e102d927a620b841d170526a61918c1493270c6c12448ff87761b72449c08f145d20ae415841083233264008819090f302140458b0e894312841fd8b6690df0fb41bd484387ba0eec206882b9bd202723fecd0708a51f661f18412883f107c2b847af8b822e5c03b476f8ede064c0cd8bea8edf2d3c5ee476382fa0c023a6c3fd17c91d1e2fe8ecb1d691ce60438e1c89e735242798efa818b03145d4472d87c628fa392ca89000d0b3e58182ce80ef00ec06f816700ed1c8604482651b811c46044808516611c3e30c8e230e6d1c361ea820907a11c1638289e90a8e250a382c54519a11bf62d284cd0b911bee21484b11f751bbe2ad85c48ddb063c13486eb866e36ac31f46e1865a28d433985771f8d1af62e486d7095e357235ccb03006e14347c1443b8da619cc0e68d59087613d235bc3031dcd1a560e38d908d270cac6f38d608d2308bc174468b82aa048a0fac1f5108604c44154499831218ac3138d4f0d7e126233ac6b11aa519ae19586730cea197c3818ef08ccf310c6178c3917be1bc45324273931221ec0e4895c84df09cc1378cac82bf046c0af4653885212f422f464d8b2a10a425886b88a3f064c28f430f83260c3a324c3eb1c65191e0448c0a8c8b0f8c3a6461987ca1eba308c3b91c0917f61ef8d948baf13bc10b45d181ae2fb22e7c039180517060bf872c89bf168c26f45bf810a2c222b9c069177515ae1558b528acb165457c410d8b2604322aec3f308f1155e2eb8b688aab03b4767415b894a056a294c0591abd147e06c8c8e8a37066c5fb44eb80ae0cf41e68360899f0a142988ee489933f8467844c786760d82168c37105a1131602b8f92897304ac51c44a9806a3bba251c43503ee283223fc35d06c6) (q (ReplayFast.packedGroup 6 0x240c168c79b11b90326203810d05a2032423fc5450ed6230a064c48b1ac21c2430b87010d6218a42a2810d083613bc20383b708fe152406484af156206ec1758693027233345db8a77031e0f840b68039105511fe7b6841b042615c43ab829d04861c341d18365147213242688899199a2ac40d58a3085a3106c78183a91a920f54386847f00ae0a747c9841f0a1610fc28185490bde12bc2d886ff0a8a0b42254c5950b2e12a240ac93911a2248c544892c8ed721cc3fd89208df3151446d46938a8a2ffc42c8b9f10b50e7e42d88d111960e7c4674655886617be55f8efb0a922bda224c1c90d250ab602c8e6f0269098660f8798821b043401e896f055a250401e810d04c21be44f542ad807a0434448896f13362a8c4204261821a00f44dd88911ac21c04314890d08920984156818e889304a442042ad83822102105c2ad08b900f62f789410892151c3b5810d12ae22f46b087090c2e1c0432f86290b2233540e08129044a28d40b68c0f056e063c185803d0caa082a3f4c12914c11dae08688e88bdf04342a385ef117a234c5518cd48df316cc22445ef821a255a22bc55b1c2d04364a084570892043222bc5430a8a2a4445987231ac21c2c33c87010cbe18a440a8aaf03820adc0c78693065a081c06d809d061617ba224c92b1289043e09882b70a261122086c10d0a86151408788df122a23242cb85ad080e1c2c33c87090dae151448586b710c1043e0868543021e23242cb85ad0e02197c504870b0cf21bfc3328d0f173a0a842a285110df21c8c18486f514a60b0c5268f3504d6115c0728dbb1781043e203895912a225b443b8597039216b479a87090e160c2436b86790d6e25ca086c543021e101c2a28aa11166284448782a10ab6032c70b810d121210a4483410f9ac21c2c33c86ff0cca343c2c885b30e461fa42a28aa111660c2437a8a6910c21db43b5890f0542294c1618b9d1e6a0fbc10382010bb604340ca810e916715142a188b288bb143422e434b87fa0d2a174c21105d1264e2158a84929303044e745df81ce177a13cc19304f1225e3578a83112d24562a28914925716944c9484381ba210a10fc21f08b90b46495894905a2240a16fcacd19960b7a559cb4b12312abe40a8129116520ae06e882a955b0f5428183a309aa034a555c1b301a52a862a188c98a8a23222abc1a30aad244605e8910953f0d947d3853891af0e8c06946b79aba072425786b706551ff643488651a06219a2d5caaf11ae1ff2231c55b1d3a25f42d542898042028a11fc43d08c5088e111823f05112a760d585c8843b00f410e4a9b8e4a2e02502c29d14092a4e11c8536928b28444a243ab845615c21a7c03707560d3a548c54510c1297e0e68a5e951f05141e84a878c3605d23abc41b0ead29de40d8d53102d29860e0818894bf07044344a1b8a8a21723bcc7791b61242e2a1854512152816593841e877b0ef40a147e99422150c2a28723149a2322391c5430a8a237a02fc7230fd20e3c02f49e7895e152450242c7858e058c50d46558caa18fa493ca7718ee0e2c63a490594f2279c63d48f3924e150c2a28904840b23cc1024a2b880e252a506c8530a8a208a4f3c38b18f9277e4998545140526c61c58caa906b20d441d84b5106d268e2288bb891af0e3c1c68cdc915322a454c48ab9c321d2c06b8b42915332dc1c68cba9133016c1b1488999460e34652406b80d62222447ca9115260e245474889953e2a6c1c48a9c80d701ac1c7838d198101ae0358cc690eb00ec01c80068ffb2aac1c48aac83ab037c0ea44c989921ff47d98ab88ffb339c1c48ab28f8b33cc67c476995f616b237ec31b0df90a2614485c68e3b097c19645ab947215c2087c10f0025168620d8b388af3070c473447b9a6200d2203c40711ad1196198828688c73534530440788ca101c22189b0880f2474231847b0a7a1c7454b85970b561bfc33282a1058a120c2a08ac10efe101c49b446388c6122a29fc7690ffa21d2254c5451199118e46b84651592123423189a30b561c0432f84650e1619e437f8d0f0a7e15e4284841b0f361684543853d13ce211c42a8429095221222d0c5ab0e02197c7b88a868af315e429e884e8af33dc429e898a88cb1f1445f4463934616ac37f8ac3111e35443328889101a22a444c814b06e2119423185a1095e15e418183090aca22ac2a485ca87032a8452f8a2b13890c6618c83808fb303a43ec46538b32194a00bc3e1002d0d2e2c3834a83a7039c0e9431381be0c4a43cc3db13bd10d6043887882bf0b5c0af442b886a2832087c10f08551cb6135872c850f0e341434aa38b2e2f6a15fc28f057d19660728db4801f066400740178332005a1a5c34b0cb1074e0cc81d29543221c40581cd113d1f163e285b0939721544e58225114d16860a58bf90b412a560e184f8951721544178309106113862708e5c8f5f124c3d74a75806a12aa4d8cac1154624724d1c5931345235e4d888d30a7a235a4d8c5410a8a26c2533c059006d268e2ca8597134529660988afc8e3b0f6c38e89de880f342438586790e121b5c2cb8d5703920c141838a3509f2102c2038db08b7316442dc49e38b2e0a847b949db8222332a440c0cd1101158e19085631f3d136626c8eba939f033c2018a6689d305ec27449c7927e00d225bc4b71ab926de1fd870c92fb) (ReplayFast.packedGroup 6 0x20cc4628cbd01fa32e430c84910b6e13bc69440fd81ea32bc0798c6501d62c94042865919660cf443b8cad076a03f2462c0f5195e03ac592805101e232ec0798c650ab220cc2fb86ad07be0354278841090ef14c47d243b58086192c04280f1197603041328f191712003c2938c3b197a12941da483381e232ec1db83bb197219de19e83608ab301441bd83bb19720cf4419437b866e03f611e8c9681f7060461d8113142d03c60788569197d03de5148f7c81e303dc54c80f1164a00e407d8c6501aa19dc1bd8cbd0ab23df407e80790e5310040b3847113b62e3a07ec559196e0fb41bd8cbd01fa32bc13580f7153201840788b25010a03ec63280d50bc21ca436c8193187515661bd8cbd0cee32d407e8caf04d603dc54c806101e22c9401c80fb18ca11b42ac837f19720fa41df8b8918761ca474c437b8cee03f4657826b0a9203dc54c806101e22c9401c808501f6319406a80bd07de06643e78dbf0bca0dec7be8df50ab303dc07d80c1017a1564200437b953231942e8840102ce2e3c037845508ea0dec65b47298bc6371c2f08677196a03f4657826b01ee2a6403080f1164a00e404280fb18ca035443b86590db232cc0ca8c0511620efc3948cb89163027412b88ad85fa32b243bc3ed07d232dc420c365197119de33b8cb707da03f4657826b01ee2a6403080f1164a00e404280fb18ca035405e884110ee1f3c2f28df500ee1004445c06f171d21de07d8c650332065c0c98195197a32cc61d8c0509f63c4c18d87ee908303ec63288410332065465e887588e23012420c677196e0fb407e8caf04d603dc54c806101e22c9401c808501f6319406a80bd0f9e17946fa8077080214fc5c78155145120ce1b08469076e1cac5c7467781fa32bc13580f7153203c45928039010a03ec63280d5072a18ec23a8cbd08020fbc0cc8df48c5b2a6465d88a9071e18ae2738cb48a7f319454c840102ce36345c742bb8a7e20cc445812912c1048e53282bb112638ec091434f8d86063c315862d1a9e19dc42082b682f705ec1a7486d928e282a430c0df1ce120ae1f0882a8f2b12943ca43ad83060104082808700ce0fb413585ff0bf618846e38173013612441db83ac90b70ccc1df828b13e6026a407c3f511611136226836288d7151440742c7858e11ac54d466f99f62af41c68cf48457090c55e851d04562a621bdce8f06f633b428e8cb48b6b09dc1f78e0b0b6a19ba24cc1c3096a1262420c25d0659208e150830913291ff632f86b10ff92056358865f021d1f163e289d48ffb0ad42be8b168f8b151447b47b9943e2cc41c68b348f3716b46b0859313c11e6643a80788f23056447681568ef71f54180477980ce022c1f28dc08ed7099c5d34725836a01ba37cc1f104191a561bf8bfb149e0f42349c20312a9015602a8f068d17036c39044ed8b4e1694276460187ba0ee46c5437987120de22f7c67b06d5167e304868308b60fac6498a328b2b00fc03c8bbd01be31aa2b5c0bf1d2d159e59f8a23071a2d0a172c1f7026a209c172456583421d2a29bc7c5157514462a28380825f0a9c5b9812e88c3160c230450b8062007c10644e1996e0fac65e44d18a62159a21ecd2103c21802155c2ab0879112650c8448895308343cc8b1a892b21e425a89d688d7001c392825b17350b8e2358e8684230844171447f90e204a4411441581820e8c20a870c88c3161c2c5856a88bf329c654838d111d117654783d6849f2a4c11c824f11ae14d2171c5a506360b8a224cdb90e19087e153821e887b10f4345442f8ab63d8c12485c5037225f203fce0100fd0e7e10681f11cd10dce6f685ce8427084c29b8251006d0b46196872d09ed09b652989e70de908062838564812f04342038097040215141b6826d095216b2136c407021a0f6c168836d0e1619e438486d70e021b0437f810d080e09b440a83730d6e219c42d886d0ffa2194283859f092a259a1b9c8c511ca23ac47182a10a0e1bea1b6c55b04fe137c270831d08c50b4638586790e121b5c45788590d6e22ea136ce9d0ab62afc2c3858104da0922100c097021a101c06582010ab6106c2b8822b08ae084c74e83db07061e443ab829d04860a6c38684c907463e8c1ad8463155a1f54228844d0352224c22e89928403025c064c40708ae122a04bc2d108c204341b682d1019215141b985ad0e1619e41cf87090dae1bfc3328d0f0e02197c22f847f173e29a41508127008e144410085d5058a025c16186f5149a0c247c08a530892068c1f7826b01ca1de204bc8e511ba1d9447386af1e0a10bc16c8a4104ee025c34a445f91a2216c462877b119d0e7e456839f10b10dce20380c3086617bc285845f06e511fe42e886914e2219a1cfc8af168e22ea1b6c47f05a203242d6870b0cf21c2436b87010d821ac42a284d1073e0db44708919168e218a1b6c7b90b2a0c241b6459586aa26641b68ab30892219a268c10d080e0ea42688d4907aa015c1b1850b087e17ba268c407021a0ea42b48abf0a72161c17b87dc85a316442cb86f88193032416884618b5a151438088731186236c32f8f7110490b460868545080e106c7b684611ac21c2c33c86ff1aa2343c24184d105a2231a268c4d10f3623944758aff11c5134646788d515fe2332230c43308c23522064c0c9021a106c2d686ff0e16343c33c8545118e))) (q (q (ReplayFast.packedGroup 6 0x1e7a324c0fd0cee170c65c87ef08aa1cda315c3270f4e19622efc0eb153232dc07e80d5007e01e42f085eb0bca1ab40788cbb0d0617f422a80ed18ca03bc65783df00ce03f406a879d082632e4277815b1876021c0c9865900261c846598cbf10ee32b2239cc650e522a6210ecf1100f703c465d80c1017a02fc65e83e100f613c463280f30f8e2a64592821d06e50d1e239834686e703f40788cbb01aa3cac2e7421d80f602dc65b80bd017e03040788cbb197a13c463287c7164a0eec42040b7817a02fc06080f1197632f42788c650f8e2c940798a99007203e465780fd016e32e41b9821d197e09ac3d48cbb078a32d4657825b04ae325c65683af80ba1be21b9c0b7197202f405f80c101e232ec2788c650f8e2c9404280f31532018407c8caf07c203f41b9825b04ae325c65684cf1dca32fc293826b0e5a1e2425d8e6d0d550dce05e80bf018203c465d84f118ca1f1c59280f31532092e07e83730db902de0788cbb09e2319407c8caf017a02fc06087c7164a03cc54c83e101fa0cd41dd80b711fe17c42f68dbf0cf61cdc258839a816f03c465d83bb01fa02fc12d8257192e32b47728527073a1edc34d407b997a18ac65b807b164a02dc63280f3002e156465c401781e62a6401c801701e232ec1f080fd0fd6087607c8caf01e62a64042806701e232ec1f080fd01aa030405e80b9076e0f143168f89196a32b419e8fa104ca0ebc293824b0c9e371432885e50bf63e5410e819f180a017461d81190f21092e12b826500ce092c78c81e3192e1d7c3db868b033e068c61d8119180902de042806701e232ec07e85df002e03c465d83e10c1e2a6407a8caf04d209946598cad016e1a9434c8dc70c9232e419a83bb0516210a324c0f1197602fc298862d066e3b9464b462d876e0f143a6833d1969183e0788cbb07c203f406a806f0d4e0f1c206406f80e206ec07e80f1197602f46df85e50ba210040b38b8f022201bc22a85fd03e728a465a4017997e07cc65780f5153203e4632806701fa03c465d80bd0c1e1cf435386a30bca18b436385d10aa2005c200816708aa222a316c0fd017a36fc2f2886f0c92174422a8c0502ce222a307cc65010a03c465d80fd0bbd07ce042806701e232ec1f080fd01aa030405e826b0fb2177c35386a50d4631942f28dc70db202bc39c80f3043a068c6598c3b1532156460280391972046445883b7078a055c5b98cb505ba304c0f9875e80f718ac65b8cbd0c1e32e40758a9901e232ec65e80fd0c5a01ec65a462d87c200fc52d407b9972022c0768c6501de32bc03380f1197603f403d8cad04ca177a03dc05701d603c465d807b0df2087654c821d192d183e307807b8bd61ab403d460f81e232ec1f080fd01aa183c209407b81fa03c465d83e100f5183e0768c6501d62a6403380f119760f8407e80d50d4e1a8c6df862d001e183c39c8011080230ec1ba863d88aa2dca316c0ef195e09ac1328cbf195a14c431e80eb153203c43678cba8c5703c465d8cbd07c218ac3168cb90686231459280eb01de2a64657826b04ca02dc65f8cad0d4e1d342f286cf879a1b3a462ccbd01e232ec1f088c50bee1ab405b48c5997a18ac3168cb9068602e44628a9901ea03cc6578c6504d6099465f8cad0e9a14c41db8d3d066e1cac64b8b8f022e07c453348c581e232ec1f080fd016e1a9c3dbc5e50b9d18b60788cbb07c203f405e862d0d4e1a942f286991b8e1edc65780ef01f203d45928c6515320eec39585d1171e100423a806e8f6f03c465d826904ca32cc65688c50f6e32d2462c36b0926210e17e8c3a8f6f030427346cf84aa32d2316c0fd01e232ec06a840d07762c940778d75195d18ae0788cbb197a0f840058b2501d603b405b8a9900c231940788cbb07c203f406a86a30c1e1ce420087171875183e03086a70d461794007800300f102de07e80f1197601ee06a8412801703c465d8cbd07c203f406a80c1010a002c602806303461b6430186a30d9e10341db83c5077632d465c8d1b092202dc261400b81e232ec65e83e101fa035406080bf0172002c63280f31c0e2a6465780390c1e01ea2acca99007203c465d83e101fa314a005c08501e232ec65e83e101fa02fc2ac84550c5619ec00780610002002c54c80f5195e0dfc65c83bb10860e7412d82570a4e325c7728cac8c5703f40788cbb01aa0304351840d078a399c65a4559997a066404280f119760f8407e80d50c561b644e686a3092210341db83bb0ab118ae07e84750f6d18465c780fb1971156668d8cb881fb03f40788cbb0182156405a8f3b196a115423a846d0c5a0d946028cbd01ea03ac0798cb914a21d6c0318caf164a31941bd85ed0cf61b1c0078611002e099429385b31c6e32b22acc0fd018232fc2ac862a906706146c78bc08ab3156465e80f119760f8c06a838f153203d407580f3195e2c9463283c506f613c451d455981e232ec1f180fd01aa030405e863b184a11b465a8cb9070e0e3c04583b90066008c54c8d2301ea03ac7d68c65195e2c94602837b04d6018c0ca8d9a81fb03c465d80d5115232dc07a80eb01e6019c1ef8389195e2c946328cb5010a15642f68dc701fa32fc13585fb001e064c0ca8cbd076b30ec1928c0481fb03d4657806701e232ec1ef80f318ca03ac59280850ab217b432c8cb30bee1ab433d805101aa) (ReplayFast.packedGroup 6 0x46c16b8156804f03c465d8009197a03b463284f101d603546028401062218d42f284128013001407e80f1197603540c8824b18ca07e40048cb5004e2a642338595007e17842f185e70c36371c31b806f187601b43ac87e303a22c9427780ef122232bc248832702e632cc08580fa80db01b4592824b18ca01bc61d817f171e014c69f800480df002465a80fd01e2092c0138467153216542f0867b000a32ec05e811f02fa1cd40df406d801232d407e80f10496009c2338a990b2a178433d8c65000a32ec05e818100de30ec65c811f02fa12441b540278496319400280eb164a009c026c185171e013469f4027801232d40788cbb01d62c941e280f5195e00140c8824b18ca07e407e87590bda17dc30d86ad0c8a32fc036815f05f628946028027187501b60788cbb01d62c940048cb50eb217cc31b80f5195e00140c8824b18ca07e42c4858501aa02f46598327110a073c03682df180a052c43e4009849631940048a9900a203ac592827901ea064400280fd05f2057c602837b10090be66578c65110632ca13cc181030a30ec5c78451142907e60cb8195196603ee0af8c0480df061407d4009849631942378c05032a01c42338061000a03c465d80d50c7632dc1ef806f01de32bc13c85e50e4232b40fc82f90116021c65c8c3b023e002217cc00500e2092c632863b196e01bc0778caf00c211bc602819501e232ec1ef80d508ce09e42f28721195a122417c8cb2891301c41258c650c7632dc03780ef195e03c465d83df08ce018432c85e1082511be00281910236332a233c24b032200142c48585017a01b4200424b832200142c48585017a03cc54c824b196a119c0368c0502c613f45c784510911119e1258cb50172030405f87c9195e02f43e38b2501e62a6400285850b1603f40788cbb0ba217843258467076e0eec65c833d0f2a24fc61d852708de1bdc0c18b8f022a016c01b852903f2325c78c8cac88df001405c825b192e01743ea446781fa17442f18dc7000a16142c58337192e0174731424b8172030405f87c9195e02f43e38b2501e62a6400285850b1603f40788cbb078a119c61d824b0e8233140c1825b171e325c02c8e62849702f405f80c10f8e2c940798a9901721f246578191000a16242c2806d180a058c5c7824b04b6396464b424b81e232ec1e2824a88cf02f405f80c10f8e2c940788cbb078a02e43e48caf01e62a640c884650dba17b433d84fd1222056c0dfc491037d119600285890b0a162c12b8466837f0dac65c419188ca06442368cb68323064465a80eb164a01140788cbb078a11542fe86850d32371c0df446588aa064465a80f119762a642368cb7007e11920c8c0f1197606441ef863b196d119e4fb8cac88272a6413cc0fd1bf5064622a800501e232ec13c846d08e232dc602837b03222a643eb8d330a360bec61d419186f632dc00280fd01aa03d40798caf18ca06540c88265075b0be4656437b800a0eb4079837b18c90eb60028a9902c60dca1afca990072021407e80d50e9509e665980b9018202fc13c8c650f9232bc134835f164a03cc54c8039010a03f406a84710aca301213cccb308aa001407e80d5032e09e454c80f5195e09a42368471196e30140c8837b82c20dce5c78115145109e6078827919750d7e0788cbb01d603b454c8c6504f311b43158cb6843b03c41e38cba81f703ec5c741bf81d62c940798c650e562e3c06a80bd0136177c0c0849100f700bc61d400580f6087465b81bf164a0dcc1af8cb501e232ec1e280f5195e03f40028cbf0c8a1a946e3837a800b019c0788cbb07be0f1413c8cb301fa035400285b7144a13bc22a840d1a3e17f213cc0f318ca03d4657808501fa03c465d80d504d2065c6b5400581e232ec1e2833101fa124413c8c3b094a32e43878455000909e60788cbb078a03cc63280fd01aa060413c8367020204142218b8f009a04da1afc37301e6319407a8caf037e2c9404280f11976087465b83df00ce01ec06a80c100a2104c1db83bb19720cf45f7879506be124461d845103262e3c2e083ad0c4232fc2ff862d147d104e1b980f5195e06fc59280f11976087465b83df01fa03542098c9719360cda209c373037e2c9410e8cb700f603f406080bd0172104c002c3db01e631940788cbb07be03f406a80bd0fde28642778491081a1a9430e86991b8e177c30c872b000a32e45c784a501f6276c61d876f02e5104e028846f08e2119c5a683410ae60f6c744836108d2120c274899286e706fc59280f11976087465b83df15320dcc0df8a99164a03f43db83b700f606fc59280f119760eec65c83c5196a0cf43ca8c3b1276128405c80c1017e087465b806f18ca1f2465783df00ce104c7b18742882711bc238858d180a14b40cd87cf197d01be5928a99007203c465d83df01fa03540dd806f0c5611cc2f886350d361a9c2098cb50c22103428f83b70776192661d8bf3197118460788cbb09de244424883c70bbf035405e872b01361864308441387be0f1420741bf80f603f407580ed153231942398dfb01e232ec03d821d196e03ac07684730bbe32d41ef80fd01aa17842f485eb0cb61ab42078413076e06fa315c45508e20c4c60241bf89de1a0c02b80ed18ca03bc65780f119760f7c03380fd01aa18ac6598649197e06fc2758cb8837f09ac0338ed3037e)) (q (ReplayFast.packedGroup 6 0x3012002c00518ca002465d850103b501366328e3916fa14043d540098002001463281d7001237540028c65035230140048a9902c6376c5c74045867611a2004c009196a0134602806d1532058c5c78451008a0cec44c4045801232d4026806d153230140b18b8f08a200146328045034e30ec0d68cbd164a101465b88a908b6013c65c833d113101b60028c650012395c65a404f8776295a022c005008a3192005c1a90efa120c00583b706b901360028c650352011600081d6801f037464d809a801700e43f584ef03b1002659280dd00020f140048389071e32dc54c823d1a42090c64b8023195e096c19b8fa70bea32fc32d826b052d002659283c5008a0d34202800f009a0024005809319720f4c1998357088600ac00e8793027604b45c7400b95320f1406e800518ca002c79582548013003c54c8b250d020022026c00f153232bc59287b7078a17c434d86a70dba0cdc3228257192e32fc65681f1099e0a141298cb90a4e3812007cb25001e008c027804d192d016638d8c04809b0f1402280dd048632bc19b85f10bee36fc33f86ad0c8a32fc7d38cb707be01a42fe840d08861154021c4ef090d003e0008d2080170f8c1f08cbf142632f2002c001000a2a640058c0502c22ed45c7400b800a2a64005800f1976009e00081e1196a2dcc22a8717047a090c65b8dd5192e32bc592825b0e8d003e005808f000a2a64000823d16fa37541218c97171e2c94657808501b206146048e41196617b438b83251bb232dc65e84e1197e019c0cc871e8017001454c80010016003a00bc001001f2d746f88cbd171e00040f08cb5009230ec0bf8f391baa325c59280d910b632e41218caf1812390465985ed036a055c0ac8fad05c632dc270834b00ce1ce41358cbe8017001454c8001176900160dd807102ce10045c78111000a11d40ac80cf0709001603881bb08e632f40b38b8f0802044406f8cb7000a30ec09c844308a2111465a8f7d007e0cc409a81f700a62c940c0885b06ce0f1465c83b7052a32ea002c071037611cc2708005197a06640b38b8f0802044406f80610002023c0d78b6f16e611f422a800f164a021400581c314960bf42488317195a273426182710d9632fc3548dd907fa32ec4548cb907761032007c08f005e0c5c26b828080172dcc22a8cb7022200e40078cb91452002c65a8737077e3f6a007c08516e611540d7811100c20004514800b196a3a3c3428dbf1b8e37043ac8263145e32ea002c2a70009002e0888a29196a01c47be838f08ea32ec0fb8d12800b00145928071037611cc0b38b8f080204443d98ea908aa32dc27080f703e60cc45108374801317ac2e7400582ce2e3c0298d3e800302e405e80050b0a005c6328001164a03ac54c800902ce14fc5c7805305c900260008b2501d62a640048cbd002e31940788cbb01fa3a2c6fd4001801232f400b8c6501e232ec27883e101fa0354042821d081a1a9435186a91b8e18dc00581d3013600040218039001e325c54c8235195e0a4404f400b804e2e3c00b8c65001602f40c0807a804f03c465d8009197a005c63284f107c203f406a8041030a03d465a802713f2026a013c00b01e232ec06083b707763e8465c4017801232f406080bd017e1f1c07c8b25195e009c5c780170c3e01342328c3b033e060c0828170809b005c2f880bd017e03043e38b2501e62a6401c800b01e232ec06a8eb511fe027465a8cb9076e3e8200bc027171e02f405f80c10f8e2c940798a99001232f400280fd1b7e17942e88163180a046c38d80b108aa32dc05b8737002d009e0058009197a0a0c61d819f000a02f405f80c10f8e2c9404280f3153200e407c8caf01e232ec0048cbd07c203f4455826904ca0eb4659400b8922002c0138c3b009a2c940c0818318ca2e3c07980f900da0164123406d800a12440058027187601345928183171e045400484450279013600480050922009c2228c3b001603b4632817f171e0454658402781e232ec0048cbd07c2001405e82fb19660bfc15381a5195a009c59280eb01de03b454c8caf18ca191c27883270c6e14fc0ea4027800a002c17f8cad01120bec659826f001232f40d28027153203cc0268c64804f03c465d8009197a0f8407e80391c31002e0788cbb001232f400280fd01aa009c592808500da319407980f9153232bc0308039001602dc65b806f016230140a58bf51876119407d809919661ed42f6414b8f6e187a07dc2fb000902c608d84750e3501be00480b7196e32f4002819f0346069461d8c0519660b5c78a400b80da31940798027164a002465e806f0162002c2ac8cb7002f005c65c406f81aa03c465d80fd001232f41f08027164a01b463280f3153203e4657806f01ea32d400284c308aa03ec602815f196609a41af406f8f6e1b22036c027164a03c465d8009197a0f8400280fd01aa02f4278819900de32cc0368c0501ea32d407d84c30d9218345e0837281f7002465e80c108aa116c7338cb681eb0f144fc875880df002465e819901e232ec27881bb004e2c9400280d5017a01bc0e881d3064e32bc07a8a990802046c0ac84750c1e32da037c009197a03c465d80fd1d0618e2013c0f11976002465e83e1000a035405e80eb01de03b454c8caf18ca01842788199004e01b4659832704d2074c31886c70e72130c31e8c3a80db) (ReplayFast.packedGroup 6 0x8b465e8009171e040c0058cb5000a32ec04f80af86fe32da04fc38907be0056519845b0c261a34747400b80122e3c00284eb164a002c1bf8cb7002a32ec00780dd030a060c6328c3b1cae2a6445487990bc20174602859f045a32f202ec1190e3500562758b2500160dfc00a4051990a01e2020ca990082325c00280010ade106c2b48caf197e09ac60e85e90cb618fc7678b24808301842778009171e001402e856f0832106c2b48caf06c2131c65f826b067a32dc78383ed164a1d6c23c84fb18ca32f40cc818510c1003e65d8009171e010400080af013e014465b800f03c232d2007c3df001d014606e8009171e0104002846d08ea32f460280ab0206182c6e386050eb2026c0998cb5076e110c0288e76813f02bc65d80dd00122e3c0208095013e32dc1bf8cb907760f7404d85ed0bee19ec35684110172395c31d8c6509e232f205cc37f197232ec0028cb507a60dac7888cbd096220fa04fccbb00122e3c02083df013e32d4007c3c50712003a04fc09f015f32ec0048b8f0082001454c80af078e01fa057ccbb000a2a643a08cb501ba22a41b2863b197232f479985f10c1a293c055c009171e001422a84751912301203dca99192e00141738cae80170d940058cbb002b0fc41e4805b08f23192005c00b013e2a62005c0dd017232dc1ef8009171e010419e8455000a1f5c03c86210bc217ac34186ad06ea005406a8c0508e232f403d8c65001630ec0cf818302e101ee0048b8f030a13c403d400b88aa0cf465b80b901ba00140048b8f008201e42f586ad07be17843418375002a035460281af08e232f403380850126000400583fd01a602ac13180af1965002e65b83df00ce32fc0028009171e010406e80790bd61ab42f28001001632bc3ec87cf07b612ec41d40d5800a1f5c69983df0a3628cc61d8cbd1b421e5205cc4050002078445440a7810a00245c780050002040c0d1868716d2098c30588931b8e1cac632404380122e3c0c28041000a3014081819500de115405386070266110c05c83b70086050a05ccc0500de06540048b8f000a02e465a83bf028613bc03b40b988aa30141ca8cb70e322f3a03bc00100ed029e0378009171e061406c8005000217c431a872b06220edc27780779cf22c045e8406f80122e3c5e0860b1b8e0f04395406d80122e3c1e580b7164a17c42f98dc7010a0364303860d0c6e01bc61d806d0e2e36a46028455178101be06c8009171e061403b80050ee6110c247406d80122e3c03681b3094a297422a847117823012036ccb700ce00245c78005000232f42708199008a17ec5b48263180a06bc517405b996e0fc4000805b00de2a6438c8421197a01b405c406f80122e3c06f806f0bce18dc06a8185014e2c9206ac3f10002108403bc00509de13ec0e88199197901be0048077171d016e0048b8f000a30ec082817f0326016c54c803b01be035431a86330bca187403c817300de3df206ac05b1532037c0048b8f1876064c0bf83f1000a00040e884ef0841016e61d83f10002108402d80b99d822c9205bc009171e0edc1e580b18e562c92037c4911a2901b6277806d0a023192036c08507d6019c0048b8f000a00040cc80d9030a39c40e882630c6a28bc30681af180a116c5b4405b80122e3c27780050a0231945f8851e808b115422d8b73180900fe0048b8f000a06dc0d681b3180a319461d817f062100e65de8e010c01002601f8009008a32d2004c00100122ed454c805b164a00e406b84ef000a01b465d850109f6319465e819900de32e41f38333077e02c461d80b903aa035405b869a81ab32e41cd839d092200bc0d88cb3064e32bc2b682f71ef502e60028635016f179474c40b18302216a037c009007e0dfc241813880db00fc0008bb5153201b41f083dd197a309465c405b8002366201fc00100122ed454c84ef196e00fc65d88a907be038c0368cb508a2016c1db840d00de1a9a02dc06d196a038c00484ef000a00047678bb3164a0cf42e88cb90bd60eec740403f807e32d45a48b2508a2016c00484fb197a140463280051346285409b83c91876045c65c81810926202201fc0090a02319427d8cbd033200045da8a9901be138465b806709de00141c5803f00f217842f385e50d06167c31b8e8f180a075422a81110f6605643928731064632cc6e0830b107501b600484ef000a01b45de8e011b1501ee06b80050ba201ec2f38cbd0c6e163a04fc00103c1026665f826b195d01fe2e880d71d3d01ee0738005007217442f185e71b8e18dc04d8f330a3e0edc324407181ce001403f40138002004c1348cbf0f7e32ca037ca99000a396a036c001076e0f141408b2480130024247406980020edc1df894d0ad628bc65c404f876e39e2004c0091976013c0048cbb08a232d40368443000a000441b8bb5153200fc5de85e10bc6182433e806906ae32dc00a833319720f6c1bf8c251076115423a8cbd0976053c602406d80020e3c5da8a98809f11441e18cb480130014000800908a2013c73c8421160232f47778b7d1efa123426f8834809f00240008b9480130edc221845103b632d45be8a99000a319406f80091efa0fcc2b4856f197e32bc135848d08aa11b41a38cbd07de0bd423a8c3b0f1e3012004c0df007e001403c85e10bc6182433e806906ae32dc197801507e60e1c22a84750de6)))) (q (q (ReplayFast.packedGroup 6 0x17401f4069801227f422940458a32170200bc0130012011422d80168097012c0f1800b197208d464b81e7195a3d1c12983b70a4e0e7202cc56f0ad2026202bc069180a004c02c800b197201bc02b405988aa116c02c40699c722a640348c3b035e023c06f8009171e00ec0058cb900260f9c0cc808b000a00046fa826301a60fdc65f826b0ade32ba036c475072901a654c8009171e002c65c87af002501661ca8cb680af2d245924043877e07b201fcc790bf5004e65e8f11002600fc02d807f115100fe0098cbd001632e47888cb707ca019c0458009171e00041fa84fb08420edc01f8f7d00da15bc2b48caf197e039413585fb1b8e1cac2ec8b24807f32f41fa84fb000210841db800b19723c4465b833507ca00245c783cf164a061439585ed0cf60e740f0800b0ade15a403d83af1ef5004e65e8009171e0014000804300b22a6401d80df00f2178c6e3801307ea13ec21083b7079e02c2009c00500122e3c65e8059153200ec06f80790bd61ab42f085e500863c4465b8cbb00b62c9402b803f180a0654009403f997a010c02d8b2500ae023465d803f0f8a3c4465b800b19720f9419a800500122e3c02c8a990076037c03c85e10d060ddc2ce85eb0d5a1794033808b0002004c0c981f9032e30ec65981191e261efc16e8cbf0682145c01b81e30b9a041c084857f0859004e046800b19720f94033808b0db2004c65780d5081d016e0048b8f030a003a02cc00103c2010e0058cb91e2232dc19a83e5196a016c1bb80710086037c0728caf0ada08aa021c07107ea002c65c8f11196e0f9419a803f196a01a402c86330c1600245c7806701160014000806d0bf6098c04d8c0502060534021808d01a6203c0d98cb318760c146e64043800200fc03883f5000a00245c78cb50092002c65c8f11196e0f9419a806900b2178c03c8a9900ce022c03685fb04c6026c0218b24813706dc7c24071801632e47888cb707ca0cd401f8cb500d201643528cbb01ce1e72036c193032a0ed2034ccb5001632e47888cb707ca00245c7800509de13ec65d80e7077200e42068a990d4a371c395807e80b700fc0058cb91e2232dc19a83e50d0a36fc353805909de13ec65d80e70772103202cc699001632e4000805b19760fd421083b700b20e6a02dc69906d6016624883db09c500fe7888cb7001632e40048b8f08aa11c439b80a51809002e005803f184a32f2005c00b164a01646328009171e0614007806d00b500fe02c8c650332002c5928009171e061400783f101b20014000837f08aa11d40558c050c1620cc6e384ef016e1082005c03f079632ec02c8c6500d232f427883e101ce0edc00580b31c9d002e00580ae80d3002c6128cb680bb0014393400b80b2319401f83cb19760edc0058cb500e230ec0438193013601a402e80930002098c06981b9196609dc1378cbf0a620a24129409b87120f7c0338a0080e300040348735003e028a034c03f079632ec0058cb507120f7c02c8c6501ce0edc0048b8f000a32f4034819909e20744206817f0d4e30ec6df80450bf9017601f83cb1976002c65a838907be016463280e7076e00245c7800507f60e8465e8069033213c40e8840d02fe1a8c61d859f1496301201fc05918ca002c65a805d197600fc1fc83fb196e32f41c4844f153201c439e403f80ba32ec02c8c65001632d40048b8f013600fc22a846d08e232dc60283df07123a3c052cd35178100fe057803f089e2a6201fc05d1976002c65a809b00b231940048b8f000a2ef42f0861b007e13bc0ad8e55187500fe002805d1976002c65a8bbd0bce18dc1ef80670136016463280e7012600245c78001007e034c13180b918761e5401180a48173021c0c9817f10c1026e02c8c6500ba32ec073800b196a32f42278a99071e01c438a40698c6202cc0578631016601a4002800b196a18d42f28bbd153236fc65e805918ca00242fe80450b3e005e00b8c0480d3002c65a8389015d017602c8c6506ca016a02cc069164a01641f883cb08f1016665d80b9015e00140058cb501362a645de85eb0d5a17940718061017201a4592800100b2301438d805d0352057400f8c3b010e036c0cf819d197a32cc1fd81ef06421d0a06dc3df001632d404980011b82098c06983fd197e09ac1bc8caf01ab0edc7a3405987be02e402c8005001632d404d8a99177a178430485e501c601840008a33197a13f40ad81ef1876098c043819b1b8101660048b8f0202040c02c40b9801632d400280b30bc22ef404d8a98816711540058cb50d0618242fe8cb708da02ac65e409b80d201fe6ea8b2480d3002c65a8009171e02e422a806906ca32dc03f8cbb001e03741e285fd07be0e240c18dbf18761a9c34e81de80ff14041b740698172115404a808500122e3c00280011532035c0348183187601fc1fc834308da11d44498cbd180a098c08181a30d0e0fbc7d38cbe80ff2a6422a800b196a00245c78005196e3df43cc85e10d06182474780b309c22da443a40699532035c0048b8f001632d40248005001e140404d8f7d00d201fa04dc00f017200245c7800b196a01242ae846d076e32f404d8ec5015502e60048b8f017230ec0c1800f0a02123205cc08500122e3c002805d180a040c1168cbd034602e43a8826306fe32dc270845b0d0e035c06d8a99048632ba05cc05d180a) (q (ReplayFast.packedGroup 6 0xfcc1ff8cbb197a0e3c5de80390f8a178425885ee800300540008455149d00060048b8f001e2a6401d8015000a000465d80e3002618ec65e8e250155004e52780148003003c00a80010026010473c4013802a0edc009806d1809004e000801518de2c941f9800b197202d465f83e9001e2a640098c65002e32f427f8022802f003c54c80d700122e3c01d80050346029c5b48c3b0c16060c634400f802e004c632800b00122e3c00280011cae37545928a4307a6003c4148183026230ec41e81a713fa10f200bc0130099005600b8015196e004c632800b197200245c78005005632ec00c8d27153222a401d80e300a100660158cbb002a00245c784ef00323754592800f0306009c61d4019805632ec0058cb9196e0f9454c88a9003100ae0098c650a02004c6328015035200040ec4019802631940058cb900122e3c002803b01c600e403c8cb50bd61ab420683b707761554592401788aa004c63280150012000438d802b023a046c0914015996e004c6328001180a005422d8e4d1979005600a8017001632e465b80190c161a6430c8491005232f42498c3b002631940d38d7d02f900fe20185c30b3500a60098c65035a00047254019801632e465b8c05002e0cd41f2801500122e3c081806701160014519851b18c632f461d8cb3047a325c0238019073a1a6c2e981e711590066000808f0f7e002c17e8f7a802b301465b800b197200245c78005153200ec00c801500521cda00ac019002a00245c78a990076005c6028103001632e465b833507ca019c0098c650116001445485010ad232fc0118cbd034628cc73d860b0c26078c34c868d073a0df42938f7b0a9a1a1c07088a3195d008e0098c65000a000401f83cf00b22c9406b878f03ba30ea00cc0151532005c602800b197232dc1f2801318ca115422d8cbd035a13f400c88a906e217e45c384910b6615a402c8619197e384434f401980122e3c01d800b197232dc1f28005003232ec0718f2c803332dc0098c65001632e400285f9003212441e78619164a1a6c2f285d0802b00245c78a990076005c6028103001632e465b83e5002631940028cb51efa00540218cbd08aa008c65d85f90922186434d85e500f9008e0058cb9000a2ef407185eb0d5a1e7200cc01318ca000401f401780122e3c6028103001632e465b83e50026319400283b7003232ec00b8cb5077e2c9404680231efa005465e87c300aa1982021c0491d1e00a6344868d1a6617ac0548b688047004c0408c64802f301400c8cbb076e32dc0098c6500462c940148016807f13fc580402981ae00245c78103001632e41f2801318ca022c00280010a022c0403b8cbd03460164343402380322d2465d4019876e002c65c801318ca0eec1dc8b250aaa32d200bce571531004e000801900b62c940118cb500260edc76740138032016c592801300c201a2009c013003232ec27880e7001632e41f381990116397c00c805b164a008c65a803f180a010c00b8045197e09ac3998cae802f006402d8b25196e005c6ea88a8802f002c65c83350bca36fc00c8cbb01ce00245c780050052005c5aa8a98808b0cec23a8850808700640098cbb09e2039c0058cb90d4e34a201fc009171e040c0118cb50032004c65d84f101ce002c65c83e7000a1044353860d178228cc22a8a4f196d008e00c805b164a004c65d84f1001632e4002803900d1006602b8cb5002606640058cb900122e3c0028043007e006459283bf0e560ef42f88dc7096218340228bc1196e30141f980ab035e3a3200cc057003232dc0278dd51ef9006602c800b1972015c65a833300122e3c024801307ce066404580050002008c22a8475015630143058d3300c6040c34c85ff00321fd406f8caf15320a6c025404f80b200245c78057196a01240098199001632e4002805d0ef236fc2f28070807f00fc02c800b1972015c65a833300122e3c024801307ce0664002806f164a013c65b805d0ef201146df85e50d320e6c1a8807180f21cdc00b8a98809f002c65c83e700122e3c00280010046115423a80ab180a182c2ab869909de013c1cd406f86660efc39589f30735011602c800b1972004c1f381990116019c02e85fa808700fc0058cb900ae32d4199801300122e3c61d84930b821894350828b077e0d44592830f00d100fe0048b8f00ae32d40248013001632e4002803f187604140bf8493008a04ca01fc057196a004c0cc800b197200245c78005007e13bc1de8b2500de00140048b8f001632e4009819900ae32d401f84ef077a2c940218c051baa01640048b8f00ae32d4024800b1972004c1f38199095e022c0028a9900c237042f28a4b00f23adc2538f7d087e344a021c05900122e3c02b8cb5001632e400983e70332022c00280010206010c3438b2508aa116c65b80239a26008c051405d81b2037c0348b24807f015c65a800b197200245c78005007e033c0d78c050206010c592805d00df037c034cdd5153101760048b8f020601640058cb900260f9c0cc808b000a1a1c22a845b070a32da01fc05900122e3c02b8cb50092002c65c801307ce0664045800500d20174037803f153201846e085e50c1a01e47be83f301560e1201fc03f00fd01be0e281c713790176002805700d2201a01fc05900ae32d40058cb900260f9c0cc808b00122e3c06c8185077e) (ReplayFast.packedGroup 6 0x21c04583d700a63c04003c0af0a8a12743bb4003815602a400183a706b21172001c0830cbe02ac05887070dca1b0436f80a90a4e021c0458085012215ec2be82a1001609443dd800300360d340a8800d000e0ac428a8b21160a1f7c29882fd093e2c8c2da8b1e801b020c054800b04a2006c043808b05ee0f345b282b1186d000e04180a90162002c12880370f760a8400680ad010e022c092811302220adc3ee807d1bb605140518dd509a635ec0608003186a00945368c4d02ca02ea001c111022602a40088003010e14c429983cd15e202d42d384ed06fe1e040538081013e01fc62c8be718ae29bc22d8286813f15dc2bd809f0a49029e053808705a60b6c6188c4f064e312204fc00d010e02045ee8c3d14c630fc6168165013d01fe28e8a6b18662f843788c4a80fb020c0548251006e044c0438085086a2c2c298853305d62c4457883b30f020b4c1bf807f160d002e150857b010602cc05b807d0b7e044c0058036816f02a4041808701160224623853b0226072a03ec0a901060e8c05a800b006e044c0518d7b060202fc03e40b5816e01ea059c57b010602cc05a83cd0016006a05bc0970f4102d60458089193a0ac45d040b3810a022458e82b1000d002e03d80a9010600c4105850d0426083c3c085490015024605586ff1a1e02a404180910b0e10dc3dd821304a2152402a80a9014e01ec04b87a114a617743fc40918156197c15a8125010602c405484530166094401b80b5079a024417b899305d60aac16a848d0a5e1d5a048c0a7010e022c6288f9305fa1ccc04840b5810e021405a82f7161502d604180a904a200dc32f82b5024a02c417b8993086a14cc16a82ea816702ac32f82b5024a114c37f80b30152021404580891666197c05382b5024a114c04180b106ca054468a85bf165a02d40e5803702fa07f40d881a704522cbc5898327165502d604480850b7e292c5798711166a197c15a8177016a2c4c0eb80f30f72287c0b18058816b02240428b2d0cbe1b04043808b1bc602d422d87f10e7502d604280890626091450f40b3815201ec0418087011602241e68b49188e14ec6698f930a0a072c6388781153e04642c98ccf1baa30442ea8aa508b20c4a058c58b053e0ad4092842b04661f52057c087011612743ef40ab815e02c405580b10a8a1d840438629010a06343a440b18d82021c04587d10f963b6400b87de815f150c2a3877e815715143b840a9815214f405485450f0902a63f9807b01521ba438185b0815302a43c0808b0112152c3fc40a98f02029438086e700f6101c04580890fe6142418d89250a55029e3b285450f5902962d8807a8137151402540998962340c214859d06e20ec203dc7b10eba021c04580990fda3b8c31386bf00f61f846f58ef909361e2c3ed8801095e15042d186ef0ffd026604c807b0fc102663d8875d010e021404c86c50c5e062c0e087448133021c0458ed90fa6120c55387da8123339463f832719b1020662d8c410a3a315203fc51d161901f604180d30572021c04485bf188a1f1c07580ef059a0b2c333407b802e1f342a187f680f30734782407786d21f9a038c45f111e0e3c4d8406f81c2099c69d876a80db11fc460406984821322033c4d5153a2ec2031ca1d01a6171c13e857080c30184401881103922072030ca5f0af2217202ec3550cc5016e26f89a90ac6034a02cc43b009500ae01589c680af0cfc22640558a1a087a028c5a505d1013e1fb8948809b04a43c1404b809627444b287a513b9012e4ee89b910f21ef43e085911ac21bfc384870b1a1e1b5c33c8205076e005c4eb804b13b21abc24a85bb061a0b440e4888c8097081400b89d710f2358437f8d0f0e021b0420d84830f8a215c25e85491a0215c41cc83d10e660f52024c24915da10ba022c8891519010e45d8545131101063fd8004807f0cdc0ba8186807b00f406584cd05e229d201ec0cb099a17242c18c2a80771b0c0c740238046236201cc3b7007900d6251802b802e11ea013c46b105900661f6851d1edd005e00b8027003100a64988300804f0ea4062814704f614e40bd81790abe08e44be821a8033005c00c8a2b004e136437e848c804f009c20d8417083a15bc2b480c3062e2ca40bc822112f9009e1ea870d01de2de2011c6931365006600b809307420e9401a84a5004e006401080230ef5009e01a80930b0a0c04011c1b9147200fc2b8841d062e28aa00cca81006a0d242c682a71455005e00b83a9074a00d41a482f3003216347af850e8033005c1d483a1006a0d24177801905e6008c2d28a2a804716041d083a91c6e15c420d848d16fe28aa00cc3390122228c51c82411ebe13740db84db0b51005e17782f7095a10cc21f801707aa0f5c20d841706c6008400c401785ee0bbc00b80a30e1a008420d8417003315a425685870b0612ac55f85c704a60334722401785ee12b4219858305e6107414c401583923b9c2d883030d7a1c22009c31b054e1d8a007c97b08460d3478184f31311002e2c987690a45002655a8abc800b24642a289f08003003c54c8015001632e40458009171e00140008cb5002611540148cbd07ce005c1c78cbb08ea301408181a300b215bc34380e1195d005e0148cbd002600245c7800f153200ec00a80050e7e02aa009c015070a000465a800f153200540058cb9000a))) (q (q (ReplayFast.packedGroup 6 0x168203fc2250382017602e832c80ef10a43298d6700ee3402039c3d91baa132201dc1c1025200ea033c067131d00c6018828c80cf214c4528129139207041a7894280cb005c009405d864e1bb202cc54511c5004604b80110006265a008c007002101265a28e628023000c00a89b511a600444d08d0d0dfe35442a3899b002e004c57f89ae802300444da88d3080e10c402489ab1ac21c2436b887f0a8e07246ae899b1e0a12bc77d80128093120c008c0050022264400880270022254c008800500921bfc687805914aa1bd40dd81cd095e010c45e8547156225ba02cc95d0023001402c80490e02197c3858679002220bc545881f159620c2008c00500921c2c33c86ff0cca1c0432f80111552267c1618f8102c23552008c005009200443804059800a26d442a89e313e901266b08af480370d5400a401380361514009881a80372124009c01513be012400d8129002613bc10b805913820704523866b146a16bc5518baf04d21c0437f870905460a9401c86291aa2185c0b5816d02d20e5c03980750342061c0ba861f0c461884306807f0cda020c0a98369062a12fc78740598092006c09485b10e021c24314865f0a8a1b5430b8127040e00e402c81c111c901660b6816900ea063c0c4809d03362a1c2f640258dd6063a00dc01b0092004c277895b130a070410b8a35051e120c4bc898112d6004c6ef85490402260a00dc049002613bc0fa802512b626144ba81c1042e001425c85af00361c043848a550c52185c53081690336042c5cc8174804b0094501802513de01741018932804b0124002801b1ac21c0401288150a8a245a012ca0f13d9004e00989c10a8a2392009c01313f61514496401393be004c003801b004a012644d854510cd00962c885b10e1619e438486d70e02197c0e48d5714fe0c2c186801505b213e420580250eea01f2012c54504ba11044244013804a22e2004ca911121001e0028009021a1694495831b14e60c6464a8f9f143a15842b182a7002e25f410c898d01420f441ac8013000e1392009cc95054e08fc1d9801303f600da004c003080e043404b8017134e156c3d1836d134226bc00a83710852193451389ab095e105420d8ddf0b961d4c281400380060ae404b895d0542221c2cb8baf1061000e15c84070b2e016408685ad0e1619e400185a31d3a09fc18e80488007165c15c8097080e016408685ad0e1619e438486d70ab6000c43d86b70086377c147832d0382009a001c059021a0ae420380650d2a00542cb85ad0dfe199415082c50e1619e4001841b0919000e74e855b0a4e3d8c1d5828f0486090414d829d00020ca419680090cde012410a8303060e0af406f80030b02093c2e581b71831016615c809700b2229c68487010cbe019c4c840658572025c2cb85ad0e02197c03288a11ee2213a033cf7110a9019615c80971315016615c84070a4e165c18480590b5a34443898ee90dfe1c2c1f781990cca19e4194826b01ca154c33886cd010a021c03282c080b30ae402c83090b2e1c4c77484af03762ac40864059812e0c242cb84070b5a1c4c37f870b1a1e19e402c8b47096a226c136810c80b3165c2d6870b0cf20c24688854f0aa2227c7c08329038a06f43f285970b5a1c0432f80430d7601f2029c2670dd5012e1c48014808314c419c40158e5e012c04d8041002a012c2a1872f0b2216c438586790e121b5c37f8d0f0ece23ec46e885f040a355c53f81c9002e0c3447c86af011613da020c3db0136240a00ac05300b1001605185b10e02197c3588041000a0054033810f117d019e29e8040802b001402080a30a7a22fc507880c800b0104051881300ce2aa400280910029010604f8895008225da04fc09f10f6283c405409f80ce02443fd809e81470434033836d09090106033809100821fec00a8aa8813f010c43d801512b9019e048810d019216c438586790ac63db40338aa900922472033c10d1eda032403380911582158c2d8870b0cf2012450d888680cf032408680910ac63db42d8870b0cf21fec54b8049115e15144ae4063882a156c20d8ddf00ce0a7403140918b46122a016c65d14110076016801d041902061428a7b09a1006618a866d0101000e00180188117000c39640898006397a043c0031f29021600186028107000c2ff40818006379203fc0030ba501f60018db080f728dc506405380a61d3c103820307b61e6c38586790e12185c46e885f0252070411288390659014e3a7854500f6014c38084831a1a1f1203dc3db00f625a44b0854312be0aec784801712c501ee03d8d610e020aec36a407b87b6274c09682ec80a71b54094885e80a31444030403f86b61eea012c5451301006e4e18a071096261c00d89ff039a227409486e105da097449a401b930e281c42585d70b5e1c04384870b0c52197c30b8679113a3dc40e08129024e28d40b4832b148e06841348315007219a430e8dc7007d004609687fc801b2e4415f8259193d002e1fa8aaa800f158c108822f00a1000e03d80030e0216c2001c0a500061d842a287968007000c00385450a861db2003c77f0a8e1f2a001c0ab015202140448003000e0d6c1cf86f909d608ec59640078156197c00181ff056e0494159857d1e02001a001c0ab0152197c001835b1042002c1d480078d82021c04580068017197c1ad88210d82) (ReplayFast.packedGroup 6 0xf62a2805c802b0e4c00a403b8722005201cc38b002900ce1c68014806301d400a402f86e20052009c3a9002500b621c801280530014006401f82621aca00bc0370392009a005c00b002e014a005c00b003e014c2e1803d063a0c7c4be857114720a744db401f8016007c2e2858100060bbc2ee401f8ab6000a00ec3530029002e0058e430005002e005804105d5002e0058013008200b4001855b049200e413f80290b06160451e825100ae14d4254839907f613940db80150002141c017801f068a007404c8046805f010c04c8044803f00040118203054200ac37d800e8017002c016855b049209fc2c080c6801706cc0be82af0066023c0168d31007608fc2de88811222007c005870c803f06cc0be801f005e023c01685c7006228f2020c92b000500ee0be8d0b023e00ea01ec0010a8a008201dcd4d0b1900e668285dd0b021434111402d8006115c02f803d00260004031803b007224ac01f84290082080c02b8c6d0059018e2ad841b00c6160429a84cb0746118c26a8bb10356172a031ce9d00c501a601d8203007d019e204801480bf150c000c00100cd0176000806c80b7000403d405980022832011c0010045015e000886c80ab000423f405380021c12027c0010f0d011e00089a4808b00044bf40418002267201fc001122500ee0008970807300044f24037800221c201ac001123d00ae000893c804f000447740258002253a010c0010f19007600089ac8023000446c400f800224a2006c001118100260948498800f0aac0b7804c800b00042a280668007252c000c005021a005400484a3001a0e040ed800f00220d6c0008a79000628b42738c8b01820822001c009001a0e04007810d00220f242b780068003000c62e80391baa23d41188b1518e6014c0004011800a04340ed84a3002a1eac5d2807316fa2412007c005021a128c0078ba5001e00340ed8009070216c438586790e121b5c3808015048a0904493805f080a1eac09284f900ee097449b400f801a076c002810d094600441ad800f01260f242758245048203fc246845100ae016c2d3801d07520e8c35c8155055605dc240401d800a00d4086400f8482001e004800d021a005c0038013070216c438486d70dfe343c3808629004e003c1ea840509f2010c49b89c50076227a007c003021a005c002835b094600440468145041215c459388fd1f4e01542468a45006d003608680050836003c010835b001a0f543868f93017a0072006c0050006043400884a31eda00841ad8827001a1d5c02780150012003c2d886ff1aa21c0431484eb000e005c015801300aa14c4296805913d200fc16a82cf060205bc089817714720914163886b117a1fa447440218006043400284a30022003c006875710a2106c15c801507b2301c6ea806900e2001c015822f0b560204293806b04ce1dac0f286410c86371432b824d0d2e03a412e8296801b0434007841b002a0034603837f00e500360068005021a0d6c007841b1a4202f4079801d9562001c00b8448801b0014001810d0022003c25183831eda0d6c41380150012106c27785b10dfe354401c804508a2015c5eb8007002e011c0098059003a015401b8021098a13f409183d50ace14dc14e841f048e0104097800d105607a2010c10d002e106c5588a37036e112200ec10d08362814015870c80070014001850b002216c437f8d0f003a08ec11382370906009401082a903e20ab4170890104c2377c0688549060616e402e40258476000c00880050906089c23084a8800700440ff823b044e16c438486d70012000c443886b113e151c4488007002e229c00980791015000e2d887010e1619e403b80010cbe002401282b3025215dc03f8003109901fe004881e800704a42d887010cbe07ac38586790e121b5c3148003001220c46ab8a7f0392357412f829309f20f846c28ee0804b16c438586790e121b5c004800512ba22f4139804313162a5c2a3832b17a61adc4b783031322048432a802480ef197c3148009056e21ec4ae88bd04e6010c38e8a4880bb00244e54059909e211c57f8854804f0024426889710a9003e24180058012003c48d85b1112a1c0431489bf000a00ec422400f80123e1c2ba8005801200142c8887b12ee22f40138f870d6a3bd40098d61152e151c380896f0d6235a4225800f088d001600280091321009625a80128033129c00940098012025c2a28025003201dc009401980a216c438586790e121b5c30b82b9000e3c1447880191049009600480510a8616c438586790e0218a42a288e710d22074195832d04d2010c09480250da900667798f8b125e073403c80e904d21d540b581a509660062004c00700b2120c03f80130b621c04358805d0a860024479842719a9017603f801301060edc2a285b10e1619e4380865f0c52333433a8aa9102e22d40e082b700ba0caa041c54510c6200c507885880ff016409f816f0906005c2d887010c52150c479872319aa00240958a6080b3016403bc017021901660098545010604340098015076e16c429e807f00b2219403b887280ff209403b881880b314f42d8870102521b5403f805900ee23c203fc5b10e1619e4380862900fd01de37f8d511a1e1c043608857097a01dc13b8d72810715142d8870b0cf21bfc6878859115e230c45b80270382215c459832d0a92)) (q (ReplayFast.packedGroup 4 0xec00a84bf098209d40718088801b002c0008545006a00940158009001e00042a28037002e007c01440098052002400580010022151401b8025004e176c02c4009800e2ffc00380290b4e00140048027006a00dc00088150c2a19cc153805903820cac1818efd028205a2004c027006a00dc15380590382000440a86150ce60cac181805902d2050434840078906001c1758009086208f402482ad03b611dc02d40098012001c175848303b6014462e8001000e0bac0ed8051003201a4251800d007a2dc2006c2c9174a003200cc0670059002602980090002001c005841b00b2076c175805118ba008c2a28029004e015401588230049002600384830011003617581db00a231ec63e804b007200245be8a7880130bac0ed80511901001e2418029000e04942188005059207dc00480610b4e012415c81db18be31ec1178241048a319c63a806f14f90026015805900c200dc2d384310092000400e803f03b6144c36a8ba50c2a1b4c630816d00662a52003c0010a8a002c0128483001a00ac010803700c2001c033803f000610ac218823300b21ae4155816f0012013400c862f095e1b6c27a4007806e0034241802b004210c402c8a950006014c3698233085618a400386b8805b1514015401980260062008c0010a8a004200cc02d0031) (ReplayFast.packedGroup 3 0x14c00080170006001401b40038006002c03280110002001c0028025005612dc3688652800f002400380148007000c00580190012001c002800f000a009c02c803700ba070402780110002166402b85070836004c30a86730dc605b40b4832b065a1484018814906160032009c6290d82063c04a83d50732125c00940198002151401240178a8a009a00ac545001d00460048001000e1514007802f00ad00260048052801b153c03e4009801a13bc00580010a8a0edc01a804f004a006c0048037001e00a42cc8a59102a15ec34786e300ae00bc21285250a42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27933 : (runProg 6 (evenMask 217) (s27933,get4 s27933 0) p27933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s27933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4731 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R Z5824 u114 114),Z873,Z873⟩,⟨(R u71 Z2022 71),(R Z7205 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4962 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),Z6787,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,(R Z7448 u28 28),Z2241,Z2241⟩,Z3641⟩,⟨⟨Z387,(R (R (R Z5256 u86 86) u100 100) u124 124),Z387,Z387⟩,⟨(R (R u93 Z1499 93) u125 125),Z6914,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u108 Z2498 108),Z3859⟩,⟨⟨Z654,(R (R Z5391 u90 90) u114 114),Z654,Z654⟩,⟨(R (R Z1814 u100 100) u115 115),Z7083,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u121 Z2955 121),(R (R Z4235 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4780 u76 76) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),Z6720,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2078 u100 100),Z7258,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3446⟩,⟨⟨Z286,(R (R (R Z5042 u78 78) u114 114) u115 115),Z286,Z286⟩,⟨(R u57 Z1239 57),Z6818,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z7522 u28 28),Z2332,Z2332⟩,Z3670⟩,⟨⟨(R u65 Z431 65),(R Z5276 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,Z6953,Z1597,Z1597⟩,(R Z2634 u52 52),Z3939⟩,⟨⟨(R u7 Z722 7),(R Z5475 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,Z7112,Z1899,Z1899⟩,(R u57 Z3034 57),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4853 u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6743,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2128 121),Z7329,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5206 u86 86) u90 90) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),Z6849,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2420,Z7605,Z2420,Z2420⟩,Z3735⟩,⟨⟨Z493,(R (R Z5299 u86 86) u114 114),Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z6995 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z770,(R (R Z5626 u96 96) u114 114),Z770,Z770⟩,⟨(R u54 Z1934 54),Z7145,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3256,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4926 u78 78) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1095 54),Z6764,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2212 u44 44),Z7404,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3566⟩,⟨⟨(R u7 Z340 7),(R (R Z5237 u86 86) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z6893,Z1389,Z1389⟩,⟨Z2446,Z7709,Z2446,Z2446⟩,Z3784⟩,⟨⟨Z547,(R (R Z5353 u90 90) u100 100),Z547,Z547⟩,⟨(R (R Z1761 u100 100) u114 114),Z7055,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u120 Z2859 120),(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5701 u100 100) u115 115),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u7 Z1986 7),Z7181,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4743 u76 76) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R Z5839 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2041,Z7220,Z2041,Z2041⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4987 u78 78) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z6794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z7463,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3647⟩,⟨⟨(R u1 Z396 1),(R Z5260 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1560,Z6920,Z1560,Z1560⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5397 u90 90) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1819,Z7090,Z1819,Z1819⟩,(R u121 Z2962 121),(R (R Z4246 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4788 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),Z6725,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2095 57),Z7271,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3452⟩,⟨⟨(R u7 Z304 7),(R (R Z5047 u78 78) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z6829 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7541,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3692⟩,⟨⟨Z452,(R (R Z5283 u86 86) u124 124),Z452,Z452⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6965,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2735,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z5483 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1905,Z7122,Z1905,Z1905⟩,(R (R Z3069 u115 115) u124 124),(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4877 u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z6749,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7343 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3506⟩,⟨⟨(R u71 Z328 71),(R Z5211 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z6864,Z1369,Z1369⟩,⟨Z2427,(R Z7633 u28 28),Z2427,Z2427⟩,Z3753⟩,⟨⟨Z500,(R (R Z5306 u86 86) u115 115),Z500,Z500⟩,⟨(R u65 Z1703 65),Z7038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨Z774,(R (R (R Z5641 u96 96) u114 114) u124 124),Z774,Z774⟩,⟨Z1951,Z7151,Z1951,Z1951⟩,(R (R Z3260 u125 125) u128 128),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4930 u78 78) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z6771,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2217 108),Z7416,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3608⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5241 u86 86) u96 96) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z6898,Z1393,Z1393⟩,⟨Z2451,(R Z7742 u28 28),Z2451,Z2451⟩,Z3805⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5362 u90 90) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1767,Z7068,Z1767,Z1767⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4206 u86 86) u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5741 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z7188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,(R Z4654 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4771 u76 76) u86 86) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,(R Z5871 u124 124),Z928,Z928⟩,⟨(R Z2054 u56 56),Z7232,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5006 u78 78) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,Z6799,Z1184,Z1184⟩,⟨Z2295,Z7469,Z2295,Z2295⟩,Z3654⟩,⟨⟨(R u65 Z415 65),(R Z5264 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1577 u29 29),Z6931,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u54 Z2567 54),Z3875⟩,⟨⟨Z705,(R (R Z5407 u90 90) u114 114),Z705,Z705⟩,⟨(R (R Z1839 u44 44) u52 52),Z7099,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z3019 57),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4832 u76 76) u96 96) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6734,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2112 121),(R Z7297 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3469⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1296,(R Z6839 u28 28),Z1296,Z1296⟩,⟨Z2402,Z7581,Z2402,Z2402⟩,Z3708⟩,⟨⟨Z459,(R Z5288 u86 86),Z459,Z459⟩,⟨(R u1 Z1663 1),Z6975,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2761,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5495 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,(R Z7129 u28 28),Z1921,Z1921⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4890 u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),Z6753,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 Z2177 108),(R Z7356 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5215 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z6885,Z1375,Z1375⟩,⟨Z2434,Z7668,Z2434,Z2434⟩,Z3758⟩,⟨⟨Z518,(R Z5316 u90 90),Z518,Z518⟩,⟨Z1723,Z7042,Z1723,Z1723⟩,Z2843,(R Z4086 u78 78)⟩,⟨⟨Z780,(R (R Z5666 u100 100) u114 114),Z780,Z780⟩,⟨(R (R Z1971 u110 110) u118 118),Z7157,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3319,(R Z4567 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4935 u78 78) u86 86) u124 124),Z141,Z141⟩,⟨(R u7 Z1145 7),Z6779,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2222 108),Z7428,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),(R (R Z5246 u86 86) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),Z6904,(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨Z2463,(R Z7749 u28 28),Z2463,Z2463⟩,Z3824⟩,⟨⟨(R Z620 u29 29),(R (R Z5371 u90 90) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1773,(R Z7072 u28 28),Z1773,Z1773⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4215 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5768 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z7193,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375,(R (R Z4675 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4775 u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z6716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u120 Z2064 120),(R Z7250 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3439⟩,⟨⟨Z268,(R Z5025 u78 78),Z268,Z268⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6808 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7494,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),(R Z5270 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1591 93),Z6940,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2626,(R Z3899 u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5439 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z7106,Z1871,Z1871⟩,(R u57 Z3030 57),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z6739,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2121 121),Z7320,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3475⟩,⟨⟨(R u71 Z318 71),(R (R Z5200 u86 86) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z6843 u28 28),Z1341,Z1341⟩,⟨Z2409,(R Z7591 u28 28),Z2409,Z2409⟩,Z3716⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5293 u86 86) u115 115),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1675 1),Z6984,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2769 u118 118) u125 125),(R Z4018 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5592 u96 96) u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R Z7134 u28 28),Z1925,Z1925⟩,(R (R Z3233 u61 61) u64 64),(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z6758,Z1082,Z1082⟩,⟨Z2204,Z7391,Z2204,Z2204⟩,Z3548⟩,⟨⟨(R u7 Z336 7),(R (R Z5220 u86 86) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,⟨Z2439,(R Z7691 u28 28),Z2439,Z2439⟩,Z3763⟩,⟨⟨(R Z541 u76 76),(R (R Z5341 u90 90) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1743,Z7047,Z1743,Z1743⟩,Z2851,(R Z4106 u78 78)⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5687 u100 100) u114 114),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7166,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3328,(R Z4614 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z4944 u78 78) u90 90),Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z6783 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z7439,Z2226,Z2226⟩,Z3619⟩,⟨⟨(R u71 Z368 71),(R (R Z5250 u86 86) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1484 93),Z6909,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7760 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u93 Z641 93),(R Z5382 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1789,Z7077,Z1789,Z1789⟩,(R u57 Z2945 57),(R Z4227 u86 86)⟩,⟨⟨(R u65 Z854 65),(R Z5803 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7199,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382,(R Z4691 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z5826 u114 114) u124 124),Z882,Z882⟩,⟨(R u71 Z2023 71),Z7210,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨Z194,(R (R (R Z4979 u78 78) u96 96) u100 100),Z194,Z194⟩,⟨(R u71 Z1169 71),Z6788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2269 108),(R Z7450 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3642⟩,⟨⟨(R u1 Z389 1),(R (R Z5257 u86 86) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6916,Z1553,Z1553⟩,(R (R Z2504 u110 110) u128 128),Z3860⟩,⟨⟨Z657,(R (R Z5392 u90 90) u115 115),Z657,Z657⟩,⟨(R (R Z1815 u100 100) u115 115),Z7084,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u121 Z2956 121),(R Z4237 u86 86)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4782 u76 76) u86 86) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u115 115),(R Z6721 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2083,Z7262,Z2083,Z2083⟩,Z3447⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5043 u78 78) u114 114),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1244 57),(R Z6819 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,(R Z7524 u28 28),Z2334,Z2334⟩,Z3689⟩,⟨⟨Z436,(R Z5278 u86 86),Z436,Z436⟩,⟨Z1598,Z6958,Z1598,Z1598⟩,(R Z2635 u52 52),Z3947⟩,⟨⟨(R u7 Z723 7),(R Z5476 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1900,(R Z7118 u28 28),Z1900,Z1900⟩,(R u121 Z3056 121),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4860 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6745,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2136,Z7332,Z2136,Z2136⟩,Z3501⟩,⟨⟨(R u71 Z324 71),(R (R Z5207 u86 86) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z6856,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z7607,Z2423,Z2423⟩,Z3737⟩,⟨⟨Z496,(R (R (R Z5301 u86 86) u114 114) u124 124),Z496,Z496⟩,⟨(R u65 Z1698 65),(R Z6996 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z771,(R Z5631 u96 96),Z771,Z771⟩,⟨(R u54 Z1936 54),Z7146,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3257,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4927 u78 78) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z6766,Z1129,Z1129⟩,⟨(R Z2213 u44 44),Z7406,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3570⟩,⟨⟨(R u7 Z341 7),(R (R Z5238 u86 86) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z6894,Z1390,Z1390⟩,⟨Z2448,Z7713,Z2448,Z2448⟩,Z3786⟩,⟨⟨Z548,(R (R Z5355 u90 90) u100 100),Z548,Z548⟩,⟨(R (R Z1762 u100 100) u114 114),Z7061,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u120 Z2860 120),(R (R Z4202 u86 86) u96 96)⟩,⟨⟨Z811,(R Z5711 u114 114),Z811,Z811⟩,⟨(R u7 Z1987 7),Z7182,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4745 u76 76) u78 78) u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2048,Z7222,Z2048,Z2048⟩,Z3424⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4992 u78 78) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z6795,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z7465,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5261 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R Z6922 u28 28),Z1562,Z1562⟩,(R u121 Z2550 121),Z3864⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5403 u90 90) u114 114) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1822,Z7095,Z1822,Z1822⟩,(R u121 Z2963 121),(R (R Z4247 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4791 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6731,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u57 Z2097 57),Z7273,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3454⟩,⟨⟨(R u7 Z306 7),(R Z5053 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6831,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7547,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3694⟩,⟨⟨Z453,(R Z5284 u86 86),Z453,Z453⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6971,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2745 u61 61),(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u71 Z739 71),(R Z5488 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,Z7123,Z1914,Z1914⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4882 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z6750,Z1046,Z1046⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7346,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3517⟩,⟨⟨(R u71 Z329 71),(R Z5212 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z6866,Z1372,Z1372⟩,⟨Z2428,(R Z7644 u28 28),Z2428,Z2428⟩,Z3754⟩,⟨⟨Z503,(R (R Z5308 u86 86) u124 124),Z503,Z503⟩,⟨(R u65 Z1704 65),Z7039,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2836,(R Z4062 u78 78)⟩,⟨⟨Z775,(R (R Z5642 u96 96) u114 114),Z775,Z775⟩,⟨Z1954,Z7152,Z1954,Z1954⟩,(R (R Z3261 u125 125) u128 128),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4931 u78 78) u86 86) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z6772,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2219 108),Z7418,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3609⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5242 u86 86) u96 96) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6900,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2452,(R Z7743 u28 28),Z2452,Z2452⟩,Z3818⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5365 u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1768,Z7069,Z1768,Z1768⟩,(R u120 (R u116 Z2911 116) 120),(R Z4209 u86 86)⟩,⟨⟨(R u1 Z825 1),(R Z5742 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),Z7189,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359,(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4772 u76 76) u86 86) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z6713,Z932,Z932⟩,⟨(R Z2055 u56 56),Z7240,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5013 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,Z6801,Z1196,Z1196⟩,⟨Z2310,Z7471,Z2310,Z2310⟩,Z3656⟩,⟨⟨(R u65 Z418 65),(R (R Z5266 u86 86) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1578,Z6934,Z1578,Z1578⟩,(R u54 Z2579 54),Z3880⟩,⟨⟨(R u7 Z707 7),(R (R Z5408 u90 90) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7100,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z3020 57),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4839 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),Z6735,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2115 121),Z7300,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3470⟩,⟨⟨(R u7 Z315 7),(R (R Z5197 u86 86) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6840 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2403,(R Z7588 u28 28),Z2403,Z2403⟩,Z3710⟩,⟨⟨Z462,(R (R Z5290 u86 86) u124 124),Z462,Z462⟩,⟨(R u1 Z1666 1),Z6976,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2764,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5497 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1922,(R Z7130 u28 28),Z1922,Z1922⟩,Z3211,(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z6754 u28 28),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7378,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3545⟩,⟨⟨(R u71 Z333 71),(R (R Z5216 u86 86) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z6886,Z1376,Z1376⟩,⟨Z2435,Z7673,Z2435,Z2435⟩,Z3759⟩,⟨⟨Z519,(R (R Z5321 u90 90) u114 114),Z519,Z519⟩,⟨Z1724,(R Z7043 u28 28),Z1724,Z1724⟩,(R Z2848 u56 56),(R Z4094 u78 78)⟩,⟨⟨Z782,(R Z5671 u100 100),Z782,Z782⟩,⟨(R Z1973 u118 118),Z7158,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3321,(R Z4583 u124 124)⟩⟩,⟨⟨⟨Z156,(R (R Z4936 u78 78) u86 86),Z156,Z156⟩,⟨(R u7 Z1146 7),Z6780,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2223 108),(R Z7434 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3615⟩,⟨⟨(R u71 Z365 71),(R (R Z5247 u86 86) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 (R u93 Z1478 93) 94),Z6905,(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7751 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3825⟩,⟨⟨Z621,(R Z5372 u90 90),Z621,Z621⟩,⟨Z1779,Z7074,Z1779,Z1779⟩,(R u57 Z2939 57),(R Z4218 u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z5775 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),Z7194,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3376,(R Z4679 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4776 u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z6717,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u120 Z2070 120),(R Z7252 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3441⟩,⟨⟨Z269,(R (R Z5030 u78 78) u114 114),Z269,Z269⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6810,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7502 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨(R u65 Z427 65),(R (R Z5271 u86 86) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1592 93),Z6941,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2629,Z3915⟩,⟨⟨(R u7 Z716 7),(R Z5458 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,Z7107,Z1893,Z1893⟩,(R u57 Z3031 57),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4848 u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6740,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2123 121),(R Z7322 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3489⟩,⟨⟨(R u71 Z319 71),(R (R Z5201 u86 86) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R Z6845 u28 28),Z1355,Z1355⟩,⟨Z2411,(R Z7592 u28 28),Z2411,Z2411⟩,Z3719⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5294 u86 86),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z6985,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4019 u76 76)⟩,⟨⟨Z758,(R (R Z5602 u96 96) u114 114),Z758,Z758⟩,⟨Z1928,(R Z7136 u28 28),Z1928,Z1928⟩,(R (R Z3234 u61 61) u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4922 u78 78) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z6759,Z1088,Z1088⟩,⟨Z2207,Z7396,Z2207,Z2207⟩,Z3550⟩,⟨⟨(R u7 Z337 7),(R Z5221 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,Z6890,Z1385,Z1385⟩,⟨Z2440,(R Z7692 u28 28),Z2440,Z2440⟩,Z3764⟩,⟨⟨(R Z543 u76 76),(R (R Z5344 u90 90) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1756,Z7048,Z1756,Z1756⟩,(R u120 Z2853 120),(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z5693 u100 100) u114 114) u115 115),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1977,Z7173,Z1977,Z1977⟩,Z3333,(R Z4615 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4946 u78 78) u90 90) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),Z6784,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,(R Z7445 u28 28),Z2233,Z2233⟩,Z3620⟩,⟨⟨(R u71 Z369 71),(R (R Z5251 u86 86) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1485 93),Z6910,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2485 108),(R Z7762 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3840⟩,⟨⟨(R u93 Z644 93),(R (R Z5384 u90 90) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1790,Z7079,Z1790,Z1790⟩,(R u57 Z2946 57),(R (R Z4229 u86 86) u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z5817 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),Z7202,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384,(R (R Z4702 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z5831 u115 115),Z883,Z883⟩,⟨Z2030,(R Z7217 u28 28),Z2030,Z2030⟩,Z3413⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4982 u78 78) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z6790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7454,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3644⟩,⟨⟨(R u1 Z392 1),(R Z5258 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,Z6918,Z1558,Z1558⟩,Z2507,Z3861⟩,⟨⟨Z663,(R (R Z5395 u90 90) u124 124),Z663,Z663⟩,⟨(R (R Z1816 u100 100) u115 115),Z7087,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u121 Z2957 121),(R Z4239 u86 86)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4783 u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),Z6722,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2086 57),Z7265,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3449⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5045 u78 78) u114 114) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1245 57),Z6823,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,(R Z7526 u28 28),Z2336,Z2336⟩,Z3690⟩,⟨⟨Z440,(R (R Z5279 u86 86) u114 114),Z440,Z440⟩,⟨(R Z1604 u96 96),(R Z6961 u28 28),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2637 u52 52),Z3971⟩,⟨⟨(R u7 Z725 7),(R Z5479 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1902,Z7120,Z1902,Z1902⟩,(R u121 Z3057 121),(R (R Z4422 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4862 u76 76) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6747,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7333 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u71 Z326 71),(R (R Z5209 u86 86) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),Z6860,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2425,Z7609,Z2425,Z2425⟩,Z3741⟩,⟨⟨Z497,(R (R Z5302 u86 86) u114 114),Z497,Z497⟩,⟨(R u65 Z1700 65),Z7002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z772,(R (R Z5632 u96 96) u114 114),Z772,Z772⟩,⟨Z1937,Z7147,Z1937,Z1937⟩,(R (R Z3258 u125 125) u128 128),(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4928 u78 78) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z6767,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2214 u44 44),(R Z7413 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3572⟩,⟨⟨(R u7 Z342 7),(R (R Z5239 u86 86) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z6895,Z1391,Z1391⟩,⟨Z2449,(R Z7735 u28 28),Z2449,Z2449⟩,Z3789⟩,⟨⟨Z551,(R (R (R Z5357 u90 90) u100 100) u114 114),Z551,Z551⟩,⟨(R (R Z1764 u100 100) u114 114),Z7062,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2866,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5723 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z7185,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353,(R Z4649 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4747 u76 76) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5858 u114 114) u124 124),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2052,Z7227,Z2052,Z2052⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z6796 u28 28),Z1177,Z1177⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z7467,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3651⟩,⟨⟨(R u1 Z401 1),(R (R Z5262 u86 86) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1563,Z6925,Z1563,Z1563⟩,(R u121 Z2551 121),Z3866⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5404 u90 90) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,Z7096,Z1825,Z1825⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4248 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),Z6732,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2099 57),Z7294,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3456⟩,⟨⟨(R u7 Z308 7),(R (R Z5193 u86 86) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6832,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7568 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3696⟩,⟨⟨Z456,(R Z5285 u86 86),Z456,Z456⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2757,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z5492 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,Z7127,Z1919,Z1919⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4883 u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),Z6751,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 Z2164 108),Z7347,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3519⟩,⟨⟨(R u71 Z330 71),(R Z5213 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6868,Z1373,Z1373⟩,⟨Z2430,Z7662,Z2430,Z2430⟩,Z3756⟩,⟨⟨Z514,(R Z5309 u86 86),Z514,Z514⟩,⟨Z1712,Z7040,Z1712,Z1712⟩,Z2838,(R (R Z4070 u78 78) u96 96)⟩,⟨⟨Z777,(R Z5649 u96 96),Z777,Z777⟩,⟨Z1957,Z7153,Z1957,Z1957⟩,Z3317,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4932 u78 78) u86 86) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z6773,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2220 108),Z7420,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3611⟩,⟨⟨(R u71 Z362 71),(R (R Z5243 u86 86) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 (R u93 Z1474 93) 94),Z6902,(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,⟨Z2453,(R Z7747 u28 28),Z2453,Z2453⟩,Z3822⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5366 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1770,Z7070,Z1770,Z1770⟩,(R u120 Z2914 120),(R Z4211 u86 86)⟩,⟨⟨(R u1 Z827 1),(R Z5762 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),Z7191,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4773 u76 76) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z6714,Z935,Z935⟩,⟨Z2058,Z7243,Z2058,Z2058⟩,Z3433⟩,⟨⟨Z247,(R (R Z5015 u78 78) u114 114),Z247,Z247⟩,⟨(R Z1203 u20 20),Z6806,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,Z7474,Z2313,Z2313⟩,Z3658⟩,⟨⟨(R u65 Z421 65),(R Z5267 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u29 29),(R Z6936 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R (R Z2584 u52 52) u58 58),Z3881⟩,⟨⟨(R u7 Z710 7),(R (R Z5413 u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7101,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z3021 57),(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4841 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z6737,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2117 121),Z7301,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3471⟩,⟨⟨(R u7 Z316 7),(R (R Z5198 u86 86) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6841 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z7589 u28 28),Z2404,Z2404⟩,Z3713⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5291 u86 86),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6977,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2766 u118 118) u125 125),(R Z4010 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5498 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,(R Z7131 u28 28),Z1923,Z1923⟩,Z3231,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4893 u76 76) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z6756,Z1077,Z1077⟩,⟨Z2189,Z7380,Z2189,Z2189⟩,Z3546⟩,⟨⟨Z334,(R (R Z5217 u86 86) u115 115),Z334,Z334⟩,⟨Z1377,Z6887,Z1377,Z1377⟩,⟨Z2437,(R Z7689 u28 28),Z2437,Z2437⟩,Z3760⟩,⟨⟨Z535,(R (R Z5325 u90 90) u124 124),Z535,Z535⟩,⟨Z1726,Z7045,Z1726,Z1726⟩,(R Z2849 u56 56),(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z783,(R (R Z5674 u100 100) u114 114),Z783,Z783⟩,⟨(R (R Z1974 u110 110) u118 118),Z7162,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3323,Z4590⟩⟩,⟨⟨⟨Z159,(R (R (R Z4940 u78 78) u90 90) u100 100),Z159,Z159⟩,⟨(R u7 Z1148 7),Z6781,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2224 108),Z7436,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3616⟩,⟨⟨(R u71 Z366 71),(R (R Z5248 u86 86) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 (R u93 Z1479 93) 94),Z6906,(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7753 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R Z625 u29 29),(R Z5374 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1787,Z7075,Z1787,Z1787⟩,(R u57 Z2940 57),(R Z4221 u86 86)⟩,⟨⟨(R u65 Z847 65),(R Z5778 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),Z7195,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378,(R (R Z4686 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4777 u76 76) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z6718,Z943,Z943⟩,⟨(R u120 Z2072 120),(R Z7254 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3443⟩,⟨⟨Z270,(R Z5035 u78 78),Z270,Z270⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6811,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7506,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3666⟩,⟨⟨(R u65 Z428 65),(R Z5273 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1594 93),Z6947,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2632,(R Z3927 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5462 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R Z7108 u28 28),Z1894,Z1894⟩,(R u57 Z3032 57),Z4334⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4849 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6741,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2125 121),Z7324,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3491⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5202 u86 86) u90 90) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z6847 u28 28),Z1358,Z1358⟩,⟨Z2413,(R Z7594 u28 28),Z2413,Z2413⟩,Z3722⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5296 u86 86) u124 124),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z6993 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4022 u76 76)⟩,⟨⟨Z761,(R Z5610 u96 96),Z761,Z761⟩,⟨(R u54 Z1930 54),Z7138,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3254,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1089 54),Z6761,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2209,(R Z7401 u28 28),Z2209,Z2209⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z6891 u28 28),Z1386,Z1386⟩,⟨Z2443,Z7705,Z2443,Z2443⟩,Z3775⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5346 u90 90) u96 96) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7050,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u120 Z2854 120),(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),Z7175,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,Z4618⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4953 u78 78) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1163 71),Z6785,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2234,(R Z7446 u28 28),Z2234,Z2234⟩,Z3633⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1487 93),Z6911,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2487 108),Z7777,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3854⟩,⟨⟨(R Z647 u78 78),(R Z5386 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1791,Z7081,Z1791,Z1791⟩,(R u57 Z2947 57),(R (R Z4230 u86 86) u114 114)⟩,⟨⟨Z859,(R Z5818 u115 115),Z859,Z859⟩,⟨(R u71 Z2019 71),Z7203,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385,(R Z4706 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4741 u76 76) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5837 u124 124),Z884,Z884⟩,⟨Z2035,Z7219,Z2035,Z2035⟩,Z3415⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4985 u78 78) u96 96) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z6793,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7461,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3645⟩,⟨⟨(R u1 Z395 1),(R Z5259 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1559,Z6919,Z1559,Z1559⟩,(R u57 Z2509 57),Z3862⟩,⟨⟨(R Z673 u30 30),(R Z5396 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1817 u115 115),Z7088,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u121 Z2961 121),(R (R Z4245 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6724,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2089 57),Z7267,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3451⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5046 u78 78) u114 114),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6824,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7539,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3691⟩,⟨⟨Z446,(R Z5281 u86 86),Z446,Z446⟩,⟨Z1614,Z6964,Z1614,Z1614⟩,Z2719,(R (R Z3973 u76 76) u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z5482 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1903,Z7121,Z1903,Z1903⟩,(R u121 Z3060 121),(R (R Z4423 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4870 u76 76) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z6748,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7337,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3505⟩,⟨⟨(R u71 Z327 71),(R (R Z5210 u86 86) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),Z6862,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2426,Z7613,Z2426,Z2426⟩,Z3750⟩,⟨⟨Z499,(R (R (R Z5305 u86 86) u115 115) u124 124),Z499,Z499⟩,⟨(R u65 Z1701 65),Z7017,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4046 u76 76)⟩,⟨⟨Z773,(R (R Z5639 u96 96) u114 114),Z773,Z773⟩,⟨(R u54 Z1940 54),Z7149,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4929 u78 78) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6769 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2216 108),Z7415,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3606⟩,⟨⟨(R u7 Z343 7),(R (R Z5240 u86 86) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z6896,Z1392,Z1392⟩,⟨Z2450,(R Z7741 u28 28),Z2450,Z2450⟩,Z3803⟩,⟨⟨Z557,(R (R Z5359 u90 90) u100 100),Z557,Z557⟩,⟨Z1765,Z7065,Z1765,Z1765⟩,(R Z2877 u115 115),(R (R Z4205 u86 86) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5739 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z7187,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5859 u114 114),Z917,Z917⟩,⟨(R Z2053 u56 56),Z7230,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4998 u78 78) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6798,Z1182,Z1182⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z7468,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3653⟩,⟨⟨(R u1 Z402 1),(R (R Z5263 u86 86) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1574 u29 29),Z6926,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R Z2556 u114 114) u115 115),Z3868⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1831,(R Z7097 u28 28),Z1831,Z1831⟩,Z3018,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4807 u76 76) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6733,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2100 57),Z7295,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3458⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5195 u86 86) u90 90) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6834,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2401,(R Z7578 u28 28),Z2401,Z2401⟩,Z3707⟩,⟨⟨Z457,(R (R Z5286 u86 86) u114 114),Z457,Z457⟩,⟨Z1659,Z6973,Z1659,Z1659⟩,Z2758,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z5494 u114 114) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,(R Z7128 u28 28),Z1920,Z1920⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z6752,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z2166 108),(R Z7353 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3521⟩,⟨⟨(R u71 Z331 71),(R Z5214 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z6884,Z1374,Z1374⟩,⟨Z2433,Z7667,Z2433,Z2433⟩,Z3757⟩,⟨⟨Z515,(R (R Z5312 u86 86) u124 124),Z515,Z515⟩,⟨Z1714,Z7041,Z1714,Z1714⟩,Z2842,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z779,(R (R Z5657 u100 100) u114 114),Z779,Z779⟩,⟨Z1963,Z7155,Z1963,Z1963⟩,Z3318,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4933 u78 78) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z6778,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2221 108),Z7427,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3612⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5245 u86 86) u96 96) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R u93 Z1475 93) 94),Z6903,(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨Z2454,(R Z7748 u28 28),Z2454,Z2454⟩,Z3823⟩,⟨⟨Z599,(R (R Z5367 u90 90) u114 114),Z599,Z599⟩,⟨Z1771,Z7071,Z1771,Z1771⟩,(R u120 (R u116 Z2923 116) 120),(R Z4214 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5766 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z7192 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4774 u76 76) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z6715,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u120 Z2059 120),(R Z7249 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3437⟩,⟨⟨Z267,(R Z5017 u78 78),Z267,Z267⟩,⟨(R (R Z1205 u20 20) u56 56),Z6807,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7491 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u65 Z422 65),(R Z5269 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1590 93),Z6939,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2625,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5437 u96 96) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7102,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z3022 57),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4842 u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2119 121),Z7314,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3472⟩,⟨⟨(R u7 Z317 7),(R (R Z5199 u86 86) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6842 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R Z7590 u28 28),Z2407,Z2407⟩,Z3715⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5292 u86 86) u114 114),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u1 Z1674 1),(R Z6982 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2767 u118 118) u125 125),(R Z4014 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5589 u96 96) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,(R Z7132 u28 28),Z1924,Z1924⟩,(R (R Z3232 u61 61) u64 64),(R Z4477 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4900 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z6757,Z1079,Z1079⟩,⟨Z2202,Z7382,Z2202,Z2202⟩,Z3547⟩,⟨⟨(R u7 Z335 7),(R Z5218 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z6888,Z1379,Z1379⟩,⟨Z2438,(R Z7690 u28 28),Z2438,Z2438⟩,Z3762⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5340 u90 90) u96 96) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1734,Z7046,Z1734,Z1734⟩,(R Z2850 u56 56),(R (R Z4102 u78 78) u115 115)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z5681 u100 100) u114 114),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7164,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3326,Z4594⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4941 u78 78) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),Z6782,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2225 108),Z7437,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3618⟩,⟨⟨(R u71 Z367 71),(R (R Z5249 u86 86) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z6907 u28 28),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7754 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u93 Z637 93),(R (R Z5376 u90 90) u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1788,Z7076,Z1788,Z1788⟩,(R u57 Z2941 57),(R Z4223 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5791 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z7197,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380,(R (R Z4687 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4778 u76 76) u86 86) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z6719,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z2076 120),Z7257,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3445⟩,⟨⟨Z271,(R (R Z5036 u78 78) u114 114),Z271,Z271⟩,⟨Z1235,Z6813,Z1235,Z1235⟩,⟨(R Z2321 u61 61),(R Z7512 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3668⟩,⟨⟨(R u65 Z430 65),(R (R Z5275 u86 86) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1595 93),Z6950,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2633,Z3931⟩,⟨⟨(R u7 Z720 7),(R Z5467 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,Z7110,Z1897,Z1897⟩,(R u57 Z3033 57),Z4342⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4850 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z6742,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2126 121),Z7327,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u71 Z321 71),(R (R Z5204 u86 86) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,Z6848,Z1361,Z1361⟩,⟨Z2418,(R Z7596 u28 28),Z2418,Z2418⟩,Z3733⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z5298 u86 86) u114 114) u115 115),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),(R Z6994 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z768,(R (R Z5611 u96 96) u114 114),Z768,Z768⟩,⟨Z1931,Z7140,Z1931,Z1931⟩,Z3255,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4925 u78 78) u86 86) u100 100),Z88,Z88⟩,⟨(R u54 Z1092 54),Z6763,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2210 u44 44),Z7403,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R (R Z5236 u86 86) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z6892,Z1388,Z1388⟩,⟨Z2444,Z7707,Z2444,Z2444⟩,Z3776⟩,⟨⟨Z545,(R (R Z5352 u90 90) u100 100),Z545,Z545⟩,⟨(R Z1760 u100 100),Z7052,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u120 Z2855 120),(R Z4118 u78 78)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5697 u100 100) u114 114),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1984 7),Z7176,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4960 u78 78) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),Z6786,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2235,(R Z7447 u28 28),Z2235,Z2235⟩,Z3635⟩,⟨⟨Z386,(R (R Z5254 u86 86) u100 100),Z386,Z386⟩,⟨(R u93 Z1490 93),Z6912,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2489,Z7809,Z2489,Z2489⟩,Z3858⟩,⟨⟨Z653,(R (R Z5388 u90 90) u124 124),Z653,Z653⟩,⟨(R Z1813 u100 100),Z7082,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4231 u86 86) u114 114)⟩,⟨⟨Z864,Z5822,Z864,Z864⟩,⟨(R u71 Z2021 71),Z7204,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386,(R Z4715 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27933 ok27933)
