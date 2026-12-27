import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s37079 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159514787864) (lf 7010528451209908797478) (lf 90117)) (node (lf 8707709976289488437388) (lf 1026937269984591900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9150620998433449492552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507124990128) (lf 1130525565414785092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1400971) (lf 981883684142137396) (lf 1071961172301643838) (lf 1400971)) (node (lf 34638441930775) (lf 126456320278586) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237829) (lf 119855224012890) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 7969849198544423469064) (lf 2007229) (lf 2007229))) (node (node (lf 84023517438318590189256710) (lf 12080021528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564849) (lf 7527109346167288709164) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 1103464382010146836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499043) (lf 1080980466318344216) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874309) (lf 9150503894947532996662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 134701181108260) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 6493992586751244533782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 109960491499548) (lf 7969876236634862157862) (lf 1335435)) (node (lf 11745452199) (lf 131948912394268) (lf 11745452199) (lf 11745452199)) (node (lf 1958095) (lf 1026932873683042380) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 134704670769240) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 100064014286859) (lf 385055) (lf 385055)) (node (lf 9076653869361651826838) (lf 117661435084876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967054551) (lf 1117019159881777254) (lf 14967054551) (lf 14967054551)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 963864884028997656) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 105785658223678075989245982) (lf 1103500665894404116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 8191327223218675843084) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912193109417990) (lf 126452293746712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399305) (lf 9150620988537844842550) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7453340372176197894166) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 13691347020) (lf 7969876238833885413418) (lf 9463472261)) (node (lf 131953275027628) (lf 11543593004) (lf 131953275027628) (lf 131953275027628)) (node (lf 16174948559) (lf 8855419056655101018196) (lf 16174948559) (lf 16174948559)) (node (lf 8523817079) (lf 8190984947447971807240) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 963886877818667092) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 126458199326806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882073) (lf 1130500272620437512) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 6493929530858903093260) (lf 3326221) (lf 3326221))) (node (node (lf 981886983751221386) (lf 954863182198259736) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125908377182403) (lf 9150422829054728552500) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1130517865746268182) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7969732111551181389844) (lf 3522875) (lf 3522875))) (node (node (lf 102816082665643) (lf 15301640220) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 8855419042361449857082) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 1130534359763107882) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539307) (lf 6493992588950267789338) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9739988966106397196292) (lf 837764092583575559) (lf 7674728341350577111096) (lf 9739988966106397196292)) (node (lf 31339638464533) (lf 12080627764) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1026938369899003990) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1117024658312331376) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 15435907174) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762026697) (lf 1130484879725854732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522841) (lf 6789140486433576091660) (lf 3522841) (lf 3522841))) (node (node (lf 2886000675) (lf 1080973869248479256) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 9150566944242804670516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 137999044902938) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7453367392674450538516) (lf 3195211) (lf 3195211))) (node (node (lf 1351106279510409228) (lf 98964502642716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 918844283602698312) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 1130517868027969592) (lf 131407076245678) (lf 131407076245678)) (node (lf 3449251) (lf 972862188887408666) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286727) (lf 119856096296984) (lf 7010591501604692099110) (lf 286727)) (node (lf 4228259887) (lf 1117009263874179100) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 9150666034429723279432) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1130517869235929162) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 1116991672963498036) (lf 936856481612562500) (lf 42334217805837)) (node (lf 101717107957927) (lf 12483280954) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 8855473108646722584676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126034063100707004) (lf 7969876220142187741192) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118209782145171) (lf 13690830872) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515697) (lf 9150422824656682041388) (lf 1515697) (lf 1515697)) (node (lf 1810645) (lf 1130493676355878932) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 8781478918390379118604) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 117654858416152) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342681) (lf 7453232285785140805654) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597603) (lf 117653515763723) (lf 972868785957175334) (lf 1597603)) (node (lf 16040452263) (lf 131949851967516) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 1080976068272013388) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 138003608305758) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 963872584167505978) (lf 1433739) (lf 1433739)) (node (lf 66524279136309) (lf 13691076684) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038163) (lf 1117024657439916144) (lf 14967038163) (lf 14967038163)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1080958476085461016) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 9150620983040286703660) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610177982670) (lf 134700107366420) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473717) (lf 6789077440436839301140) (lf 3473717) (lf 3473717))) (node (node (lf 100067236438178) (lf 1117024657037197336) (lf 100067236438178) (lf 100067236438178)) (node (lf 119311039013001) (lf 9150666024534118629430) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545428901930) (lf 1103478677137915946) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359079) (lf 7453367393773962166294) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 15436177510) (lf 972870984980430890) (lf 10000375941)) (node (lf 3959873587) (lf 100067638165556) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 9150611997831264501844) (lf 16174948553) (lf 16174948553)) (node (lf 8523800663) (lf 6789068426640514777096) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 981902375839809622) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 14362329174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426767385) (lf 1103489669972656136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 7674521151578461880332) (lf 3260687) (lf 3260687))) (node (node (lf 156132597514252) (lf 1035927976698888216) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377215173) (lf 7896125296833490157620) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 134700241584150) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119))) (node (node (lf 783720904639398026) (lf 16643981340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 8855473085556978401338) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 1103489672657010736) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 747682207518474266) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143287027277830) (lf 981879286095626284) (lf 7969903268128231079992) (lf 9740205143287027277830)) (node (lf 1387139475112755220) (lf 116560447045686) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 9150621006130030886998) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 7674593206973476683784) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117110136283269) (lf 109955994845208) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732696719070564040734) (lf 16107044970) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 6789149493632830849036) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 963882476215304216) (lf 15235063971) (lf 15235063971)) (node (lf 15503843529) (lf 1035926878798266420) (lf 15503843529) (lf 15503843529)) (node (lf 1099004218327990436) (lf 1103478676735262756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 882786897804951572) (lf 3490125) (lf 3490125))) (node (node (lf 95119232770189) (lf 100064014286876) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 954873080621727816) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913457) (lf 1130534360702631992) (lf 62129856913457) (lf 62129856913457)) (node (lf 3187075) (lf 765702103586127908) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 9329164312) (lf 7969822193439333613606) (lf 548883)) (node (lf 7449468971) (lf 1117010363385823260) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 8855392030659290234956) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 138002266128458) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 954863182198259723) (lf 972888577166475338) (lf 112711552835717)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 125352782151780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 909801898499457032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14362787991) (lf 15301640216) (lf 14362787991) (lf 14362787991)) (node (lf 1614019) (lf 9150485875051465343020) (lf 1614019) (lf 1614019)) (node (lf 52232909938767) (lf 1130500273425743892) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 7674728317161321299980) (lf 3260715) (lf 3260715))) (node (node (lf 1026919682631049378) (lf 1080983764853276696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 9150548930943806783542) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 1130504672680280102) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 136347495137287) (lf 7231952432688632627242) (lf 1409359877)) (node (lf 1369121227842879504) (lf 102266124582956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396716465226540220432) (lf 1080976069211586636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 5460866824533992112136) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 1080966174479351866) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 119860995244116) (lf 12416639157) (lf 12416639157)) (node (lf 16577650839) (lf 1130484879457419272) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 9150666019036560490540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827025) (lf 1130488178931875862) (lf 1827025) (lf 1827025)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))) (node (node (lf 1035927981531652258) (lf 12080021532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979623499) (lf 8043699252721969889338) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1130511270018580522) (lf 16175177901) (lf 16175177901)) (node (lf 3228009) (lf 7674755344256643710998) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221666949) (lf 16107044875) (lf 7969876242132420296752) (lf 13221666949)) (node (lf 12148170915) (lf 116560312827956) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1080980466318524500) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 666607518621007880) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080983766665396314) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384981) (lf 1130517864806744072) (lf 14564384981) (lf 14564384981)) (node (lf 3227925) (lf 6051225687487578062860) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 102261695397912) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8412670159695316156468) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 1130496975293464602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 7010591491709087449108) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 1116987273641295900) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 102263037968442) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 1130517867491098672) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424627) (lf 7969822186842263846938) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1638537) (lf 94567329153068) (lf 8781587028970692018232) (lf 1638537)) (node (lf 101716973625493) (lf 126456051843126) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522515988) (lf 1080981566769725526) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 7231889363602151653384) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087049461892) (lf 119852807454744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292335) (lf 16107159664) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 1130504670935449612) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 7969759128750899150860) (lf 3473693) (lf 3473693))) (node (node (lf 12013887651) (lf 112157300195352) (lf 12013887651) (lf 12013887651)) (node (lf 15503909071) (lf 1080962875072053300) (lf 15503909071) (lf 15503909071)) (node (lf 61029942616103) (lf 1130507971080994852) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 972858890352525332) (lf 3244369) (lf 3244369))) (node (node (lf 130304007577741) (lf 963880277192015900) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 963880279876485192) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161841) (lf 1130522266477199422) (lf 7584161841) (lf 7584161841)) (node (lf 1879244811) (lf 7010591500505180471332) (lf 1879244811) (lf 1879244811))))) (node (node (node (node (lf 1204357) (lf 98965375057948) (lf 7453340380972290916390) (lf 1204357)) (node (lf 11879702699) (lf 1117018059967332380) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 963882478899740748) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 134704133898320) (lf 2056437) (lf 2056437))) (node (node (lf 112161729912970) (lf 100064887128118) (lf 112161729912970) (lf 112161729912970)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1117019159479009382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 999873891047030792) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 16643981336) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 918828890439909420) (lf 1663171) (lf 1663171)) (node (lf 69825364418591) (lf 1130507970007253012) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178801) (lf 7969903243938975268876) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682631049348) (lf 1117018059967332376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027399365) (lf 1026920777712959542) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960349040712) (lf 1103496269055787046) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3318163) (lf 7453313350578433622038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 12080734260) (lf 828755796904312874) (lf 2483134469)) (node (lf 1369155862660497424) (lf 117659287601196) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027448525) (lf 963886875604074580) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 6493884492663606050824) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 1080973871060746312) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1130493675550572552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 1116991671687872536) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 819754095341912116) (lf 117111478853827) (lf 117111478853827)) (node (lf 122060556402896) (lf 1130500273559961622) (lf 122060556402896) (lf 122060556402896)) (node (lf 3391803) (lf 6272631656766815633428) (lf 3391803) (lf 3391803))) (node (node (lf 90067113590792198824411146) (lf 13690830876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 8855392020763685584954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994217999302828) (lf 1130522265135022122) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3391851) (lf 972859989864153110) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 1032203) (lf 7453340390867895566392) (lf 188423)) (node (lf 12282388627) (lf 126455917625396) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1080980467258097748) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7969669054559328321544) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1080990363735162982) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 15301689444) (lf 1548469) (lf 1548469)) (node (lf 16711885015) (lf 134699302060040) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 6789095450437302304780) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 954873077803057176) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 9150539922645040398388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 1130514567479771162) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 7969822183543728963604) (lf 3408201) (lf 3408201))) (node (node (lf 26941055082509) (lf 1035926877187244060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 7896125307828606435400) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436235982) (lf 134701986414640) (lf 131957436235982) (lf 131957436235982)) (node (lf 3252619) (lf 7969876230037792391194) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 954862082686615563) (lf 1071957873766760504) (lf 352267)) (node (lf 9002857884217955877012) (lf 12214845494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 8855473103149164445786) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 7453313342881852227592) (lf 2056413) (lf 2056413))) (node (node (lf 47830836387863) (lf 131948911755288) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819341489) (lf 8043600165833586163756) (lf 12819341489) (lf 12819341489)) (node (lf 9224371956933029675210) (lf 1103500665357533196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 7674638245168773726220) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 963886874261880856) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178888) (lf 837769594705231926) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040911075) (lf 1130517866685792292) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 7969687076654419230742) (lf 3424597) (lf 3424597))) (node (node (lf 8707709976289488486564) (lf 1080976068271767580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 8855464086054305038408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107185) (lf 1130534361105285182) (lf 132507192107185) (lf 132507192107185)) (node (lf 98965375057944) (lf 882795693897973796) (lf 98965375057944) (lf 98965375057944)))))) (node (node (node (node (node (lf 155653) (lf 116553869885451) (lf 7453250308979743342630) (lf 155653)) (node (lf 1433647) (lf 1035944469373550620) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1035937873914544200) (lf 1695823) (lf 1695823)) (node (lf 1085498367919390896) (lf 134703328591940) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1663115) (lf 1026919680415924276) (lf 7674755369545411149892) (lf 1663115)) (node (lf 31339772698647) (lf 12483117114) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 9150666044325327929434) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 855758702970912776) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546404981246148614) (lf 12214255640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685090993) (lf 8043618180232095678508) (lf 12685090993) (lf 12685090993)) (node (lf 1810651) (lf 1130485979774369812) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 7453313345080875483148) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 1117009263874179096) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 918834387998048310) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 1103512761596231716) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 7969732112650693017622) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 112159514787868) (lf 882796793409601574) (lf 1597579)) (node (lf 12819226795) (lf 136347495776284) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 8855473095452583051340) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1103512765085892696) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 100064887291958) (lf 647199) (lf 647199)) (node (lf 9076653868811560468630) (lf 119860458373196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 1117024657037197418) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846101) (lf 981879282806915096) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 963864886713696300) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1130522263658627092) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 972854492306014220) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 131948912394264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 1035927978309894198) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 134701315325990) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7969849206241004863510) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 14630871130) (lf 882798992432857130) (lf 10000343173)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 9150566961834990714964) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 630578721601978376) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 116557561544788) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 14362165334) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 1103483072902791176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 6789077436038792790028) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 963870381587218456) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747322053) (lf 837768495193604148) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 1103500666028621846) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 738671709728833556) (lf 3162431) (lf 3162431))) (node (node (lf 102815948431523) (lf 15435874332) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 981886981804605498) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 1103483075587145776) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260783) (lf 6272640667264605274138) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760533807327459983364) (lf 837764098019508268) (lf 7969876246530466807864) (lf 79791760533807327459983364)) (node (lf 1387139475112869924) (lf 102266795671606) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 9150611998930776129622) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 738665112659066888) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980732527781374738436) (lf 131950724497520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705567) (lf 131956831289446) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 1130485979237498892) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 7453223273088327909388) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 1117002666804314136) (lf 11208532131) (lf 11208532131)) (node (lf 14430052547) (lf 981883683269722164) (lf 14430052547) (lf 14430052547)) (node (lf 130307497435301) (lf 1130534358689366042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 7674728321559367811092) (lf 3342667) (lf 3342667))) (node (node (lf 97318390292645) (lf 1035927976698888220) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 7896161336625625464904) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1130522266074546232) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 6789149506826970382372) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 9329000472) (lf 7231952430489609371686) (lf 155659)) (node (lf 7449485359) (lf 116556688949276) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1080973870188331080) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130522267282505802) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 837769590141796359) (lf 972885278631592004) (lf 80999653353768227677749252)) (node (lf 101717107957911) (lf 112163608428616) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 9150621013826612281444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735135) (lf 882780300735184904) (lf 8523735135) (lf 8523735135))) (node (node (lf 12215050386) (lf 14227767320) (lf 12215050386) (lf 12215050386)) (node (lf 104466222612656) (lf 837764097147093036) (lf 104466222612656) (lf 104466222612656)) (node (lf 1810637) (lf 1103473178103300116) (lf 1810637) (lf 1810637)) (node (lf 3162411) (lf 7231979437793722482700) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565637) (lf 1080981565829988376) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 954863185017077814) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 1103478676869480486) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359067) (lf 7969741119849947774998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 873787397950750852) (lf 117657073008668) (lf 7969786166841337839658) (lf 873787397950750852)) (node (lf 16040583343) (lf 136347898544156) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220488) (lf 1117004865827848268) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 981886982677020730) (lf 1695883) (lf 1695883)) (node (lf 66524279136281) (lf 136353133035596) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430134423) (lf 1103458883646619656) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 1116987273641295896) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 1035922480751755308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827037) (lf 137998642249748) (lf 1827037) (lf 1827037)) (node (lf 3506485) (lf 7010438369321756573716) (lf 3506485) (lf 3506485))) (node (node (lf 126455515504802) (lf 131949851967512) (lf 126455515504802) (lf 126455515504802)) (node (lf 972891882211803272) (lf 1080963974583681078) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630361895557480490) (lf 1130500274902138922) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408231) (lf 7674728322658879438870) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 868359) (lf 7010591507102250238000) (lf 11074117765)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118984) (lf 1026937271729553492) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523800631) (lf 7010429355525432049672) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 117657073172566) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 125358956118106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691760790363645214744) (lf 1130511267736879112) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293455) (lf 7969669056758351577100) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 1080963973643681816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 9150503893848021368884) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 6789167512429386874900) (lf 3309887) (lf 3309887))) (node (node (lf 837765199746654346) (lf 1032220) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982089117834) (lf 9150620990736868098106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291503) (lf 1130511270421233712) (lf 69826438291503) (lf 69826438291503)) (node (lf 3482023) (lf 6789167515727921758234) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122436) (lf 1035922481624170540) (lf 909828286778523704) (lf 1122436)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1080981565830152278) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905708437720) (lf 7969741112153366380552) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 98966046916740) (lf 112155286536216) (lf 98966046916740) (lf 98966046916740)) (node (lf 96114251522628260181950494) (lf 16643981418) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275530) (lf 1130496974353940492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 6789167508031340363788) (lf 3326235) (lf 3326235))) (node (node (lf 11476983971) (lf 981896874993221656) (lf 11476983971) (lf 11476983971)) (node (lf 15503909065) (lf 1116991671688314932) (lf 15503909065) (lf 15503909065)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539277) (lf 7674755343157132083220) (lf 3539277) (lf 3539277))) (node (node (lf 130303739125925) (lf 1080966172666970140) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 963880278534307912) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 1130511271360757822) (lf 7584210993) (lf 7584210993)) (node (lf 3219847) (lf 7453277329477995986980) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1138716) (lf 8191183122324250886182) (lf 548899)) (node (lf 4228243495) (lf 117656200593436) (lf 4228243495) (lf 4228243495)) (node (lf 1712335) (lf 9150539935839179931724) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 94567463469188) (lf 954863185889493046) (lf 1071967769371410506) (lf 94567463469188)) (node (lf 100617327796375) (lf 125357748158536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 7969930263337716285448) (lf 1040505) (lf 1040505))) (node (node (lf 13745439023113) (lf 15435874328) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 900814491930394668) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 1103483073708097556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 7969876222341210996748) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 1117012562409111576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321028) (lf 963870384271835190) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 62129454227529) (lf 1130507971215212582) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490139) (lf 7010528442413815775254) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 136348770959388) (lf 7453313361573549899818) (lf 2483101701)) (node (lf 1369155862660497452) (lf 109962706092076) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12396716465226540187664) (lf 1117004866230616140) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 5534653800828964536328) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 125358553464916) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 1130485978969063432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 7969660049559096819724) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1035926877187244056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1080958477025542188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810649) (lf 1130493676490096662) (lf 1810649) (lf 1810649)) (node (lf 3178809) (lf 6125012668180596998164) (lf 3178809) (lf 3178809))) (node (node (lf 1400875) (lf 12214255644) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1130514568553513002) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 7969903249436533407766) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 16107266160) (lf 882802290967740464) (lf 13221798021)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1117009263874359380) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 5682272789415183171592) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 136354072559706) (lf 1548475) (lf 1548475)) (node (lf 119311441764553) (lf 1103500665089097736) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 6125012663782550487052) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1080966172666970136) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8486457135990288580660) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 1130500273828397082) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 7231952420594004721684) (lf 3227973) (lf 3227973))) (node (node (lf 26941055131685) (lf 94566456066076) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 1103500667773452336) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473779) (lf 8191183115727181119514) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13422895236) (lf 819754097556504628) (lf 972878681561825336) (lf 13422895236)) (node (lf 103915996881045) (lf 12214681654) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 1117010363788755030) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 765686710423339016) (lf 2056411) (lf 2056411))) (node (node (lf 954862087049461892) (lf 125351036682264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911309487) (lf 16644030584) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066907) (lf 1130507969470382092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 765688909446594572) (lf 3490077) (lf 3490077))) (node (node (lf 15235113123) (lf 1080976068271767576) (lf 15235113123) (lf 15235113123)) (node (lf 117661570236610) (lf 1116991672091082804) (lf 117661570236610) (lf 117661570236610)) (node (lf 13208400242012188368994) (lf 1103489671851704356) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342673) (lf 999880488116797460) (lf 3342673) (lf 3342673))) (node (node (lf 103915460010125) (lf 1117002666804314140) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9150566955237920948296) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1130525565012131902) (lf 62129454063665) (lf 62129454063665)) (node (lf 9328361496) (lf 828752498369429540) (lf 9328361496) (lf 9328361496))))) (node (node (node (node (lf 1335429) (lf 100059182235659) (lf 855775195645329446) (lf 1335429)) (node (lf 11879702695) (lf 125352782102556) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 9150566957436944203852) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1103512764549021776) (lf 2007267) (lf 2007267))) (node (node (lf 918828891447050372) (lf 1080963973643681803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788950) (lf 126452293779558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 1032216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 12913148743045081579550) (lf 1103489670777962516) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211569) (lf 8781559983183671934988) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 125352782102552) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9150611981338590085174) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757368004680) (lf 1130517866820010022) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3514795) (lf 7969822184643240591382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 11879702701) (lf 119858310889516) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 8855401042256591503444) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007253) (lf 7231754255613330292744) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 981896878281670732) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 136353669906516) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603545) (lf 1130494775062216712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 5682272791614206427148) (lf 3244301) (lf 3244301))) (node (node (lf 102264984453258) (lf 98964502642712) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907571876035) (lf 8855256909476329340980) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130504671606538262) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 6493992585651732906004) (lf 3440955) (lf 3440955))) (node (node (lf 90068884478223274941366282) (lf 14227767324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 954865384040333370) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 8781623039076013375510) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 1138814) (lf 7969849224932702535736) (lf 319495)) (node (lf 12550824099) (lf 12080463924) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1117009264277127252) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 675614717875765256) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 131950724382826) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548461) (lf 131956697071716) (lf 1548461) (lf 1548461)) (node (lf 136903762043081) (lf 137997836943368) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293463) (lf 7010456379322219577356) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 963880277192015896) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 954862085505450036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 1130517866014703642) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457353) (lf 8191183112428646236180) (lf 3457353) (lf 3457353))) (node (node (lf 1351106279510458404) (lf 98963160465436) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 918844282260521032) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436235950) (lf 1130534360165761072) (lf 131957436235950) (lf 131957436235950)) (node (lf 3375481) (lf 882790196339834906) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 954862086377865268) (lf 882809987549134910) (lf 614411)) (node (lf 9002857885867424645268) (lf 109963645616186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785989) (lf 9150621008329054142554) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056381) (lf 7674674271766769500168) (lf 2056381) (lf 2056381))) (node (node (lf 47832447000599) (lf 136347495137304) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 9150404810258172526636) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 1130525561656688652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227941) (lf 7969786150348663422988) (lf 3227941) (lf 3227941))) (node (node (lf 55528894275589) (lf 1026937269984591896) (lf 55528894275589) (lf 55528894275589)) (node (lf 126458200178882) (lf 9150485880549023481910) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007335) (lf 1103500666968145956) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 8191048005539336503318) (lf 3473749) (lf 3473749))) (node (node (lf 8707655931444491223180) (lf 1117004865827602460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 9150611991234194735176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 1130514570298343492) (lf 132507191877809) (lf 132507191877809)) (node (lf 100064886702104) (lf 936838889426518052) (lf 100064886702104) (lf 100064886702104)))))) (node (node (node (node (node (lf 286725) (lf 116557561364504) (lf 765703203097755686) (lf 286725)) (node (lf 3288719403) (lf 116555346771996) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1117002666804592712) (lf 5436465227) (lf 5436465227)) (node (lf 132507124760752) (lf 1103512763743715396) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1155085) (lf 1035926879670681652) (lf 909834883848290372) (lf 1155085)) (node (lf 34638307581975) (lf 131953878499386) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1080983765792981082) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 7453367386077380771848) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279848181766) (lf 12482723864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548473) (lf 837764095804915756) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1130488178797658132) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7674674273965792755724) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436579) (lf 116556688949272) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 7896161326730020814902) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243941) (lf 1130534359360454692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424599) (lf 6272640665065582018582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 116553869918219) (lf 7969930279830390702118) (lf 1335443)) (node (lf 16040452267) (lf 8456585244) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 9150621000632472748108) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1130534362850115672) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 918836587893719098) (lf 647215) (lf 647215)) (node (lf 1515577) (lf 125358016593996) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 131949851967594) (lf 16577667287) (lf 16577667287)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846089) (lf 1026915279751708696) (lf 48932092846089) (lf 48932092846089)) (node (lf 55531042021443) (lf 9150611975841031946284) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 1103503964429336596) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 5682272796012252938260) (lf 3391797) (lf 3391797))) (node (node (lf 127005875298467) (lf 136347495776280) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 1080963973644107830) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098570) (lf 137999850209318) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506533) (lf 8191210135125922136086) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 15301959780) (lf 8781559999676346351658) (lf 11074084997)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 8486529211176512684116) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1080980468130512980) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 131955757547606) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 1130504670667014152) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 7231799293808627335180) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 981884780365135896) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 9150485879449511854132) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1130522263792844822) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 6789149498030877360148) (lf 3211583) (lf 3211583))) (node (node (lf 102816082649251) (lf 868380) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 9150611983537613340730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1130504673351368752) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 6789149501329412243482) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 954857688331354156) (lf 882806689014251576) (lf 9740205138888510980100)) (node (lf 1387139475112869908) (lf 109963377180726) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 1026938371241181270) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 6789149491433807593480) (lf 8120901689) (lf 8120901689))) (node (node (lf 83418980840614172431630340) (lf 136348771008632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11732412989545260630046) (lf 136354877866086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117012018962530504) (lf 1130488178260787212) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 109959619084312) (lf 11476967587) (lf 11476967587)) (node (lf 15503794371) (lf 9150611980239078457396) (lf 15503794371) (lf 15503794371)) (node (lf 1099008066820260036) (lf 1130494776941264932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375437) (lf 7969876226739257507860) (lf 3375437) (lf 3375437))) (node (node (lf 97318390292621) (lf 1080963973643681820) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 954873079279550536) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211049) (lf 1130525564609478712) (lf 7584211049) (lf 7584211049)) (node (lf 3506553) (lf 7453250307880231714852) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 131950724382744) (lf 7453313359374526644262) (lf 286731)) (node (lf 3154468903) (lf 981902372551442460) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1117002667207360584) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1130525565817438282) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 837769595577647158) (lf 999906876395864132) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 1035953267077333092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523735103) (lf 8781532959386884407304) (lf 8523735103) (lf 8523735103))) (node (node (lf 14362534034) (lf 14362001432) (lf 14362534034) (lf 14362534034)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1130496974890811412) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 7674701295563557027852) (lf 3195179) (lf 3195179))) (node (node (lf 125906229436549) (lf 1117010363385823256) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 8043744286519220420662) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 1130500274633703462) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391835) (lf 747680008495218710) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 9329000476) (lf 792726999885283370) (lf 1089541)) (node (lf 8781505959783715651750) (lf 98967589650476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 112158642618444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 134706147213416) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 1035930178205564986) (lf 1695919) (lf 1695919)) (node (lf 66524279119897) (lf 13691240524) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577716439) (lf 1130480481410842632) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 94566456066072) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 1116987273641803820) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967054545) (lf 1103512760522489876) (lf 14967054545) (lf 14967054545)) (node (lf 3522869) (lf 7231799298206673846292) (lf 3522869) (lf 3522869))) (node (node (lf 126456052375714) (lf 136347898544152) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 1116992771602710582) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1130504672948715562) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 7969876227838769135638) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 868363) (lf 828759095439196208) (lf 13221601413)) (node (lf 12282405043) (lf 109963242962996) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 8855473099850629562452) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7231790284410349322248) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 117657073336406) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 126458467762266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601495359512) (lf 1130514566271811592) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326223) (lf 8191029985643268849676) (lf 3326223) (lf 3326223))) (node (node (lf 156132597465100) (lf 1116992771199516696) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907571875973) (lf 918833288486420532) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 1130493676758532122) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 7969759133148945661972) (lf 3350935) (lf 3350935))) (node (node (lf 837764100167843978) (lf 837764092583575580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1035930177333149754) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1130514568956166192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359091) (lf 7010528444612839030810) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13422895236) (lf 94567328989228) (lf 7969930289725995352120) (lf 13422895236)) (node (lf 101716973740181) (lf 119858981978166) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 117656200757334) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 747672311913824264) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558232961156) (lf 116553869918232) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325111) (lf 1032298) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224275482) (lf 1103478675124649996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 7010528436916257636364) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 15503843523) (lf 98964503085108) (lf 15503843523) (lf 15503843523)) (node (lf 1099008066820014244) (lf 1103483074781839396) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 936830093333495828) (lf 3178833) (lf 3178833))) (node (node (lf 97318390243469) (lf 1116994970222805020) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8855401035659521736776) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 1130514569895690302) (lf 62129856716849) (lf 62129856716849)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481308) (lf 828753597881057318) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 1080983764853276700) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 954875279644983372) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 1130522267685158992) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112159649513604) (lf 963870385144250422) (lf 972891875701358672) (lf 112159649513604)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 1080989263351119972) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040497) (lf 936823496263729160) (lf 1040497) (lf 1040497))) (node (node (lf 31337759301653) (lf 868376) (lf 31337759301653) (lf 31337759301653)) (node (lf 14161584323) (lf 8043699245025388494892) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451407) (lf 1130504671472320532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 8191237151226128269324) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682161262724) (lf 1035953265466703896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532535098123517960) (lf 981884781439172662) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500738633) (lf 1103489671985922086) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 7453250300183650320406) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 9329164316) (lf 7674674290458467172394) (lf 4630585349)) (node (lf 11216124826914795126800) (lf 112161729380396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226405969936) (lf 8043744303011894837332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056518695862450) (lf 6051162634893771505672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 102263910547514) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 126458065109076) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1130488177992351752) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 98963160465432) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681115941660810297348) (lf 1116987274044571692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810641) (lf 1130494776001740822) (lf 1810641) (lf 1810641)) (node (lf 3277113) (lf 6789095454835348815892) (lf 3277113) (lf 3277113))) (node (node (lf 58827831877675) (lf 12482723868) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 918836587021303866) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 1130517867088445482) (lf 15906676909) (lf 15906676909)) (node (lf 3342697) (lf 7969930271034297679894) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 936845486496284720) (lf 7231862348606289805445)) (node (lf 12550856883) (lf 119858847760436) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 116556689129556) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 6789077433839769534472) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 119855223881735) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 14630764634) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043093) (lf 1130522262853320712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 6272586616372495335436) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 102263037575192) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 954862084163272756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 1130504671874973722) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260741) (lf 7453313349478921994260) (lf 3260741) (lf 3260741))) (node (node (lf 26941055131661) (lf 918833285130780700) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1080966173606936634) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 1130522265537675312) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506547) (lf 828747000811290650) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 900818890849321012) (lf 8781623057767711047736) (lf 106507)) (node (lf 9002857885867424759972) (lf 131953610063926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522401300) (lf 9150612001129799385178) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056379) (lf 792708308187611144) (lf 2056379) (lf 2056379))) (node (node (lf 116560313360516) (lf 126450682527768) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015844192430) (lf 9150395803058917769260) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 6789194529629104635916) (lf 3522845) (lf 3522845))) (node (node (lf 8338730055520019054755) (lf 1117004865827602456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663258818) (lf 8043618185729653817398) (lf 126457663258818) (lf 126457663258818)) (node (lf 108203214782563847118798886) (lf 1130514568150859812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 6272586621870053474326) (lf 3375445) (lf 3375445))) (node (node (lf 130303739076749) (lf 109959619084316) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8486529204579442917448) (lf 130305886822541) (lf 130305886822541)) (node (lf 7583965233) (lf 134702925938750) (lf 7583965233) (lf 7583965233)) (node (lf 1138712) (lf 8781478931584518651940) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1597573) (lf 100064886702108) (lf 8781505954281794551846) (lf 1597573)) (node (lf 12819243183) (lf 126450951569436) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1026932872340865100) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1116992771199516683) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 13422805064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 9150666050922397696102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846103) (lf 900814488306286616) (lf 48932092846103) (lf 48932092846103)) (node (lf 1859779) (lf 9150539918246993887276) (lf 1859779) (lf 1859779)) (node (lf 12913288357382577569822) (lf 1130514567077117972) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 8191291194421656813580) (lf 3244337) (lf 3244337))) (node (node (lf 10846928735012479320070) (lf 126450951569432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 1026920779055136822) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044872) (lf 1103500667102363686) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375461) (lf 828744801788035094) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 855777394668585002) (lf 4630683653)) (node (lf 16174686383) (lf 125355869110316) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 9150548947436481200212) (lf 14027448521) (lf 14027448521)) (node (lf 2007221) (lf 7453115184498247565320) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629418) (lf 14228111444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 1130496974085505032) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 6051207673089068548108) (lf 3260685) (lf 3260685))) (node (node (lf 119857170497674) (lf 900819985864507416) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 9150404814656219037748) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 7010501419716539875348) (lf 3473723) (lf 3473723))) (node (node (lf 90068884532267569981440010) (lf 14362001436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 9150548933142830039098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 134701583761450) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 1071939182069088278) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 810742500255236140) (lf 8781505964177399201848) (lf 1122313)) (node (lf 12550824083) (lf 131953475846196) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 8412697199984778100822) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 693629116385280008) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 136348770959466) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 136354743648356) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1130534357481406472) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 981894675969933336) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9150548929844295155764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681093) (lf 1130522264061280282) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490121) (lf 828743702276407316) (lf 3490121) (lf 3490121))) (node (node (lf 1351106279510458380) (lf 1080962874132037660) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323595) (lf 8855355999663247949896) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317645164718) (lf 1130507972423172152) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3408249) (lf 909811794104107034) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 963869282075574283) (lf 909831585313407038) (lf 1155211)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 1035947769519194202) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007277) (lf 7969822176946659196936) (lf 2007277) (lf 2007277))) (node (node (lf 47832447049751) (lf 8455946264) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819308721) (lf 819749698637578284) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029609626) (lf 134699570495500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 792710507210866700) (lf 3309861) (lf 3309861))) (node (node (lf 10773132750418740527108) (lf 1035944469373550616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 900819989488533558) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130522264732368932) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 693636812966674454) (lf 3490133) (lf 3490133))) (node (node (lf 8707709976289488486540) (lf 112158642372636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 1026930674659786824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 1103496271069052996) (lf 132507057660081) (lf 132507057660081)) (node (lf 102263909990424) (lf 972867686445547556) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 548869) (lf 117657073008664) (lf 6789194543922755797030) (lf 548869)) (node (lf 3288719399) (lf 1080980466318344220) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 109959619362888) (lf 6376005711) (lf 6376005711)) (node (lf 132506990543024) (lf 1130534361507938372) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 24740152582149) (lf 1080962875944468532) (lf 7969930296323065118788) (lf 24740152582149)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1035953265735155812) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 7674728314962298044424) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279781031942) (lf 13422362648) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548465) (lf 8855274919476792344620) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1103472078591655956) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 828739304229896204) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 1026938369496236056) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 8855392018564662329398) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 1103475378334548006) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 6789149499130388987926) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 116557561364508) (lf 936839988938145830) (lf 1597587)) (node (lf 12819226791) (lf 1117024657037197340) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 1035940072937799756) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 134705073422430) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 954865384912748602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 31339772813337) (lf 126457528238156) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384919) (lf 136347898544234) (lf 14564384919) (lf 14564384919)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560988180) (lf 1035922479140667416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 1026915281496997932) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 1130525562193559572) (lf 14967038159) (lf 14967038159)) (node (lf 3424565) (lf 6272568606372032331796) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 8456585240) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 100064014712886) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098538) (lf 1130534359494672422) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539301) (lf 8781505945485701529622) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 936842187961401386) (lf 13221568645)) (node (lf 3959857203) (lf 11543756844) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 8855464092651374805076) (lf 16174948557) (lf 16174948557)) (node (lf 8121147447) (lf 6272559592575707807752) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 116557561708628) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 1130507969201946632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 7453160222693544607756) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514260) (lf 1026920777309929496) (lf 156132597514260) (lf 156132597514260)) (node (lf 112713432342661) (lf 900818889976905780) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 1130525562327777302) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7969741118750436147220) (lf 3244351) (lf 3244351))) (node (node (lf 6862972516324592599178) (lf 16107044892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1035930175990972474) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 1130507971886301232) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 8191102050933888303130) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143286557491204) (lf 963864887586111532) (lf 7674755362948341383224) (lf 9740205143286557491204)) (node (lf 1387137825643986964) (lf 112162400469046) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 1035945569153761366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 7231871349203642138632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136283283) (lf 229400) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732696719070832476190) (lf 15436071014) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 738667311682322444) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 954875276826345496) (lf 12013838499) (lf 12013838499)) (node (lf 14430101705) (lf 1026919679543509044) (lf 14430101705) (lf 14430101705)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457357) (lf 8191237155624174780436) (lf 3457357) (lf 3457357))) (node (node (lf 130304007577771) (lf 1116992771199516700) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 9150539933640156676168) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 134702523285560) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539321) (lf 7969759141945038684196) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 136348770959384) (lf 7674674288259443916838) (lf 286739)) (node (lf 4228243499) (lf 1080981565829988380) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 7896161338824648720460) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 134703731245130) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 918834388870463542) (lf 1071964470836527172) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 117661166649416) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1117018059967381604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523604031) (lf 7674755336560062316552) (lf 8523604031) (lf 8523604031))) (node (node (lf 117659959222418) (lf 14630469656) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 7896107278036934131756) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8191210129628363997196) (lf 3244331) (lf 3244331))) (node (node (lf 810742502000967812) (lf 117656200593432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 8486466144289054965814) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1103483074916057126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 8781397859094644441110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 131950724382748) (lf 7010591503803715354666) (lf 872488965)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 9150666036628746534988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 138004682096744) (lf 1859795) (lf 1859795))) (node (node (lf 13825851530) (lf 102263910383674) (lf 13825851530) (lf 13825851530)) (node (lf 1405154423445291032) (lf 117661971955796) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14967038103) (lf 1103463281693196296) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 963869282075574296) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 94566456573996) (lf 55531042021381) (lf 55531042021381)) (node (lf 1827033) (lf 1130534358286712852) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 126456052433063) (lf 11543085084) (lf 126456052433063) (lf 126456052433063)) (node (lf 50032947060803) (lf 9150485882748046737466) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 1130507971483648042) (lf 16175177933) (lf 16175177933)) (node (lf 3457383) (lf 882787997316579350) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 1138794) (lf 8781478938181588418608) (lf 11074183301)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1035944470984310868) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7969660047360073564168) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 119856096428122) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 14630600794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900403601361141784) (lf 1103496267042521096) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195157) (lf 8781325796003048243212) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 100064014286872) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 7896161325630509187124) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1130494776270176282) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567))) (node (node (lf 837765199679471754) (lf 918828887084204060) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 1080966172667363386) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 1103496269726875696) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3391859) (lf 8191120065332397817882) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13422895236) (lf 1116987274916986924) (lf 936849884542795832) (lf 13422895236)) (node (lf 99517816152213) (lf 125356540198966) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 9150666042126304673878) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 6494019600652427411464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116560313360530) (lf 117653515763736) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819325103) (lf 136355548954736) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 1035940071326973976) (lf 15235080355) (lf 15235080355)) (node (lf 15503909059) (lf 9150666023434607001652) (lf 15503909059) (lf 15503909059)) (node (lf 1892455) (lf 1130504672546062372) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 8191327227616722354196) (lf 3211601) (lf 3211601))) (node (node (lf 130304007577765) (lf 102263037575196) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 9150548940839411433544) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161873) (lf 1130517868430622782) (lf 7584161873) (lf 7584161873)) (node (lf 3383707) (lf 792723701350400036) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 98959536390155) (lf 8781478932684030279718) (lf 1138821)) (node (lf 7449600047) (lf 1117012562409111580) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 9150548943038434689100) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 981884783653765174) (lf 999917871512141912) (lf 918828891447050372)) (node (lf 135801968320663) (lf 13422641224) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856315822162) (lf 1117018060370149476) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 991345) (lf 972852293282758664) (lf 991345) (lf 991345))) (node (node (lf 48929945346069) (lf 16107044888) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451359) (lf 1103486372243030036) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522861) (lf 882782499758440460) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113556504708) (lf 1080989262411497496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098593320968) (lf 981884782781349942) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642313) (lf 1130514568285077542) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293535) (lf 7969786155846221561878) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 7969822195638356869162) (lf 1409392645)) (node (lf 11216124826914795126800) (lf 116559775957036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 8412679184486756958292) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 918844284475113544) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475188) (lf 14227947604) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106603593) (lf 1103472077786349576) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1080962874132037656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115943860034904068) (lf 8412535051706494795828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1777873) (lf 1130496975025029142) (lf 1777873) (lf 1777873)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 58827831894059) (lf 13422362652) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 8043735281518988918842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 1103500667370799146) (lf 15906480301) (lf 15906480301)) (node (lf 3359083) (lf 936831192845123606) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 16644137080) (lf 972874283515314224) (lf 73735)) (node (lf 12282388643) (lf 125356405981236) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 9150666041026793046100) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7010438362724686807048) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 119856096591962) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 126459138850916) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 1130525561388253192) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 6493947545257412608012) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 918844280247222296) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 8855392017465150701620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134550210374361710628) (lf 1130507970409906202) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342661) (lf 7674674278363839266836) (lf 3342661) (lf 3342661))) (node (node (lf 24741897609229) (lf 1026919677798285340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1116994970625966138) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 1130525564072607792) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539315) (lf 8191210137324945391642) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 918833289358835764) (lf 999900279326097464) (lf 221195)) (node (lf 9002857885867424759956) (lf 136351656640566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 1035947768177016922) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 7231952413996934955016) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 7113768984) (lf 1237015) (lf 1237015)) (node (lf 12819341497) (lf 810742499382820908) (lf 12819341497) (lf 12819341497)) (node (lf 120410684874907) (lf 1130517865075179532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 7010555458514021908492) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 112158642372632) (lf 1351717) (lf 1351717)) (node (lf 126458200129730) (lf 837769593363054646) (lf 126458200129730) (lf 126458200129730)) (node (lf 13208400238713586335782) (lf 1103496268921569316) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391829) (lf 7010456384819777716246) (lf 3391829) (lf 3391829))) (node (node (lf 6936768500368374268044) (lf 1026932871938015260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1026930673317609544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 138001460822078) (lf 132507192107217) (lf 132507192107217)) (node (lf 94567328481304) (lf 7969876235535350530084) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1204363) (lf 102263909990428) (lf 7674728331454972461094) (lf 1204363)) (node (lf 16040468655) (lf 1117019159478976540) (lf 16040468655) (lf 16040468655)) (node (lf 1827023) (lf 9150611993433217990732) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 1130525566756962392) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 1116992772475125814) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384979) (lf 1080990362862747750) (lf 14564384979) (lf 14564384979)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 954857684640038936) (lf 31337759285257) (lf 31337759285257)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382309134366) (lf 1130517865612050452) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260721) (lf 936825695286984716) (lf 3260721) (lf 3260721))) (node (node (lf 10847144907794593103878) (lf 1080990361923141656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335817) (lf 1035927976967716918) (lf 14564335817) (lf 14564335817)) (node (lf 13282196226605860028488) (lf 1130522264866586662) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391845) (lf 8781478923887937257494) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 13422911560) (lf 8781505956480817807402) (lf 4630814725)) (node (lf 16174686381) (lf 126455380754476) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 963886876946251860) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 112159515197516) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 125358687682646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106505241) (lf 1103478674856214536) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 6272568601973985820684) (lf 3293453) (lf 3293453))) (node (node (lf 119859250946186) (lf 918834384642424856) (lf 119859250946186) (lf 119859250946186)) (node (lf 125907840311491) (lf 819754096684089396) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 1130514567211335702) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 7231862348601457147924) (lf 3506491) (lf 3506491))) (node (node (lf 96218878664867) (lf 14630469660) (lf 96218878664867) (lf 96218878664867)) (node (lf 113813212455107) (lf 981886980462428218) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 138000118644778) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506539) (lf 6272631660065350516762) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40133852274697) (lf 819749699509993516) (lf 7453367412465659838520) (lf 40133852274697)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 8855419057754612645974) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 6272631650169745866760) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801155093) (lf 9329164394) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 15301853284) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1103463281961631756) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 693631315408535564) (lf 3408153) (lf 3408153))) (node (node (lf 2885984291) (lf 109958276907032) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8855419039062914973748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 1130525562596212762) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162443) (lf 7969849205141493235732) (lf 3162443) (lf 3162443))) (node (node (lf 1351104630041640972) (lf 1116991671687872540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 9150503904843137646664) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 1130514569493037112) (lf 131957436039342) (lf 131957436039342)) (node (lf 3424633) (lf 936833391868379162) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1269899) (lf 963869285632622644) (lf 972881980096708670) (lf 1269899)) (node (lf 34638441930791) (lf 119859250413626) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 1080983764853407834) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 828737105206640648) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 11543085080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564857) (lf 7379535393577343860780) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 7010591487311040937996) (lf 3162407) (lf 3162407))) (node (node (lf 10773348923200854310916) (lf 116555346771992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 7822338321638029361206) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1130525563267301412) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 6272631657866327261206) (lf 3539285) (lf 3539285))) (node (node (lf 8707709974640019669132) (lf 963886874261880860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 8855473093253559795784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990160) (lf 1103500669115629636) (lf 132507124990160) (lf 132507124990160)) (node (lf 109960491499544) (lf 6789167522324991524902) (lf 109960491499544) (lf 109960491499544)))))))
set_option maxRecDepth 524288 in
private def p37079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c8e8814f1a8234fc2f685a1179e04bc63f51d19ab635642f685a115d1473e8648d5f02ae34c2864c14f02a6351a004c6730012354c6d590fb083e37348e48dd6801337842018009017643248cac4131b69432605b867300d632d46b7841121923334385c5a1159d00261058673046245cc38c800900b21a6469b870b21f606ec2d08d3e9bc301dc03c8d509adf02ec05b8cd09a13058c025867b0c5a18648b68277031d1cce113807d235a452c33d86770cea18b430c81f905ea09f4146829504ea02bc8cf916d1ade34245168de104c236b469d8dc51aaa08443994de19a22340c682820b0e67053c03b840300b2030c8b980bb232a1ccc2098de0a32b104c68f4d09a32a34226b7cd6f232a472c0e991cd9aa6053c69c51cb9aa2053c69b51959a66053c6a64d6f8cf619dc0fc916d232a35bc68451959aa635ac69c8dc51a22030c399516d80fa45b2399c05904c2045415780ff0da61cca6b7c07d03a6354469b8dad00b2030c049802d0092010468691951979342633d867703f201f46b58d331a9a35bc061809300b200b402480411a1232e48cac11523291b4e3f486d2a39316842748acea38f01848b7c0a722de1aaa8d9c28d03511b9e3e286e6950319d40da8a890b8a2a028d6c675238d452e33d86770cea452c8d6807d236646f4113830103f2471e0b581cea38b0e641ad51bda36636146d3815d00b6452c0e8867b0cee19d48de809d01420c046ed81f904460bd48e1c27d236147068798230a37b46f41808ddaa37b46cc6d391ad00fa452c0e8867b0cee19d411781f90446073c01291511ac601dc8de91bb017638748dfc413015d46f611191ad00fa100c05751bb840e46e602d9172a31f463c37f51b7829e03fa8dac227053d46ce8d6919f1ac646d413e914b03da376c8d98cdd016e015c0f48dc1040a01e403e81d105e246dc057869908061bfc8b99177029e369c14a8d4aa36f02dc38c8230a36b46b48a581ed1bb646cc66e80b700ae07a46e0820503a219d417a82ff044e37a46d3816104621c6438e86990d421bfc357819d0506352c08580c51a5e00c408f8060a36746b4025806aa36308c4879819ca35f1fa437f51ada29646ae18091a4a3531fac37251a58cf619dc33a81fd0402020411191a4a34f08048d2c165039d452e8c38dc10602376c8a581d519fe01f40e991991b09468e2029182a343029c37287eb0d89467e33a8673233b01fc09f519b818a042a8ccc04b0125465e36c87c50e09465605b919381fe01848c8c6d3231f1fa4355518d8fd61b3a8c5c04500d546261d0806ca30f19d48bcc08122f146161ef83c8a30714c470e50dd810643728c0c6a50e0d45fe020806a8f731fb43dc514b906e19d45188673147626bc09f914aa2fb0a3c085517b8e0e029c35286caa2eb19d43399174a2f3088c0e541998a6238aa0c8c191003606628bbc161033945d60668142a2e708c405391718e3245be3f486c2a2db0124049516b8ce6102c8b4d0fb1c25459e52291658d26291a8b1c22722c3058c0d4515f844e45760b181aaa2b719dc3148619008a011c2b55159803a00a40c75157808e0e928aac6790c5618641a48488a2a7132451951518cea19cc8a7c07f0285453620f8528a29704b46b151498c5618841ba8377083e12ca8a3c41f0a71451631486210b05450e31d83430a1a1222899d1330e6d450631d84d50cdd05be0b6816f0c6944fe31b84e10cd51aa635487e4a27b04b40a3513b8fba1c963f68724a27318f489c44978c9a125a89cc24d04ed44de32b8637056619ba89ad0e500551cbe3f7872ea2671fbc391513188a211c2897c0fb050d1f463e886148e631cc4143478b8dde1de63f087788ddb1e2c3f786eca25b18dc336512b809e064a894c4470bfd449e27682bf0f271e4c3cd873e8f0b18dc33546a78f0a13ac353878ea24b13b430a878f0fc21f42891c49722431dd43c0c7ef0f01447e33a82cb059a096c0e4511d845602ba88dd1110c69446613291178dde1c9e3f08726a22b08f4057511388a613b2888c025004e1532887c0fb0931443611181c6a21708840e451098c7215943418488a20f12dc882c44f08dd440e00c802706b1440616590f10102059411181c8a1ff12bc25480d6a1fb0c6485e50fb8106106418c83caa1f303140754c23984616142c88c24984730bc2c38c22a1ef03ac0128194a1eb08d4879c6ff0fd21c62167c67505ae0b3a878c675059d1d0e3f48742a1df0b6c34450ed86ea19641b950eb8f8a1b62874c2d5049e09d2873c0ab005543960b381690c69438e32c841906e9438620c8372a1bf020c66b90dd88360f2a86dc27101d5436633586530caa0dea1d4c3a900d9435e2ff860721ab087c869c423015d43460658466a19f142c1fe50cd8c4618bc2594431880a10c2865c3a700d9432629890b8a18f031407650c58a161002338c4e30ce1430e31b8670a18319d45e850bf8fd21db285ec08308320f1285dc5350d1142e666684e919ad42de2958688a16b12cc32c90b2a15b020c18990aca167104c1cc90b186220dd2857c41307420dd21d2c3a500d942b61ed8411078942ae20983a106e542a60c681850055429e11281ca8b530ec42d450a58fba1e7e3f6879ea14718ac30e85b72143142c344509f887a02ba84ec0d50279426e22c845b005542660b582210361) (ReplayFast.packedGroup 6 0x1f433a81e5039544ee89d9244a4e347d4053526f809607a4936c165031d49ae36280a6a17f029c21990bf0d8549a610f85fea4cf36ac15d8dc6a4cb02044ed52638cea02040f181cca4bf1a4c64a525d809e058c0c7525ba43e1aea92cc2bb037147b603c81b8a2a3175433b84130bfd34ee33d86770cea08040ff8d038432073a4edc67513b51ce63f6873896ab1dcc3a686c08d7f1c4c3cc86be967301f40f69198940b0c046a949db82d608840e74935909a24d45aa80dd13b5213642680db01be2812426c97f01c223da425c21b03511f7e2fd85de8d531aa43be478d84364582251d19f1aad050603f8140827f1fb43c640f7827e03dc6ab82ff1aaa128c48a8119022a497209fc673109e19d409f40f7894603dc33a8a8315da18b431082df05c229cc92c829c8e6f1f843ef44a38cea2a0c576867b0c3218b4310873714b6340c69d827704ea013c251925f05c229cc59c829d018a01ac48a810d196a04946ae84d1218d128e39b8a5b0c5a19ec30c8d0304ee09d402780d91a7619d45418673159e2bb4426884b109e0c0492d9151018a01ac6a989150216043465a827d05e20a5409280b71a9e357410391ed09461c1c6af85170f321454930c6cb014d340e39b8a5b0cea2a0c5768d0305fe497e6ab91751a79340e17082b114e51cde33a8a83048e1cdc68182a504ca245406d89c49a0719d442786731a76497c69881430032031c48a8d030cf2186431580df0246047c55b8d451966432c247525f84be18643109175122a0ab4575866f09be2adc06f8d05018a03ba39bc72d0e9e1dfc39b8d3b122a19cc56786190c420ab4575866f096a137c55b80df22611cde576867515061c8c3f78737247629cc92cc2b324b1497668291d91969496e69891511a0534ee69d91751aa91dde3f68776a4b31a4c5755257848e099292ac247057d494e2f68bcea3db016c33a9177033a47b46a852518cee493e2238602a49b06f4387870d0fb21fac381871b23d6492e2b792498472178c2ec52478d2e3292922c24704c5490e6f6840d1bf149063498b6aa47f056c0e64b39a2ea01fc33d86190ce618b43108675053a2ce40a08276a47b0e2401a80648283031c0a0523b84920b8415f46cf8d9e1fac35652399aa216846ac50b9a17232d228bc12f0a2e357a336c2ff0c3218843369166a46f19dc2988423246148d620b80aea46708141038d88a2a3031c8a852318c0e177a910c271031d339e00c806a950348846738cea8d4319cc87d8db28d33016c10580a70d8e1a8438186c30d321c648f591bb0ade2a04576922f8b8608e2916c081044619d40e581d1237548ae0538d0922ed48a63ec8702a44f34dc6868cbd244b044c07f5223816e02cc656522183b207546b3521f8fb21aba90ec67321f63332906c05b2419486e2d08d96a43343ec6cb52178812103c6cd85311b41485602c80a7235a041a909c0bb014d48463f78736a41f19cc87d51d78e1a475c11a4ce783a6339a906c03100c1482e33a862d0c420bfc14f82f48d731fac35c520984fa45da903c4a70a7148168f48e16a40747a467d468b8d163202900c5c30b7a32028ffc07b2402016c8f48dbb02a647fc8b95201817602dc0598db5197a462467551ffa3d236ec274815300f6016c0e8869d014e02dc0598cbd23e633aa34ec1d100f6016c33a86c50d8e1a7435086e50ec21c0c0d0819f04fa003c00982f502660edc05483cd0112026467551fd8fd61c328c4c041231134266848702a3f7016c8f551e9883e47a28fccd97199a47ac05b90f4a3ef029c04691f58d861fa435b51f380fa010404951f18cea2f342df8bc6a30b10448c251ef8d8e029a8f6c15b039d47ae0b0819ea30b01f43399184a3d319cc8f151e7804a073a8f2c223039d371614182ff1b89478e2578528a3bb19cc20691b3a1f637328bac07f22e9002600491a5230e089c8a5867505fe46cc6d58ceb1b5a082c03a80b305ea09f414a8d3723c647948ee919f2395477602c91e1014e32f436386a123ba1b5c07f51e58812103c6da85311b75478e05e80c322a235428eec11500d6010c68651dba1f635628d9d1b32296084403c800905fe469411386770cea0bd413e829523b633c467191dd03a6339c0b191e30c0633dc2f68ae9036a2a128f1c6770c5218642988cfb081e055c8f08cad008a0e942b28192a3c3016405b8119014e1b0c36386990d421aac36b91df80c2000c07f51dd80b2084403c91dd23a233dc41b8a41015e16842088cf4a3a302ec20491d0846f08dc05351dd829e467c67251db83aa19dc5208a470b7e180452151d78fd61c6a8d9d14b00120bfc113867519de0bd413e8295236634e402c8dc5042201e42988dd1016a10248cf8d53239a030c05386c70d421b5c07f811d0a5e37528d9cd391b8a084403c8dd7081e46cc8cf8d52a367055c02c80c323ae1b5c8d986a1028a1b1c68880a7016233048ecc04300d5475e0ab8059020e03fc24a8115023237546888cc107464756021806ea3671b5436b869d0d421b943638133014e13a405a8dcd1ba21cce0418411015d0026113873302c646cc00451d38fb21b5a8d6c6d71a131f643634009844e1ccc025807d235a452c33a82f5015e0a548cf8d0903a200228e8c0a70bda08de36582370d4b1a9439040098cee19d43398009239647348e785310836)) (q (ReplayFast.packedGroup 6 0x2044ed81cf1b2e00a40ad8165042a35d405380330d8645ec3f4856f253143ce2748e0901721abc709916b02a601dc02b86751afe36cc10880a70d8e1b243ec87c50dae1c0c3a490f325960bd413e91bb1b2e0a5414692d51bbe030c08c80fea377015c8bb50f389d2384c864c21102a60aec34882e69c030aec0a982110d220bac13e84e90cf2365c14292d5240e04426bfc0ab0d5e13a4709916b02a601dc02b867513b6073c6cb802502b6085405386c70fb21c0c0ce827d02160bd496a82851bd91abe33990fb0d5d1c8690f870e8d5f1abc390807700ae38346bf84172192080c10f8229045608946eb8da11be636ec05b816102a238041d9924c9c03015c053917b0d8615bc3f490b30d56380491e8e28a19335fc20b87210cea20f40574d7f8d5e383403b80571c2e02e42028d7f015a080c10f8229045608946eb8da11be636ec0b08151237535fe3578e170172015c33a84210bbe178c8ef8dbb1afe02840a890c91be60bd4180827d052a375c6d08de5847243cc8bb4d7f8bc215bc3578e0d080a02e403b80572512368410692ac90c7015c33a89db039e36840b2821325ca35fa357c86304564b2c6f2886309d2054c39080770ce643ec357522b816e02c467746af844a08a410f8203015a015c6d98dcd1b2e02dc91585e30bae38448598dfb006a0e2403286af0fb21c7411c522b82c217642b7819f22f61c0c28a87d90e8e0b9a6f2c8630452087c10180ad09d2054c03b86731bca43ec9155297a5c6029a915c0571c1237346cb80b9080e05848ddc0a722f61b0c2b787e90bb21c6495a4de590c608946f2486389d2015c43184170bbe17842f185fb0ade477c97e8db31b9a02dc10282390e3a1f6438191ba90c7108497e84210bbe218c2748ded060219dc3034de589d21a82431c4e90e4219ec33b86751bca105c2ef85fb23be4bf46d98dcd015e01f467a81fd03aa218a8efc081015d37966f2820f25ea13a40a9807700ae382405c8407014e1b1c3ec8703084217842b791bba51247ac6cb4de589d2054c03b8de525da1a826f2c6751b6602044ed81cf02b64baa390c12f237648ac390822b25ee37ca390cd4700ee19d497b8df305ea09f494b830105fe49946eb8de51b7602dc08c820523be47843cc84030e42177c95ac5e3047148ae096812f00ee015c977922b084a4bec101821f0456089495a8daf2556371c058802f03aa49c404552fba456105c97d92fd810602ba97dd22b082e4bbc27491bb1bda4a24905522ba5de48ac11592caa4574bd4915529f83a619b2915d2ef09d246ec09780770cea4b546f68e0904560bd4203827d24160c0417f92651b9a377c6d9820523c146ee09780570cea46ec97b8df304560bd413e82951b4248ac20b85df0bc2178c2fd856f253e375a915c22b0cea0bd413e80571c2e02e491592f51c1948ae70b8077080a4bec9158dbaa5f7385c2028077245a4be61808dd6a5ef01dc33a82bb1b7602044ed822525da073c6d08e0d02b6084c97b92351c2d4bde02b80b9080a45ec2b792f3884217828ddc0570ce619d427492ef259608ac17a827d052a46ec20b85df0bc243ec2f185fb0ade365c6e6929f816e081c94f51bba5de4b2c11584e9025e01dc8dd92f325eb020c97a52f39c12101c97951bba5de13a409791bb2592101c9768e08a5eb107405752f380ae19d46f68e09045602e417a827d052a365c915c20d245546ee8dd8083083a4bb488e8daea37701dc33a8db31bda3824040822313b6072c05c8d9703a246ec978c3011b994bbe274812f00ee19d415d92c90102276c11281cf02b64bb48df92eaa5db19d40408225039e00a4339841d07954bae02b8e091b2e108405c840704264ba62f092e78ade45ea972c0a700664b8e363921f00c94ad66f98def19e613a495a52e19b5617ec6da52df9be64b763458deca5b7352c6fc80c3057604da96ccd3d1a7e4b5e95d83bca50f1a4494346cd8d9a029a95ec2bb0cea4af296acd4709d234fa969cd4b081a34fa968d26525124b32967d2cf041e08449448df8a59f49946d7928925054b36350840d1b814b1e94192c6a2d319cc8b452cb8ce637cc87d84e91bd94b2635084e91b754b1e6d782111bf14b1634882ea8a3b1a4428e52c381ee48e46b143bd8b420ef2941c20f25054b0610790bea57f487c3b852bd8b421a345e852bb841e0aec0088013026e0ed40de52b983a636ba95bc6c3014d4ad68c28deca5674a2c1048daea56345c405352af9bc23544956c16122f5476e339840b23b545c68b88238a55719cc20592a9a1f637b2953d2a7042a085c6c952a79b4e084c6fc52a5a1f6383294cc6ab25314a8e34884e90a394a862d08bbea2f745ec0cf468b8b421a2a94fd29b03414a762d08daea53743cc11c529986ea0df403247ed8ae237da3e7c7ed0f9e185294bd20b1be54a5629b8d5aa1b7013c86d529380ae00cc030529185760b928b7d16f00d14a3e1888372a51b37049318d84a517083c1028dc6a51315fc2f052878b423832942c057006a0e240315283842e37028c9c05723be1e64383819d001e00148c951df80ae1acc36d91dea2d7103c8b54d099a120682940c7c50e9149fe6e382851a7149f636581b90e271e64389527b843e178293cd2791ac5498e0b29262a4f30aec6e047538fb21d4a93bc16503f949d610c8d88a4e7) (q (ReplayFast.packedGroup 6 0x1dc02b9301a3d2128469e8df10186053c08d9231814e46b4080516f884a2f3c4a8812b0cee4bec8b78203246145be0958951179e4bec212867325fe45bc87d84051bd94bfe33b822b246145be0958673179e14a44a8807700ae47a42508d3d1be2053c08d838d22dd4bee21286730a5219e433b821f21f64ab42f0807d06d60c0467983fd1bee37b41e8838f116d4be61149236a5ef14c46f750c98a6243228f8c6730797020c1e54bcf883e04aa5e4cbc917a2170c5e74bc98cea47c45e45205841608546c649518256254405b80b101724bc497782bb25ee01f420f8d33241e14c416f850f0c5a188433a8e09240a35046cd82a3050a43545bb85a11c394bde2988cf6a5e314c46e852ef8a624bb667b83af1b694b966e083af19fd254633990fb12a1385633b8425081245a4705c2292461367e1c1842c9a67086c05749519a660544095867325ca100c294895123d2128469f8e0b023638549268e130812367a70acd3f041e2f1c6cb4951825634cc97282bb080a0ecc33984030a52143c33a84a10a6225446a0811b1c294bae2238606a5cb34cc1078151025601dc02b8673014e1b1c3ec86d725ca4af48f4841f1a7e14a406184930942040408d8e0aa5cb34cc107807702a2015c05386c70fb21b5c0958673083e14a424992b525d634d497282e723d234fa975c22925d248da95ac673083e14a42498057256a1284061810102363892974c21b25114b96339812b083e14a42498d33041e01dc0a88057014e1b1c3ec86d70d8a1fac38686c30fd21db415d850f1a6a05840de83b105ce4ad497085d90bc610c4971c5311a8348146a052e180ae4b9a95ad1e91a950b9e0a8807705cd4ac602b92e8a34710542118e1c9a6719cc87d812b234634cc204840d1b3f14c47044d33a346085c0a8812b00ee015c33980a70d8e1f6436b8d3324ca47a420f8d370a52030c24984a10202046c6dc4d33a34604ac94692b10256054410b807700ae029c36387d90dae34cc69ac0570ce647a420f8d350a52030c24984a10202046c6cf4d338102085c02b80a70d8e1f6436b86c30fd21c6416f86730cea4ad40568529092647a4250927f1a6645260e68e0183a208c2699c6c70fb21c0c36187e90d56015c014815b02ca067c0ce856f050a4524699837d1c0149fe02b927f1baa34e408d8104a56b020495652b1810204ac10c92ad883e02ba946c21700ee05443398d8923d2107c9468d36a34704ac8dd8e132346370404089db1b4e0b7c953815100ee19cc8f4841f1a964a3629480c3050a124c90a52738d8e1f643818dc10102276c6d382df254e015c33a928d043205740e7819d004a09f4142810b1a9546ee21191bb249b08a494451bb8ce6108c29481510a2e2a0c8f484a10bd636246dc8d3721e7046c5e3c28523252a0e10482131b191abe33984230a52124c0a8807723d217ac6c482e71a6d17ae11291de8a2f19cc21185290926054403b822f043e177c8f480af010236cc6c492e11a6e084c20282e781860a1490a412b8ce643ec35782e71c56383409580b7016202e46eb8cfb1c2e0c0403e8df3075e36ec2d082bb0a2e086c8df45179c56368428b85711c51145e31486210cea160c5e343af843249ca095c6af05ce38ac706840d025637cc1d78dbb0b42145c9568da08a2f1abc1738e2b075e36ec03b81290cea0c046eb8aed0d32145c54143af80ae19d404089db0446461c6d081cf05ea074410a815b04fa067437f87e90e3208c497c412b8d5e0b9c715812b24ca4af46dd412b8d5e0b9c715840d00ee054402b8217014e1b143f5870d1b4204ac6dd85a1057605840de412b85ce1abc715840d00ee054402b8217014e04ac6eb85eb042e4ac2095c0810d8a1fac34d86c30fd21adc173807700ae19d410c92730396073c67d81d102b600bc4aa808b075e04ac00a50c9860237ba700c03300c928762df85c323e204b450e4df9a29637e26bfc54f03250b9e33990fb05cd2556017808e85cf13a4357916b02a601dc7098d7f1c0236cc1738ded044e087490391ba85cf13a47008db31afe080c3578e1322d6054c03b805705761a444aa821b1b9a02dc05386c90f8a1d2417349558d5e13a470986911c0236cc15d8d7f0406054c33a8d9702c2432413e828525aa04444aa810b094e031470581211a39432602b82eb0e8e1f64381819c9c031abc8b5807702a635fc101805709d208646e680b70152276c6cb8e13044637b43488e010ae23842700c0a70d961e643e385eb0ba135fe35784e91c2645ac0a9807700ae35fc6d982111c0243cc6f69207014e1b1c36487d90f8a1c0c3a492ad2191481e05b92f0a1e749346d94e01882638026bfc6af09d2384c8b5815300ee43cc6bf9206a1e702dc0588dcd24e633d2700c6af09d2384c8b5815300ee015c70480b921e6080c05386c90f8a1d2495a8db31c0237b4113821d2377365c34c8dcc9c0313a47048e130cee19d415d86911c02086c8dd4e0189d2380470952b5a2d601dc0a98e090172015c10180a70d861fa438c8e130432373494cc5ed047143ce2748e0901721abc709916b02a601dc02b90f3240e36cc10880a70d8e1b243ec87c50e061d2486492991bda4ab61808008a533384c926c67505761a4445a80aea377180c6e685ed17a9432610886751b2e43246f682f504fa46ea903c0570cea) (ReplayFast.packedGroup 6 0x4b7e34888d7015d4b4e20f8421232a4a8428b9273256319cc33a82bb0d222f0a950c4210826387290bc423082e385a6e2c6731b8a485c0a8814f0602478e68491e31a79485e1808dc5025e086c095807700ae19cc96780a70d8e1f6436b9217249a4a4c6fc8df321f64ab494ec7df1bd94a4e10d9265025619cc33a92730a5249d4943c2bb11564ab293ac49300ae12bc2508d371b72030c08d8100a4e719cc33a8dbb1c5643ec15d92a11c19485e0979265025619cc93992171b5e37e487d92dca4e73714974812ea42f3714097821b24ca04ac09486730cea02bc45588d70d2249e28c1c3d1117537161808dc5083e34226e2c12f24ca108409586731b8a36bc6fc90fb083e4b7a6e2c12f24ca1084963807700ae029c36487c50f2a109409586730cee19d46e2851d23060aec5df8bc30b7e17fc5e05183883e36ea684c15102a637ca097c301025d1a2e68480a6826b08348bb412f825e04d434586b7a5ee37ca345c12f026a37bc09586730d6e1bdc6fc90fb1bda1f7c05782190d151f7e3398081253a233a37bc21f0fbd1ade09781350a2f104c6f74135825e04ac339862d0c4204d435b851721f647a415192d32306485c1428b970b922e5235bc6730d6e45ac715840d25491ade2018673043e177c87d85fb1c2e102c704413582a204ac03b8057026a145c95380a70d8e1f6436b8d35026a04bc20f812b0a2e4a9c33985290926143c17392e2826b0544097812b00ee19cc33a86b70dee04d46d08da70d222f0c46b80af057649d209ac15100ee015c09786b70dee4a9c05386c90f8a1e5409586730cea43ec09a927305762efc9438bc2a4e745bc0a892378256147209ac15100ee015c05386c50fd61d8438686e5025619cc33a927322d20aec0b092bb076e22ac09a81b9079a02240e8809919fd45be9828dba8def087c2ef85fb23be366c6da821302c24ac235bc151025e04ac03b80570ce619d405580ad08424a9c05386c30fd21adc35586f70826385c70e869117860aec6da92ed24c6073c0e5802f1af2006c012815b03a24a4c0be808b04be036c0758d1e9c3f0aec431c68f178504be09788631c3e100c204840525f645a270fc863025e01dc02b8673083e14a497d8493254e4c026d2c7eb0ec1218e097812b10c61024202851722d1218e0a8812f025601dc02b867310c614a42498517254e029c36286c70fd61f64372870d0ec21b5c95a8d3521f647a417392d9260a4a321e4c0830791145e3398675043e43ec9568517179f0aec4554863883e04be095807700ae19cc0978d4110c637cc6c9815321f637b46d292a71bf2029c36186c50fd21fac3558761246e0c340098bcf06fa4b9a6d2c21f0bbe178c8ef8df71b5e0e3c10690be9a8319cc20384052549218e0a8812f025601dc02b8da5254e029c36487c50f2a45bc33990fb00ee054402b80a70d8a1fac3b0812b0cea35041c6930710c60aec5e18e1f02a201dc09586c50fd61b9415d8137017a4b6c712930b894e0432983c37d00ee054402b830d00264b9e97383749a831b143f586e50d861fa43558151025601dc02b8d41260e0aec984c1370006019270fc3bd1c3d4c1e33990fb10c71b243e287950d8a1fac3b08151025601dc4319272a60b08648ef4da582a201dc02b821f0bbe178c8ef8da502a204ac03b86730cea084c85f838f1b7e4c0e15d88ab015d42fe02b90bea583015c05386c30fd21aac032800522f536966d2838f25823622097c12b00ee015c33980ab015a100c0978df302a643ec2108ded254e37e405386c30d8a1fa43f586b70ec248dc00393030d171a2c6d753038cea0ebc0e58cf303a20f440475237877a0edc6d783d1075e33ca097c403025601dc02b86730cea054421092a7014e1b1436487eb0f8a1d843ca90fb1b8a04bc43182bb077a2f0c70fc6911c19218e28e8e0d1b760edc1d783d119f504be02b812b0842100c03b8151254e029c6e286c50fd61b9436487c50f2a48dc431838d06fa1b1c3ec8703061a00440098137057604bc24983770ade067a097c151080602b4055867505ce14846a38dbb1c3e073c253812e9b8b1b143f5870d0dca054403b916924e64aec6e2523782a2100c8b7cda10a3a369a431c67321f61b243e287950d8a1fac3b08151080604ac6a08dc50a3a054420180ad015604ac03b88629b8b1b143f58761080602ac095807722d20edc1e683cf07a2381c67f804d0129218e4318e0d077a36ea290c6910a41350636187e90d562f3a69cc69115a92f3e02b800700c9254667983af1b5d04be012810c825704ac4a8812f016e02e497b830125e104be095812f22de34e41139237001104be097812b0a1e2f3c6e2916f0a6201dc3398d9b1ba2350487d814f1c12103434c922d1b6945be097812b12a243226e2cbcf0b762544339930521f6490a5e7c12f02562f3c4a88df9219234e429892fe9a7304ac4a892f7025f2f3c4a8812f249a37e42048d390012371c10593029a7304bc10d830112a22f3c097924d1bf210249679302825f1094339812b179e14a424989510cee19d48b78df908124c141808603240a47a4250920b044634e42f68dc5025e2a126e2c5ed081201dc02b80a70d861b1c3f487d90eda1b5c2198d35071a1a646dc4d3980ee04a46c691cd1a72030c6e29214a60b4a9c981c12b0ce62f3c294849312a2)))) (q (q (ReplayFast.packedGroup 6 0x9f4917810b25b5026e28e91cd00ee015c63f92a7014e1b243e287950d861fa4355812b013637bc28b9145216637ac01a806506fa0e1c1bc8df10926128428d8df2813714748e6807700ae31fc95380a70d8e1f6436b812f025619dc04d8da71a6a31f46d0409b8a3a473403b805718fe4a9c05386c30fd21c64431812f025619cc9009237010248648a480ad0ade026c9178ad48137218c03b8057014e1b0c3f486ab22d2026c85980651c0e0df41c38379256a389291bcc7f0a3a04bc0958673045a3704969928d25be49ca900c6730cee36d43018e1d229215bc9008c78a293020405386c30fd21c6433a917b02b6452290cc08110c619d49735205812633fa70ac1cd03a208da63fc51d239a04bc03b805718fe4a2c05386c30fd21aac9028e151b26058497090b31bd648f46fb4e1580ee015c05386c50fd61c34372842110c604ac3398675057622ac09b800f037207440ea81d31c2a015c8f1c0a70d861fa438c91e2a40b14748e6807700ae04bc63f928b014e1b0c3f487190842218c6cd816123c74b849244c7f884231fc2f58dae98ff31fc28e91cd0842218c10485eb249636fc1c885371b7147360a892f71a11385667491991ac931fe431851d0cea366c6da8def0426020411281cb02a24b8a431c51d025e04ac3398dd110c638546ed8c7f0e17104c8de870b1b5546f611191de9c2b218c28e812f1ba201dc02b8675082e08ac8ef82f50bc236ac13e856f25123634298820d1bae054c34548638a3a04bc6e8812b00ee015c6e3815110c6376c10b80a70d8a1b1c3f587d90dca1c343b086d718fe385493292d71b5538562098dc71bb6054409586771b1a49fc6eb8c7d8d2218043398c810c52188464285bd0b0631f2431c12f0a3a374420b924d0a3a04bc6e884171b8e0544095807700ae19cc33a8a831b1a029c36387d90dae17ac93f926710c6375a28ec12f025619cc31686210cea109428e8403081210146a091691c2a4bfc87d91e91bda365c8dd82a31a7e46ce15d828516e931fe33991b28a3b1094097812b0ce619dc90c86030a3a00248de9205025e486428e8009237a432403b812900ae363463f80a702a647348f48dd698ff015c33a86c70fb21c0c63f8dab0102088c0e782f502b609f40ce4c7f8ce643ec6e6812b0e151476212812f0cee4864301812b00ee015c3398675246e147463f9265258e4a740a880a70d8e1f6436b91e30bda4a1c5e09273057649d429451e3a43231fc93292c700ee015c0958425025e19dc3019237253a054405386c50fd61d8438686e50d861fa435581290ce619d49494c7f8a3a19cc8f19219254e48dc212812f0cee180c095807700ae19d463f8df91b264a742f692cf010215bc11b917b03a248fa63fd219254e01dc02b80a70d861fa438c9237253231fc0409219254e01dc02b80a70d861fa435592370a3a45a46d3809b00ca0df41c683831c4a381c1888373256b124c25382e71a95026e03b8057014e1b143f58761025600b4003802f076e4b4467f83cd03a2026a63fd219254e01dc02b80a70d8e1f6436b86c50fd61d8438686e50ce604ac91b90fb0a3a4aec2948d35256a4a34257849305ce4b6228ed237084a04bc33b92190c0604ac63f9265258e4a740a8851ca53b19cc6fc8daf0bda43ec94e451d80ee015c05386c90f8a1e5436287eb0ec21c3437286c30fd21aac9328425025e19dc90c8603025604a43398675083e49cc28e929298ff107c684867302564864212812f0cee180c91b90fb254e02b4055807700ae19d49748df91bda17b463f82370b4207440e58daea5d3107c05680ab0cea4aec973c1cb25c70744968c07700ae45ca95dc07700ae029c36287eb0ec21c3437286c30fd21aac212812f0cee4864301812b025219cc33a9273250e4a4e8b48dc124f24aec9498bc108520eda943c6730bda1a446425237884a04bc33b92190c0604ac03b80571b8e376c9438151042e02044ed80a71b1a1b1c3ec86d725a249fc91b8dd6a4ff19cc29484af0926128493f523782a201dc02b8217014e1b243e28795246d4b46097808113b6363410b8151025601dc02b86730cea02b420f81cf1bae056c348917b190216f46425219884a04bc90c842125fd4866212812f2432382e2108e0aa43319cc210921923c705440a791e2a4331094968842100ee015c90c8d930bd6081c6d7816125c217842ec80a90bc608dc0e881d503a633cc8cc8d70a433109409786770c0e01dc02b842525a2082405386c50fd61d8437286c30fd21aac210812b0ce619d42ec92e305764a4c09b8bc10022003c21492e1076e4862971c42525a210842ef822524960e3c6df52d1825e01dc33b8dc702a210842f5924d1b563634541816125c2181c2ec52cf8bda31e2705c6771c15492e03b8057014e1b0c3f487191b12492c960529d9bda168463f5293825601dc02b9308a50f19cc33a92671bb62efc5e185bf178131e63398c8518fe171463c52058bda2b42864d2a7240a46f26e2c2bb14fd04be0958673025e499410d8dc508064b4494490c91bf202bc46b85c9119d43268b5812b0ce619d494392729b8b3714949815106024324684529386023714097821b24ca04ac03b805725a64a2496780a70d8e1f6436b929d25264b9c971529d9bde37e4399929d015d4b9e339867526054b8e3398dc11b5e) (ReplayFast.packedGroup 6 0x1b966e68dab0b42376a2f5c421249a1084097919f0bd51b5e22486068bd72a0c04d86731aa635646a780b70bd614a425784a11a6235740aa90f28bd7026c2f58d5102c201ec6a980b700ae04ac6af91db23c50666339867500fe050c06391751a1a34dc0cc8d888d9714c46ad42e3a5164acc6d5419982264832097c09b01ee19cc17181991bf204bc2d092a8825f066409782191b5d066633990fb05c606648cf93050d3b026c9614199813603dc339869d0332499495091950b4243ec2098e088333026c34e86cb025602b405582e30ce619d495386d722ea050c01280bd018e073c87d819908261b9236bc4131ab51b2e05680ab013603dc3398675082a468c20d8d5b1c12050c2d08025039e36d234ec0ad01560b8c04d86730cea107c095869d24ca4a0c4a891750286009406381ab21f615bc9329283013604ac05c840301ee015c1b486d700f2029c36186cb0fd21e6435587c713b616844318e110d22179c2e849db8172015c6a58d2f1c5e00c4089838f00c51b5e33b84250bfe37046dd8dbf0d22179c1c78c0a8d3b026c20f812b05c64a9c05c80ad015619cc33a895122ea050c01280bd018e073c87d81998806026c07b8057033201e405386c70fb21b5c4ed85a11b2e34fc34e8d1c93b7015c6a58d2f0d3a369a0ccc403015a02ac02b805d0332362469b807b050a029c8d6922692a302e420180ad0156026c07b80570ce619d46b190fb2472356493183af039601ec6a68ce503a2029c01983d123ea023a3efc5a11a6d1a76142922485c71adc10f809b08421a7417186b701361c2c3b0c21f084244542ef470b8cf219cc33b807f00fa020c67283fd2306356237fc2131b110b8e10f809b05c6355c03f86f7884202ba171c6b7043e026c21082e30d3b356c218c07f015d0b8e210924d043e1adc37284210bc215bc34e820f0366026c07b80570cf219cc33b867521f610c403f807d1a9e35641fe84050762229445f82e3255d10c633986b70dca108487d821f0bbe178c34e820f00f2026c02b90d50256350405386c30fd21db42188e11071e42fa218c5e30d6e1b9404d80f7076210c2372c09b0172467c6ad469d8d6e026c34e92651aa201fc2108d328d6f105c37b412f813619cc33a8d571b5e01fc097469d8d3a087c04d84210bbe178c8ef86a11b6a35446c48dbf00f6101403f8213071e4ab409590be8d3b02c405c92ec8333026c33986751ab236cc097d1e7028504ae0aa81591a8e45d46af409b8ce604ac04d80b7017204bc0cc922b1ba201f48c29207077a1c2c8a543bd845648d20ccc301025f0ef4095809b016e02c405c812f033219cc34e92f719e637e46f9918525b91a7633a8673025637141dec12b013602dc05c812f0ce60ef49788dc71bb634e46eb43bd813602c44a8809b016202e4977812f25ca04ac33983bd1a7245ba1dec12b013602dc05880b9025e104c0ccc6730cea37446f78e1d25da0aec5df85a10ec104be09784170dee026c05b86750ce604ac1de8dc51b8d04be04d80b9016202dc09586730cea37446f78dc525d9026e095812f0136100c05281990d6e452c00486e5237a1a7496646b78332026c201812b0ce608ac37f451d80ae37920ccc09b0a3a066495586b68333066415d8675025619cc53f451783aa2c0a0ccc09b0a2e45ac3ef8199081a14c4431c67325491f7e04d851d0ce638742068761a1f63822372d1dd1bb5145e04d85171b5e1a841d6840b237636ea28bc4030bd50ef62f58daa813704bc09588630136145c8a5800921920ef434ec05700ba19cc33a8a7f15aa2b3c2e281b50b4216fc87d91f8877b04bc04d8517001243248a58863025601dc09480570ce60ef48de8d8915aa2b3c2e285bf0d4247fc8e580a70d3a08da1dec09b0a3a218c2098db504460ef228bc09b0a3a04bc09586730456145c37284170dff210c05746e59c16366a28bc8630a2e081404d867504560bd413e851d00ee015c8bb87070dfe1e643f486cb0e32029c11c81530bc6485c2ef4517813608ac431851d077a105c94488630a3a026c11583bd082e46f42f0856f25ea36cc33a82f504fa01dc09480571b1214c4919868b23fe473a1dec67505ea09f402b8db50102276c8c381cf1b3607440ad82072361026e431851d025e04ac03b80570ce6473404d92652566029c36287eb0dca1c343b08517178631f46fc90fb1bda1f7c2d083bd0776004c1e681bb03a2075404c8cf298fb4acc8e680770ce619d415d88ab026e003c06080c3037207440ea81d3241e31f496c92b123d249ca63ecd2f19fe31f46c24bc38a2e14748e6807700ae218c097809b24ca4acc05386c90f8a1e5436387d90dae04ac33986771b8236bc9698bc30a5249cc34886011b7e17a46424bc39b8204ac24992750a4249ca28bc51d239a01dc02b8863025e026c93292b3014e1b143f5870d0dca2f0c63f85171bdd31fe114851d025601dc3398675057622ac09b800f018206e40e881d503a648d468f8cf71af231f60278092978749946da8517882e493204dc51d239a218c095807700ae19cc63f92a7014e1b0c36286c70fd21fac3ec87190dca1d84381809b0a2e37bc6c98df921f637b48f583bd0ade0c3c8598dea8a2f04ac95386730cea0aec5df920f0a2e486c6d345178a3a473403b812b057604dc05e86750ce62f0c02b917723d6)) (q (ReplayFast.packedGroup 6 0x1c2e2988a8302a2002465e8dab1b1236ec02d840b09d245fc0048cbd0a6236ec03b8ceb0166029c36487c50f2a14dc28d8db90926125469b810d004e42aa357c6c9014d0ebe04383af0d5e362415d917f1b1a36246cd867b0cf219dc33a81fd07fa33a41e881d516011abe04383af0db245fc3574707880a484a357c4230ce614a4249850f150619ec33c86770cea07f41fe86af05761c1c6e88cf703aa2c1458183b116011c1e202870719de02ec173920319c51c1e20282bb00b6054403b8675016a0f440538b010d8607540eb87e91ad61db4022842d0dff0df403646af950636ac6758db50166101435746d9a2fe17aa363c1d123e517ae33d86790ce619dc33a81fd07fa17ac15d86cb0d8e374470b81d509d22c0a365c67b0cee07f4339867519de33ec27485c116051b1e339867507a22c045d881d509d2375a2f5c67b0cee07f43398dab19d636ec6da84e907a22c542e0d18b15010ebe541815100ee002465d8cd1197a330402d80bb080a0aec0b080a70d8a1fac38681b903a207540e98cad1972066603e9198825f00243398cbb1966337485c8cd7050a0662043c0870012170465a4087810e00242e08cc6810f01dc2f58675010e020410c81cb03a20ebc9318151237e1704004812f199917062e08086825f002466e840d1976016c09746a38d2e321220ac415015d17ae04384212609170633a80810432073c1dac01b00d504be0048cbb19a232e4656821300720f4405a80a1a4e2023a043c08701422f0c6ab40a182a2053c684809ba3d234f2043c0a11bc218b4310812f0546026c96185c1010e37b46c98df91a7a16842f580c302c2016c3398b952596107c2948493020e1b643e287050fda068a043c62d0c420a8c05086730cea0aec0438d971a7e384c02d816101860a145bc8b770d22171470681a3083e14a438384930f321b6c08340878c5a188415180a1010e1b1c14292bd1a95021e15d86730cea222c4468b7516ee0ecc27487df0b420ed40618da71c56107c0b0852909260b9c08386d90f8a1a8c3888015037200b404381d124091b1e95e8da68b83026c961862d0c4204bc15180a10ce636bc6d98d891a6e3704142840d0b82107c294849305ce14c40048cbd0cf219dc6da80b519d6010434e83f70d430e74037469d80821a6603e80948b8319cc6dd92c903331a445cb409b8c5a188409782a30cf219dc10f86b7013603dc6ab8d591a9e34c46ad8285084202bc03e81990e15026e35b821f0c5a188409782a30cf219cc33b85c10842178434c92ad0a5201f4250836b07fa026c6f692f71bee33cc6f883d1071622da04dc6730cea0aec44688ab115e22941d8830901351a6635b821f0c5a188415186790ce619dc057807d07fa1a646f692cb1bde460c67946998ce619d415d888d115622bc45292d507620a146cb45eb85060c246ee45c98c5a188415180090ce619d465d8cb3198e42e48d945c18d6e087c3168621054619e433986771b5e36cc6c48d37050a1084057807d1132225c0ccc3fd0762223a097c12f03324b0c2e3862d0c4217022e3c0090ce619d46638ccd19ba0aec2d08bbf23d242e20ccc12f0012087c21085e1015e47a400b81990b8e32d20ccc19906d601b22e3c0090ce619d485c8bcf198d1706184829b0a3b339c085419999ce04320a1c4e9001219cc33a8e1f198d04be0508de1001232f46d98d8900b6050c6e0840d0946029c0978009197a19e403883a10331128e36487c50f2a128c8f48dba894736cc6e0840d1aa24a8c6d7412f8a6204bc6da4199874614e2039c04700e5050e0048cbd043e10842f080af002e007c036836b021904be05a917f19d50286050820f041a364a050c6ff1b5d026e6cb827f1bbd002609783010142026c004812e8143467c097809b0cea089c17a829524ca050c8e7869d06024be204dc67321f6467c2518143013a0284097809b00ae19d46a78d53033202048c38223039e074417a815b2385066604d8143013a028409786750d3a354411582f504fa14742f184210bbd00262f580088287483c0a192650332467c097809b1aa208145024199a33e04bc0a18675044e0bd414a828d04fa499404d869d1bc2355469884a31aa64784201924c8287050c8cf80b7025e026c5024143825e050c101819922ea482a0ccc12f0136353c1038a04828704bc33986750d8e01fc0a1802523ca0664251812f013603dc02b805d0cea1a648a586e5081a171c2e085c90d422a240da91f88d33066420186c700fe447409741998d8e04bc3658223033201e403d8db28333026c07b84a3025e1b1c365822304561b948a58057014e1b0c3f486ab0332168434c8d968d9745d4905812e8d8f128c04d8d531ab2353c363840b080a1b2c6af46c78136356403d812f00ae19d4053922d0d8e1a746a887d904561c0c90482f489470c04097c09b094619cc87d812e90c717b421745eb883a08a497e412f8bd6218c2f592a7025e467c04d8d630d3a354c6ac8d4f00f610344a88bc382aa04ac4edd1e91a61254605b8081013603dc02b8675014e1b0c36386c90fd21f643e286ab0e321c0c3ca89511a620a14345819d0b7a056c70a4951816e020404d867523d2357c3488951004a03140e68d0503a2483411a81210bda4a546ae4951813647a46af810d0926147a431d265233e1a723efc7df1a95) (q (ReplayFast.packedGroup 6 0x2465846d9801232b2365c00919691b260048cc68d87002466d41f383e61a2204ac7cb0e29024e03e809501261b0c2db86c785b607e2362c1930b661a22361c07d012a024c2db81f321411ade2db83f68cd7009c1ba461980fa024a2f5c7990e951456109805b02a24a4428a91768b931a1c18545c18232053c28bc28323250bae1098151057645dc17585158e061f643a344a389463e24140900c89470a1413f8f98884f0c0403643a9801232cc662828319750b8e33982e3075204b45128a1d14410ea633a8bc885c7320463c85c318ed09863a68762837328943498a22825f1fa4371412ba2ee06d48e040878cea340a036d19f00da4994043812b2585021e043806d025e371c0048cc724ca36bc6f6867b0cf219dc8c5806b1ae207e40218041008e074c68c8cf304c237aa097c0090a2e331a043c12f07520aec0369265010e0b8c0a8867b0c3218b433b86750616462c038806b03f2010c0208279084e128c13e92910e8a1fac0dc8dcd1a3a33d45408145139906e695e8ddb1b0a057c0dc44a38c32188415b83a30cd504be043806d24ca04bc213c12b00d904be0048cc1199a19dc66e812f0a62180c28a43a9810e01b49328009197a36cc6d5867b0cf219dc8c5806b03f2010c02080471a1a33ac5408db104c30ffc0a283d3139d021e03692650cf619dc1d48261084e462c043821b0945109e0048ccd257a3372130c06d24ca002465e917f00da49946758009197a36cc33d86790c3218b433b83091b5a462c6b3827500d6010c0238d0d1b620ffc0a2826107a627521d4c06d00120ea428b8ccc875301b41d484270a2f45fc10d92650cf619dc8c581ff09470904035801b002e06ac8a880ae884f0aec21382bb00fa002433986751a66108c85c8a7e884f002435b8cd10cf219cc33b8675195a0ff41e888a5176242e42118d3287531adc0369265001219e433b8cbd1b6a0ea402180450082456c0238d0d1ace0ff46758db107a205146df855113ed0ea6004926500d632f21d2c163032504ae210924c810f45fc0ff406d810e01b46ac812b1a9e355c5418d530a62356c05d8405001232d402d807b1aae462c6a683a502aa276a1d2c009196a45cc28b81d123e63392095c06d1ab201ec0438d571a9e2a0c6ab812b1aa6016c6af91db001232d48c58d4d0a2e45fc672409b8102429a036c08700ee01b46f68d931b8e109c6fc9243074a4bdc05d85ed01360024663918b1ae2081c02d823703a60ea46d744279b26371c0048cc7074a4bdc213918b1ae1109e2118077084e026e0a7809a884f057405d8405040e016c383917b0d8615bc3f485d90bc21c642f18225257208d21d2cdf309d20024663918b0752371c6b8867b0ce619dc6d781f903a628ea0a1c2250bc1029e022806e80db01dc04381511506050c0368531074a365c6e68e131c12016c20480bb0bda029c36187e90e3208e46e643a5810e050c03685311506054403b8427081a128c1d285c922fe462c040867b0cee19d42e045c9801232ec6b78cd100b6171e05385ed22e1128e03b8151150619ec21386770a62180c33a84a30a2a462c0fc85c71b1235946cd82bb03a617b458345c78a6214548c5840d02a201dc8bf805b1502474467b85171af114560048675197a334415d85a124a5128e11686750dca499c45792ac884f14c40048cdd1bb638748c584050176128c21386c719fd0ea6040867523160ea4035412f801232f485c92b119ad01b60a180871506054403b800900da33346cb8dcd1c1a462c02d916b1aea145c8bf8cf480db021c0a180090ce601b428a85c719763684274869111aa45fc09745c78a2a016c097917f001242e466b86910ce62b52097c40d074a0204541815100ee19ec33b8675025e462c2e0c201076a073228bc1d9016645ca097c0092172335c9118691014e1b243e287490f2a0ba4290827d092604440974515874a2a0c0a8807700123374715918b22d6128c8bf8cfe8947361405981d9084d0e9604080090cea33048c583a50753006c0208d3b03990e96004806b198101b6043800900da0ea465d8d890db246241d243a9810e050c0368515081a18b431083a909460a8c8bf812e894710341d4807d0286021c11680af0946171c8c486d88947002465e84130db10ea602d808700da050c541815100ee0ea41d28ceb0166128c0534515801219ec33986770cea33746e092791c56462c27481f91b0a074c581406d801233046d5806d0db1109e8dc8da68767020433d86770cea469c0e541b9857601dc38692bd0372075467f414382860ebe04082250ded0ea604383a9074a172403685ea875319ec33b81fd0c5a188415180090ce632f46d58d891b7634dc27482850b822be20a1c0871506054403b8009028633346cb8db300b6058415d917f1b6637340048ccd0cf619e433986770cea07f467a81d501662c0c0dc8b0b0e1a1fac36280a70a2a38342988e0907fa2c0421383d515fe0e746fd4143810e0ebc298870b00da0e948bf85310012050c66b43a58576021c541815100ee19ec33986770cea07f41d286cb03aa02cc5818861160a13a41d98da1014e058493e43a5801219cc33a90b90a2e32b2036c2bb0ce614c4004867b0cee19d43158cc11bae13a4455918b03f235ac58181d719de010404b916d00da0e941d491431a22372c6ea846d176d) (ReplayFast.packedGroup 6 0xaa6f5c5491bcb196c31a41bb840a057c0e981ba9bc303340874ddf883e0de26dac4191b691bc6378814a9bbb06d42df903e9bb70bb412a82c89baf297452f859114ad375629d85548f531ea43ce4dd18a121a226e6c5090911372e32b912c81eb117427d40ef81ea00640774dc78c5e15926e2c4572285370629283c69b77115c2444db989be365a6dac31906e936ce2a98db18f421eea6d7c2670c2215626d6c5ad0c0d0d862a381830acd0d5e1ab801d06c136ae18983589b4f1e1431185669b431cb41314d9f8c6215aa6cdc4110895365e28284570915364e12790f09b1b1ddc3cf85530c1e11ba6c4c457091d361632e829c9af30d246bac455091935c61a484909adf435c29c4d6b8f7a16aa6b3c62f0ace1594029831506b1359622a848a9ac70b643444d5f85b209da6aec34f0ad5356e3bc873a8ecb1edc3b24d59869244226abc5470a8a00aa6a9c45709f1354616b86889a9f03840a54d4d847e180a68cc247058134360b281c8894734642518d0d2031352e29e85aa9a8f114427746f18ece1bc26a0c07b081a1d7a69fc07d015d34f600c818e9a770c441cd83729a73013434c4d3787920f2c18990c49a6b09c402781949a6334d40a78d309a6b34d47bb81571fad34d60aa815102b23dea698c15302a23e92697c0b9016202dc77c4d1f8c7a18e40ca4d1d806a02dc1c480649a33128c7d04d11819a042a686c28505064162684c0cd027513ce279888e9a0b034c127813a9a07055414280fe99ff1174281852309f133ee063813a99ef06440c9825104ed2f0e18884af178533d605a803b07aa023a2cec38b0cce1672540c1d302be2a02677c241015a112a675c03300c915f601380c901960dec2bcc5790afa18d2674c4e70a51339e2a6863483db0c1c184916d009207c40f6869918fe143431d8cd6863b0c7418d863499cb142c1fb4ce3a31e067a30ac615057933763ca851e99b728141ac4cd7860e1a2266ac41306e933461d080708f1f1ec43c784ea999b093413a4ccb883e0dea663c01f0215331601280ea998300bc1c183d500c632f692d808c99771ad43b984328a2b09fc28a4cb98bfa1a2265ac53b0ab132ce10891ee996310243af4cad843a105263fc0ed01ea032413a4c7d89a611548a14c7980a60d6263bc10d004e0dca5e7c2070ae217a42e64bc98456434a5e1c41f06e50abe1578134977f091c15e4bb787aa02325d8c41306e50fbe1f78698972b0c441ac4b7780520d6a5bad0e503252c5631b86888e83081c2b885e921ea067a30ac7410c292c1e0128196960b11b40714b0386220dea580c4930ade0dea57fc50d0d112be690f80648fdf1084858470f8fde1c3a39ac41306f50abe3828735055d07ee11586f683ef07ec34281f6950711143034a81840a475c0dd4a7f8742029a511c31106b9287635986a504611c863908064940b0c5c18a863483e707d40f949db80c246444ed49f78e5e1c8a4aac2a102191fbe91481348127012404942a18cba0a6a14cc2990c4e0a82095c05b0255028603a80a08fd7016c8bd468b80b61a2a3f4d0e309650bae02d82ea8fc301e492c47d98172367a290c40f0a410b9e10982e68faf18dc86c47d5809e43da3e8c67522011f2e03a89548f93002485c47c7809e48823e2c67321bd19c631b867080cb015c032406180ae0182033c05700cd018e02b806280d3015c034413180ee04c20cec05b0339023e03a808e837701e40dd413380ee04ca09bc077026d022e03a808a877301ec1dc41a380b6068a0cfc05b033d068602d81a0820f0164083410180b20402081c0590205041602c810481ff016407f43b780f60eda1ddc07b0775023603a808c837b01e40de47b18fc21f423d6c7e10f591e863f087a0802b1f6400a479b8fb21ec237dc7d90df51b463ec86d08ebf1fa495b474f8fd21d7a3a0c74f0e811cb63a7872c8e2f1d3c38b46f58e9e1bd2370c74f0dc11df63cd877c8ed31e6c3b4475d8f361d72379c79b0de51ef63e587bc8f5f1f2c3d747678f961d9a3adc7cb0eb51e8e3e587a28d3f1fbc34f47b78fde1eda3d4c7ef0f511d363a687c88f6b1d343da47898e9a1e223b9c74d0ee51d5e3a687568f331e643e347b38f321eca37ec7990df91e563e287948f0f1f143c347358f8a1cd234dc7eb0d351d463f587508df31fac37c46158fae18523e9c7d50c291f363e986148d3f1f3430a40158d3e005234dc69b002904d602d813493b7030c02c91b6939f013c07549cd8ca644fa4a8c65522812356040910a916f020488643c581060f1204bc07d012d159e31c856684f318f413c43c781060f1a0e7c081039d071e04081c6839302040e441cb8102072a0e6c08103990b2e33a82ca891718ec24544fb8ce613ea27ec67309f913fe33984fe89f319cc27c409980fa02622b2c6390ac915b631c856c8ad318e42b4456b8c7215aa248c63b0921123631d848c891318ec244448f8c76123a13bc63d04ed09ee31e827a84eb18f413a466f8c6e19ba168c67505a10b3633a82cc859319d4164488f80fe427209ec07f027904ee03f813a8a0319cc280488b875a109a043c081010d2186004921c8fdb194c3c247df8c7a43a23b1c31921c11d2e02390ca8e93002466a471580123342388c00919991c360048cca8e170024662470780123302381c00919791b960048cb88dc7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc41e481d911a0a1c6638083003e005c03f8881103e22a440e84df114e03b43fe844f01ba03ec81d8f251e5e143c274853309fa22aa40ec287110222a4421888d198e02ac054866f0ca622b42f082f5116a22bc2e2881501f61ff240acfa71f3e09fc7c747f7850e331c40e88231102210c41688670fee19bc42f886c8fef2054041801f002e01fc26f80ed10ca1fdc22780dd01f640ec7928f2f0a1e13a429984fd10d1217e66380ab0152194c43585e105ea21c42e282e11f4e4174141901c905b0a1c4218cc70152020442f882d036a0bd441a82e11131217e14388431102331c05580a900fe230c273812d05ea14a442f88c7036a232c28988de918f020403f8fcb1f8609fc7e648c3850e231c46881b51102020c03f88cf119621cc28184fd09fe230c287844d2076202a463c2e111b6432c2818881010601fc27e84ff119a45a446348db90e6432a468c843198e02a404082f51131232606e9100913340047c98283205d208e40e8823050e02ac054808110de20cc44c882711c20bd447285df1bba237244cc8bd011222640da88dc9133331c054807d01023bac75f828105ea3bb244bc2d904e9136e26d903e912b225476483cf1d8922561e883d31f5521de329912c90bf3f4c7bd82831f8d210e054802103512076411889f050e210c440881d10ee217a440c4d9207d21de451812d09ce02ac040807f112a14a42898fcf036a2262421c287010601fc44b850309fa13fc312852f0cdd208e4119058904f142c4644823998e220414391451d76429c439863b104e14244118688904f21cc41585af104d208e16c88230d261a5c03e807f11b6232445f808922b6427476c48238d2e020403f81b5108621dc1548fcb025a208c46488d090ef221c46488769d77451476990a71dae1a4c1438cc7010601fc75d8cff09fa13fc46691698a1e113481d88109d771a4c8b488d7117e04b475d51698d2e2324429482790823aec41381b510853aee054807d004201fc0448eba9daf1a4c4634ebb83523aea6eec2e11bb9210e041807d0102022477783b110853b4e8a2850b0a063b5a75dced91d760a0c7694ed78d2620d43498ed722b704b446b4ed78d26331c054807d004201fc0d482f5117e022476b47d38fa645463be846ea2971df43e951498b5a1a228a2c69310e123262d788c8a2831a5c87b869311c544be26e8488a21b1554884c7a30e5143de16d807d010208fc86f50e9848a036c13250bf848a0992836c50909a23592799c5d10f324982143c2871db7215c349885a9daf3aec76982851db522ee34b88da9047208c09688ba9da31c9492248c9810601f422383fc912714f42aa48818152020c17a806c90ff01f4040807f025a02247688ed703a63b52415c69710a5209e85f882c8ff714f40da85a6850f0a1c40982b50ff61fd240cc4d510f51fee06d8838850f1fec00f8017056a03ac1528cc7010201fc413881d103e1fcc40c824904ca1c8c39784df050e20ac43dc6550f090a1e124828690e7020c03f850521d1209e41e883b0ff6007c00b82b501d636e443f47fb856a0a943fc8881111a21cc449824704ca1cac379877d103a1fec041807f028e04b444b850319fe13fc44a844d21ed1fe6413887b0ff20384402487b81ba036c43d48278fe6206406f88269103232400f8017056a03ac1528cc70106020403f8805114e209c43d824904ca1c8c397887f19fe2304143c65101f6220414348c9902620f400f8017056a03ac836887f998e0a9415a80a9004206a48848e0d0492020403f887f04ca1c8c886888101f60a14464812d1e65220679382bb1e4921fe03f888110fe04b407d8f24a21b09243979211057e04b4464910b8ca244ba884c24900fe1fe44048265025a1c8c7928f3324220a1415f506d803e005c15a80eb015201ac1528cc7010601fc281906d09fa13fc287844d05ea1fd4124903b10fe233413282e10e563cac725877d023611c2880c44f21ef12ec238503b8ca203ec25d80dd0932400e89084709f2b06d41d8903b1f2a0a1480150f58a7a06d41d885aaa1e711c47e0c2651f7f1cb43bf4ed180fa020403f8ed11f7e07547e050e988ae13fa871c02f00c1438668f81fea1bf16c40fe50d98f7a1cf2869c7a30aa5432e46b82e1112d43260548240a17f04b446750b98b22214a858c0170042064a84ed09d1075429e34988349ac718f46b1509d855220e2836c08300fe117427f5063805e018c92d87ca93ef27dc14350598d26228a354c6a908e140fe32a866ea03308840b581aa88f73f5c0b1884b0cb6086c0c98241031e16b42a1856506020c1c1268cd70c6a09dc14e847b218d3f5e10d915c9f5b013404b4fa595662a7c1948a8c9f4305c40b986349f1301e410292609eef0f1c1e5850701e93be603d840b0ebd38be109815923dd38ae831838320d9389621083789c3f08640e44e1d8432078c0b281c697ff16542c88bfe97f3162c2c7858717f1302e34b86931815385e29e85589c2b0f441e78eac973314ec2a08b989c273acc08d8e9c9c1b195426c87849503168454046bf83aa1afa705c38d07063eb2704c04f01e11afe04586bf23d9381e1d88edc9bf715fc0d84b05807a2c126fcc5a10b9d37de11180ae8d9f0e1c23686cf00c537ce05f80c31d3d1b3e36780e29be301649184def83aa05848f64ded80a6) (ReplayFast.packedGroup 6 0x49fe19083130ac905ce0b981650acd351e0968d46a4fb0d144335279853a49d6066813ca4e71f74392877704ca49c63098470a4cf038406f88fca1a3434431a526580560974931c4610c6936c629e8db1111938ae7158e7ca4a7111c69b524d8c2e1a2291fc43b247b107430151339a3244cc9224db19b6216aa91cc32b220d0f0e1e1850709f6141c339861d21dd37de15490be9ad71cb485f4d2d86a6062c2b543c38252141c1e086730366020c1d683c32472342491f9249249a37dc91e923121de18dc30f86170c720a8c9238d6b0d2a1a4c6968a2701c2315a6b5d2530d2e325c5eb853d1ad5494e5ea8bab18b232a451482471a320aa4070873b0e4e0992923d2470d2a1a4c6515247a48e329a696cd251a2e1a44696524d888e04ec01281cf260a089430143c38a0e19cc87792390c7218dc91f83c3249a494c92052598d261a5c5b85253888e08fc541835d08014936283867321de0f0431b81e507be34fc11286032483490c34a869716e52db69208b6ca4730f0404192389ad734646b5873ca4970aa41568902a2df45bc23a524982d608840e7524396e21a4c5b7523f803204ea91ec0c701e548e60e080aea46f184c13252338d2624ea39bc7370ddd48c611285dea45f19043238b3e9e4b02e47924131841204c2072c03d01c939163228e449f4f19f47d34e2f80b638ba28fc4070a3d15f6210857ca2ef00e48bb4ed982a63b62454c63b11512ffe2c38bfe976f02d45db522d843a02ba81dc44f20752a0e2d78a82998302d4660452182b21482897c509225d47ee0b691faa36f10148db522b819a4c2a6fdc5851ba91f2e1148dfa8f8b02c43e5400980121f12900c24f2401208e16e882287df01241f752278b6216bc04c52258096025a90dd21b0391488e1e483c708ae4886189848ea43b006c00e81c9015a0f1a90dc2250432181290cc6832415485e2119213844a02ba907c41f094234ea88cc245054e052406d9118a41b05e40ef520b89ba14e2904c2550535481e06f9100a40b137c337520389a61222900c2d50591039623680e4a3ff009400c8194a3f70a240d651f982c606b28fac633053d024e0f68092a007093c16a82ca9bb705846ed4e45889e391425c9002a3db0cb470b4e458972113c24d48078a12122a402c80f100a12e44034123824639128f5c99712e60cb44c051e18b2647828f4c65d0cb60dda8f3c5930b1a165c64551e59536162c54a51e3952647862cb8adca3bf0cb41958a8a9807300c1948c2697f316142c9859118012fd65fd8bf917e94776254914ca3b7465c08251d782ba084c0ce51d18086431a8e7c16503254736281845709f5028605a84090141472e31a8a052387152c01551bb86222ec28dcc94f12760aa44d651b7861e0f3c1db51b385ea0b4c87848d582d623527d5c2dd1f5546c64d789c102f226c275dc5030279176e00e8ebb049a03aa2ecc5d9015a176a8d6c04d0c31469e72781191e61468e3b8842c8df71aec37d817ea3331434247446f88a211ba8cac4f50279464e0c7856aa3130fd487751858a0e0ff28c1c62f091d45ee32287e30cd145de0ec808ea2eb16b4433517185b209e28b7c77f0e5a09a28b5c50901d945a617f806c8e3705843f5420d841a47ea37cc6f90e35456e94f87028e23222c3884e8f9d1e0f4c71f51458cd21a7c3ed51258a86159a3f2c75d0fc943ce3928268a1c314346b250cb8b6e43ba853c5ad0ac941763a886aca0b314ec2a9501b889e125a802c5071ac53f4e32b82b322593f3e2da86889f9b037c23a482d905a37527e5c1a3232e041a7e4c2d50d113f1e06f92570e561df48804fc39f7e495a7d5c5b50312367c13a4fa78d0243827cfc06b003606a27c9c2070fd5145e08c85169f1f18bc31981749ef70b5c1654f2f82ba08540cf4f25885a2be657c87709ddb01040374eeb803a008c01487e1a1361232389c42106e91ba618983c48d7f05bc0d441318576075437481310006003c35f46e98dd21b9c38986bd0fc200140454ed989d204da76bc159042e4b1235fc2050d7d3b4e02c815724c13b2617f830505913aee22f8ddd864218d26edc20d034536ce0aa81069b57135c84f85389b43107419083c68f231ef43c84ce38f6e1c8a5a8c10d054528061698dda93af0eb42d248d191a2236c47980df1401236e06d80e112f5234649889d701ba2d42466c10d1197007c05748c78356008405748c3849204b489248b1811220ea456c67505a61a22454c455114f197431a47358e6a0eaa44cc4e122852236195886d8a7a154a305c60b0c1a43ca435c45d1b6a13e2434c3290b2a154a433c5430ac921963b487a490b7159c2b280531b55214e29e8db30b49212612980e704f120fe19d834d005520ee0a6878b08e5207640e87f7050e331c05580a910a620ec42482f50bc2216c41f82e10b8641741418fa6907f02a440e883f004206a417a808100fe40147e482bb2035214e87b885290bf3ffc80685a1202d20fe3fb90f710a6217c41f858b109120fe42f828710ae21242c68671107d217e40e87f721ee0b6c14380a910be194c17a885310ae02ac05485911076211442d882305c2213c2ef909d0b7e417242fc7f721ee214c34b8287225a215a421c53d0aaa20b66d087a6904701f404085b5031207fa40ec7f721ee22c434b881d1165207e67180648fef)) (q (ReplayFast.packedGroup 6 0x151c0ba50a5815a09026fbd2a307fd324631c914899170d3c613c313078d308615691b898071134309928b091d30062d68b1496a30bb412a8b5096db113424447bb8b061e0e21083728de316cc93e44f794020bb497743d78e4a1e0a177c313217906e617787bb05de115c28281b909be36e429c8dcd254e11245b3931883730bbc31d8505173a115c27d812909ee22b490c8b6d03720f5c597869316590f5e3d0863b0a0a22b42d68c01075a05e46018693180a2694615832901b6022437883d69807329c61689a70112036c1568c0304d130066488693191d2e762d88d5096cf16b4593c41124fe0f1a398c6750e6113de17784f70a12137c29c8411254e494c1e3845706263732589c6830bfd21a610d860089ef0bbc27b87bb8f4242f40148027003a0c7c3dd4865804e007407547c18cb6152c31a47bfa1e20b2c11181c88f77142491047ad855229ba3d0c63b0b5e1434456473782f228ea398c255115113de39b8a5f0e6e0bbc398863b0a0a22b42d68a190a7a16c44e88179145616bc4fd92b1075a48644f9931b065213442ac88fb14221e9c3d6872d143e13dc4f38245054e098a398c73705de1cc431d8505243a22b2398c2ef0e6e1414958863b115a16c42d685af08ae13ec43487c1025248640bc853d0c76141445685af0b5a16c422b83ad26361efc27b8731011221941948b7b2232258a398c53d0a0a115c5c082450c961e843dd85a50d1a13444ba8c17054e03ec98987308f431c9c3d08267261e15623dfc53d162602243df886525aa0ca46004b1397be30943d684d1182d1f0622b850509f618ec45685af0b5a16c409492b1075a2c9460f80890f7e4b5464584f7173644644cc47bf8f821efc37a876926211eb6324853d0b8a4b542c487bb0f5a15ca434c50508ae0eb459a8c33192e05e4044853d10ca0c8c194848909ba303239bc73710d21a4c4f048698e6e0bbc282863b115a16b41d68b670d2614f42d785b1169a2bdc044886924322d1a434c329256a21a239bc2ef0e6e1a4c282863b115a16bc2d68a1b13fa14f490c931b13ea12d4268859510d223f450987a3055a45ea39bc2ef08ae141427d863b115a16bc2d692270b6204a495883ad0d26486498d84b509a2043439b84f7164e14f45ce8c21162624b457e886901b644246fb4c218a0a115c044817910ca0c8c194848f12ca2fc45be80eb01f64c2475e4b9d8a7a2c645f0897702f2165406d92b70aa92c9e6108b2713362e7404480db1bee300e88b814a8e6f1cdc29e8c2718062cac589892d0c86161c43482ad214a19a2601c53d011205e44328329180625943218587055a19a498987dc984f309c58c89770b0e05e406d92b71ba91cde6108c8d164e2ff44cd86430112163c06d82ad0e6e19a298dc50508ae12246cb9319862601441ad52198892486298bc6590c694c4e282845726254c5697c8e16a6271e7c3928e17261e09a2988c08907ae052c987c32301b2123a39bc73702954c3620e8604a397196c8e553098a0a115c983c053009e123a8c9c5ad232535362d683c9217a104420e8d4d2325454643691510f494c0e19692c2a23f16c42ff43c38c4e44b2177c3c305de16bc1e484110b6202b485e8027083a1a14041813d223e0c0430252d985fe3aa25edc32d06562f6a96bd2d913c1494e2089252a47f014c1ae4d8d865a36321e1c3c305de48fc96b5253888e0f2291fc2d30106142c92988ad015a48fc30f8301223e0b2409e802503914b9606e893aa4a70f2c00e861924a54b5e96b83c8a55749a495552e18a164b927e0cfc108e94b0e07092b91c2d4ade3ce87a70f6e1cb46a592e125854abe95b87a4a43b16c452242ef85de16bc95644f78cb619d404192b3140213dc90e8fa1255e00aa980cb4d0d262d2a97fc2450c9e1a7a97ec5410b8a15ca97dc24504c54be68848268a4d349a4303527ba4f6181a97bc63911594bc632d829ea5df235490452ed81de341a177c2ef25594ba6042814ca5cf3f0490342ef8a0e0f0404182d3115a111c30f80af222a0bbc301822505914b962238538a5c703ec370c77f0dc2049a970c1b3140121961eb88650ab14b7e2718784a5bb0a9489652db884a08bc30252d98d26277a6eec31f1bb94b5e208841d0bfd464e014801d23254b562a085c50b494b4e04483d6a5a311242ff4b678d262d9a967c61d0d114b360bc808903bd4b2e3498c54a5931cb413352c396322e0c0bc824504cd4ace169825505da0b2a8c9c3210626464a1e1c2d707864acc96152c7a212099a95cc7a50f4e1cb43be92b904cd4b162088538a58708fc95ec1f903fa4aee0258698a573184c23952b78efa11d295ac86507ad4ace0e08083047e02bc91ec41124794ac6232813909f54abe33a82551bd54ab618c8419078d4aae20e85e087870f0c95683c325554ab616b8675047e07e40fe923f07ca07cc1e5861f004e04f416752ab8a0e0f0416b8675010643bc30f82c925530bbc057417382e6073a953c50d07b61044244845908ae0f2a6a8c6751aa14a962c78ad6a5470f2c2088400a443020c01580eb24414a8616d8b14a53f1eec3d0886ca53b031c07543c3878643ea94acc81025a03da3c9c79305814a4e94986950d26315a949cc590d2e316a948c027003a03c2946c01d03294a2e06c8264a513117c015528786420f2a941c77d0f49) (q (ReplayFast.packedGroup 6 0xc4c95a45d3881e174a363c5b10d8d5086062810ea58b149496284f8a83f0b4c9549201260a0c2aa0ec0e1217d506e202842ea833014c0cb5417834a063aa0ac2d504f1504e28484492415504613a86850acd503e58b86931631503620d83c4a81718cc31384b2a77318f49dc54098d0e122aa02c2d92809501e1589138a80b0ac466654038176101c8b953eb8a7a1e8c3de93eb0aa9401633990049dc706cc0eb8ee2a80346e4066802a90c702ec431529780ae4a5a9ffc08100fa07dc41b53fd82ae12549d353fb8102088405753f987322f0a8cac0cd23291b3e01886cea7ef0bec34447598eee1d629fac0b700c94fce3588062a7e31d4c19953ef8692429a9f6c2470d3d4fae9968177036607e29f4c5b1047e18029f3c63b0c6a11e413c53e5a30615aa929c34910cd0f261e485af24a634da8d3c57f26e934b62db8d2c9abb16cc6ae5177816645da07ac50301e90d862da83609b770b548d346c58a0a36ea1fdc0c5021906de18286c4825706dc09543f987f61a0c1fc53e3870600d403153e18e0a1ac40308005033d4f7e11d80aea7bb014488180eca7b7036c92b53d98f3e156a276c453025a13b29ebc2dd0d114f560288358a7a7094c13b53d1a27a445c92b478b88a20374238878b227949ee93d85fe9cfb04547ac8e7d02263e6a9e7c20103fe08ec0e753cd80fa020c1ff53cb82124e3c25953c982120a7a9bed37726f94f1e2a283410ac904c60598130a78b114423953c382e607fa9e0c05101e14efe1e4806ca77b151c8c3530f8cba4c3a9ddc06f0e914ee61268deaa61b29541d88a4e83b706d40ed40f58a4603d281ccff31e0e075c81c5263809e063a671cce30b4d1c0e38387030db140ae39687e70cd13fb65288a4d064e293a7f5c3411fcf11642474fe58cb2498a77dc07f010243c2771cee31fd607547f24ef188764c32772cee520563bec0eb8fec9dcb3b940e981d91de13b9677281d51fcd4ede383806d22b61b929dad36d0ec54ece2c78ae6a76308640e548a788ba229a9d7d36d06e54eb68c983c6a09706d415e4ff1a0963bfc0ec8ff0a30f16b42b34703a30e19b40ea8702976f00ec5db53ab82ca073298ec6932745059e31881672639469e1278276823f4acc17f9003056d04568d3811f022a396269ec0251a794e8e9d18a60a75342f42a283130ad54e9e05f8100a74b08fc10053a3855a246a9d0c6390d124e7e3148566a73b01341ac85450acd4e6e11181ce96d72dac57a515ba2f2456a9ccd1f100d94e5e0b19395821a0a7a98cc639271a18e49be9318a727089c0d55391845617829c7c41f06e92f5e5eb8b34a71b0934453495592aa0a629c5ccd50e2618129c4d23d07913a067408f5ea70f196c9bb8634a70b00c4031538386224de29c0c29f01a218d29bfcabd08de2b525b5cb41036a2daa5ebcca7036a2f5a9bec65d24c54dee2b3863104e94de6128825300554dde12b825900554dd611481aaa6e7212413c82510055125e2298513092d4dc6319829a9d033e8c0898e80a6df197c31a536b8192032c31a53478c824d1a8f2d1e515314da610f8240987313044c04989931230e25f2d36b26d2131425d8bee877f0efc8674b0d98ae26a425d8c6e877f34dc1df90dc92ff25fc26184c7123925fe58684c9123d257e4bf84c3098e257a4bfcbe5099225fa5f5c4c3099225e2587cbeb161e13244904beb897a130448e498997d6262425b895ea6db19642c14beb898a12ec5f54c39987225fc25f8be4a6d730f44c184bf17cd4da64b184b713194d9e59f82ab1275443e15389188d4f194422983b10a261a9c88753658c82191463853638c82191c5d54dc19b8213fa9b0c17914894d7e18883768b4b14f42d2535d8b1232729adc5950b222a629acc661248d443e289910ea6af1f74334535588a2113c62f535381f63e6a9a8c44909ae14e29a7c24526554d3632d8582a21f114c8874931865a24c29a5cc0d0d2a302224cc49908dd4d2632b92dea68f19243258b90a2a336943b74b378656164c8a8493186562f7a21cc439015d1eb63d68b37055624c2884d10904c54b1e0bc92c71c2d4d1632c8635238715248e147c18f8200aa5b6c32316d94d0e19e848ea683014c1ad933f8052064a99ec4d31ac94cee2d78400a6730cb495791eca66f117c6f5529fa53e4cb211bc0bb0bda082c11b532f8f3e1ddc449932f08e14cd60bc8a468fa7113c29e87d2a667091415392b6a5074a0c8f65109a212385a24cd2831c2d0f5e13283d70931452e8a584728a371abc3ca851aa663091415380df04c91d763ae87a4960f013c583532f81b205dc13c532d8a7a169a995c17910851b7e39286de886f10dc05747918f221692994c473250621b2993c5891ba94c960bc92faa64728141ad5321809203c28b7c0df22dd4c7e06f8fc0a63b1594029818ea637113c3e9531988be42a2989c0d1021d4c4620d83c8a61f117c31a52ef875a0c8c1fb52e791aa0a3416452d5869a15a295bc0df25cd4ad620d83c6a5630c9c88352a782ca387a951c5430ad14a2e2d69124a4ff16b42b6527d81be258a913c01b00520d626f2c6390a86379285ad19b2169097612e82c8a44325943498962974719043238643174548762a085bd0b4d486610c8240a3730b2c166808104b945ee03f808105993ece07d8fb284bb096c12e802aa293) (ReplayFast.packedGroup 6 0xbec1808e61102522ae0418f5501023d2c03f8f351b263d4415d88ab114a0ec44574791832e1e42460c6971c6d21fe00b80210329065e41388051c6e43dc0cb8d9305fe204a420c4dd100d065e87b88c1002e008440281971082209c27e8e370d2621fa420c80521ee209c71b83091027005c00f80eb00fa20e440988410fea20dc15680db01123aa2460c8050156008c00b80210c7216b487b88c106020c1c9cc818f2176449493d48c18b5a02ac0548017004218042f0885d831e4a2a408d0bb0c0d201616c8811280e230440294051c8e42c42d6885c9c8f020c03e80171ac601b4180806b0e05230600f801722d521764158e369023213c3fb8805a1ee208c3c8c845217238da27ec083003e005c03f887301da140c27f8633294a13f416c9407050e09da27ec07f0106140c27f861d003e03d40868673015602a427e90ef21ee0b6c2da85df1cc243dc319862506020c2414e879089fb01fc041850309fe18cca5288730ff213f4297801f01ea005c0768e370cc20084408830900d6063c41e801f021a02047a68f27100a391a408c50300fe020c27e801f01ea043427f86250c6652943fb88730ff214bc00b80ed053a0c0471b80170042063c408885d0982131c460485d80fa02047ac8ee5055a2172408c6931021201608d88048f2318bc3128e370cc202a401081a90b061bea275c3b10f2213aaa53c08300fa0d141fc4f3b83ae075479d54a585a63bea472d0f711c91ed6017859f28ba1ed435a53ff81120f6286fc07d0102437a737c45325fd38de71b88569cc301f404081fd00fa005c04080210b6a06540fb4e379fa638dc1438877103938de0548fd3010201fc6c991b30c4e38da467c8ab036a233a71cc2551df52396470869511c938de17f912c9c6b38dc7308e3503a638e2730c1d503ae398246bcea10aa23ab245ac50309fd21fe45a88d7117e21c443f88349cbf12141ae4d93810201fc6c942cd810201fc16b82cc9b270b4c166484f810201fc16a8d92907b213c9ff81b5107938de71b8e5f03b239baa08c6230c4e504266acdb519aa0ff2a51c5b30ac92c562d88b14a9430b6442451838a1a0d3c8c18d5ca93f0b5ca4f81c304b9527e0158139237152761e0852509f1526e34c81fe8307151c0c18d5c96272c4c29c5499865a21b2a4bc693168d525692d87c4a46748cc5ac54938706524aa46c4d70a4614e2a21d0f70fed2dc63498b70a7bf02fc0ab8100a4670cb45a54c5b8c3e1a040108081002e01f477d8fa70fed313605c80b71b9d26363498abc92f31844131492f98b625e44c684c7189a1a0433e944322fe462c0389233125e2d3c056948d27be0802a46c6390c7618f48d880db14a1510e62d897902423362919d18b1b0126364c6948c98b718dc31d863d18b6366e4c1893901c223ea62dc63d2466316c31d86931309316e0709442988b0f7c6cd4b4f8cfe27fe62280ae931b18dc31e84c701be03744ef492f8c7618f4497898d098e27fc06d8b4e98af315c34a8c5aa927380c0298c46a9230574a47c207033d4f8e1f68d389b570e647014d6f8a764bfa61ec0b927c5263631b863d16ba18dc31d898d1879311e31c863b144531162938daa932b12d431c8c45098e35bc62389950b16265a622c4b51ade3112a46c6370c7618f45ac898301b62822a44ca0901be277a623cc450b22161c6234c4d8c7618f43fc4c47898e267a622c6390c76311c2c585911889311e31c863b188e161c6264d6f8cfe19f46b7497992f252226b7c4491add263606f898ca917131c4c354898c6e18ec4868aaf098e2b1a4bcc63912f2522426184c7120e24442c3836b122552264bc86370c7a297c06f8918a90f175c91a4ab58bae18024bcc6390c6e18ec5598abb0b2a161c546836b156924be31d863d125e23bc07089788b8f02ec2e354858cb60a8a160c247036a0b020b6c22722c606a40b68896a90712843b144f1844e1afa18fc31f09e20f2aa40d36b005551fe31d829f270222a40864b7780362ddaa3ec25104e951ee2da8189224951e62da8566a6fb14341a784888df34df4015417d8cf619dc0fc93b682bf02dc102815f0066074c11886f902f934d60b18d34a8ef18ec33985050d1151d69cc831300d951ce244805121f151c6836850909a251be0288488a24744142279122a8db0b8412482bca8d716cc2b6546987be519e0248096a8cb031c06584faa40711549014ce5888e3392a31c081044a48d2a30c21303414dc63129370a8bf12d433390c3155551760588064a8b708940e7545988260de2a2bc50d092151561948552a8a7137c3c25451803a01ba37dc6fb15ba2bbc2c28ae4a6c32b749b08a5e8df71bec56d858b15ad513e34b8a748df7161c2c88ae2807300e40ec86fb22ed513613887d4811700bc045544b8d26512634b89aa8187030c0805447a1ca34d20e3cfa1038d511620d86e8a8871a4c47e544189ce04f2a1fc35b004e03aaa1ed19f0d9550ee15a90c2a8730e648dd5437805e018a79bc3b11e6d50d62088c26a86716c42d78b1101122f7a4d6c9ad28631a544d4542f827650b600c942c857f092415f45c78416171aa16c02706b540761028238a00340042d0901c8eaf1d5c360542b82d608840d45429819a0432a13c41906320deaa12c191074a093415882d9009e09da797c5711e5e1c243da8598a847)))) (q (q (ReplayFast.packedGroup 6 0x4a6c75b4e15880a10b266ec21f24692f7614291db28c12f3e1c78eb6948702e43cd48d7842a231241ecfa1039d1e5e1c787968f8702dc3cdc2371c6117ae10585ea8f2f101c94b474d8a12123a3a0c40f0812103475a8eb11d5e0e7ca4145eb8bd208e220ac197015e46f41018227043a3a947518ea700f20584a5b819f016e3e4c38484150e9a0e3c5e78eb10b421d0475745d18806104c758838f017210ca2e7c42106f516760aa94a88a3f0b7489c451d8bce10ca1dac405061e0ee21d7c2290842177211bc79b1d6e065c7ac8ead046e3a9c10d8d330dee46fc18484191d663aa41fc8df928bd08de11782370f3614741488ea9046e1e6c75b86f70a3a01ac0388eb3052e006c1d086670cde469c75886051d72179c57742379d6e1e6c11b8eb5032e107c05782291d7234cc75385e927f63a948c580711d4207dc1d081d30c0a290a11bce9d075e17442b7879b0b3a3aac75c869102aa1bdc7598495046e1e5c28f8eb10742514485742378f36406475283af1d72103c2ce8eab0d223adc3cc8237082610647588eaf0bce20f211bc7990bd61e6c80c8ea500f20ebc75c840f0b3a3aac348821702aa016475b8197076a34cc0d68ea704fa17a476b85cf107a06d47578237063242bc75845d19d72103c3cd859d1d561a4410b8e9d02aa3adc37b8eb3092a17442098eb10bce3d322e8c40f0f3616747558691042e3adc0cb8d331d4e17a42e88cdd0f851e6e7518eb7075e3ae48c5807100d63a841be804711ae3cbc2f383a11d61167e75088d71e5d0ebe75b859f1d4e0ebc752807123160e741d08ea111ae07dc75881d3283617cc2b685ad14851bde1d180708b3f087c75b81970ded167675b859f0b3a3aa22cfc227051a3e7a2cec197044e02bc2098eb108423ae42f384191d5e100c1808ea70c0a02ec2ce8eb30e960e8c75683f91c2a0e045ee459d8cce0e2c21987710f36167c2ce854f0ade457446b8311073a011c1ae906d06ed52ee1be838906ea0c4475654b9803a1e0aa5bc1970ae207ec75c54b38bd23ada7e5c5311d6937ce1108ea500f2086c75382291d72016410180ad017610242f686cd24d61d348d485cd0ba216843488eaf1d6a14a427384f51d3e37cc15d81369ea33ae42f68409017615bc10180ad09260dac7a88e9d00b205540078ea304423a947c487990b9a17442d086912965003e0aa8059050a002c8f792152452003c0d1400b801600347e54f5186de3d42a5aceb9081e1034a59ceb51d5e148c87d518fa31e0192a58c10b1d3952be203929aa95b12bc75a54ab8ae23adaa54c079041e47baa53c09f0146101420384091d5e3ad475c8083284e435438e8ea68343463c0d050ab863a42aaa1ac319215537b65028dec8dff011c37f541b9d4a3a8475381f703a628f2972c0b900c94a6e05d85f30865499e1be8762863f106c18f471b80f21c6a8b7c3db286945ae5e490b9832e3ada858c5af0c0129fe27a90fa882b02742b8820d0e121d3420a85a114fe3aba20ac197179e10242078eb11d6a42c40b08ea504461052858c5e90ae2081c94d819e918b15c440f88c494ff42c43a0c4190ae246f47528161041a1d048d781d30d563a8495683db1d5a347453f8e30a16315c40518eb108320c6487d909d1d5646f4752820d0e121dcc43183cd078d42760ac81511d6a13d474f50639d6215bc103881f258210242038eb90e3a3ad240fc001001a207a38ec41f1d6e065c38e80ae8fd701ec20292c08e3b3adc2bf8ea3040e15bc11582251d563a9403c8161041a1fac38492290ee61c7483185311d6217cc20282351d5e074ca4187631d4212bc8c58bc71c61418e1be85311d6217cc20284351d5e3e061e692ac9ed7055474e84af28513d6602386a0978f3a747098bc69eab0bfc7554f51842e10241b98375092612bc2b78eb50d2205647a6c5d10a3e1e543e14f4b84ea44e479bc04f01d93cd6252849f0c693c9e25484ad02dd3b0679381d703a63b02793cebd03aa3e02777c82113093b569bb8d849cc319742594e4788a613aa71bce151ec537e66fc8f6b07a63ac26fcc3d5079e3aba57cc0b915f223626e3c6390c7a058c0ca4d7180a60d7a501c0b120c527661e788d90b421dbc6d283b891b30f3ca0d48c5842a4b02460c07d10fe07fa45cc9011216038447348afa57e018a455c4b9157d221e80c8fd703fd22161ef92ac9107111c1ab4875809a311a41ec2111bf120be47a8a0301be2762410d26725ca2782409c16703212036069813a9017115498b48098d26237a402c44f097211c227ec5b309f9200622880dd08e11ffe0da87fd810601f4040807f01123bbc76a83b1025a22ba3fcc5091ac51e461a48dc7225d13f6286834f2799065e71b8805032e13f43fc88c1101a0ab43c885b30ffa22e42c784c911b2150c89294a302ee0c8c1a7916f11891ff622194a68ff338dc44385910b2e162c44188750de2221227ec80509fa20e23f9c349240513f640284fd1c6e020c00f8017010201fc07587910ff2204c84e82ad14021fcc3fe88091002202c0968f368ff3005c00f880501d6065c71b87f9106e20bc2cb87ff01b62082417c80d01b620ba41bc50909ba35c2409c017003e20140758e370cc201f4040802100fe204c08f8305061239840c7883d1e923ce475281d9106d204e00b801f100a03ac27e8e371156) (q (ReplayFast.packedGroup 6 0x9c20180bd0146034474e86ab0da604042498373000a0e7c7598eb7092a3ad40698ea70d661a9435591af013e100c00080d51d4615fc2f58eb881ab00042b7800501a23a74142820d1d5646f475240d381a23a7400f81068003034474e80bd004e034c1bd837509260354758839f074238c470980010146027c08091910e11000601380d306ea035475883a11c620e647568035073e0344709837d06f6124c74e80bd00023ad40ab810121d61ac4033400181aa3ac4069800501a23a7400f80011d4e041e6568eab1a660a147514001804e034c1ba80d51d620e847188eb701a23a7400f87c3000205547558bc9082a3ae206ac02701a60dd41bd80d11d3a007c06a8eb5094208dc7188e13020e028c0aa8eab245a3a9c7188a4306fa3adc03485f31975041e01380d306f6035475a84a101a208dc7188e1314860dd41be84931d3a02f408090eb0d6201a206aca4301a23a740ab84070f36000601380d306ea0df41bd849301a23a7485780bd01aa04046f890eb00024fca06ac00504fa034474e81191d520354081cea3050a3d5206ac0250359034e002827d01a23a7401280ad03623a8c005c28505064b64755400581a23a7402c90af017a009c0028403083e106420984211d6a3abc7588eb902ae01ec52186cd242a1dcc24984951d66002c1bb837d07363ab475b85e711b1002e002841f1d6a034474e840302ae104c7588a43215e1064757807b00b21b343b984211d7200641b4806f1c623adc1c7851c800b006406a800500de38c2002c0051d6214dc0058ea70f86009c06a837308c243b40688eb30966384c08190eb0d623adc1c8806880170014758802701aa0dcc00f81bd19ba52d2002c02701aa0dd42b7837301a242bc521800b1d6a128475982371c62034c0818e13071a3a9c36d90eb05a246043588ea300c600140d140d3804e03541b9800b1d6a128475980d1020643ac709838d0d622142005ca43004e03541ba856f06e6118424980d11d3a42bc05e8ce119be055c203921500ee002c74f8ea301a6160206ac0d106fa035487586b1046e38c40838ea305a23a9c4288e13073604dc75648518f8601a2384c39f0732384c75b92851d590b4601281bd04360b42083c2371c62035487586b10db646041be90af0d16041c753809f0379041e1be90af020e0192345d3f5020f00140ce40d581a23a740138ce119be1a2c75581070146055c0a78eb51d3e08dc06980d51c62040c1bd8579051b472475c410381a23a7405e84930942384c08141078d163aac1be80d11d3a42bc05e8027003e041c07f8493046e0dec718856f1c26046469d839f1d523ab47588eb7245a00d452194a71d4e167c2f98ea3252e15fc146860511351a2e1be80d11d3a42bc05e802702aa36cc07f849306f615bc11b8e311c2634ec1cf8ead1d623adca538035148606f42cf8ea71d4617cc2bf92970c0a21422cfc81f0d1506f60688e9d00b242bc05e80271196087c10d821d04323ae47518eab1d4a055403c81bd23de290c758859f073e3adc2b88ddb23020e8436d8e311c26340a2cfc37306ea124c2b78db3232e376a168cf931d7215fc0d541bda3a648a40838b011bb504de68e8eb681a342bc05e8027019a3a7c03b915d28be04dc75c821f045608941148ea71d563a9475187c30576016c06893fb1d6a1c247578ed908164682068c1371d7203440678ce119be15e209bd15d0b3e3a9c10c821b1d4a3a8c09b8701037a15bc10641bda2ba167c753821b1d46033474f821d1d56086475282bb019e0b44056802706f643fc75a8eb70d2215c45e64137819a3a7c8ae859f1d4e087475582191d4a0aec10d8ea302c2517c05690af017a009c8fe91a9037a04dc2d084e707963aba2cfd15d015a03440678027004a338466f859f1d4616041bd81090359167e3e1859f1d6a103c3cd945f22ba02b446b837d18ee3adc2538d7f87223aca46bc8d71d6d167e3e190af004e006401292c1081210348d38eb11d5e15bc2578bb127f250d41be8ead1c623adc2f48d1d0b3e1acc35287b3046a16640e88d7ea5831f0c3cd945f019a3a7c03b90af22ba02b401384af06f60dcc2b7837d2581517e8ae80ad019a3a7c00f80a302a6054475a8eab179208dc75c941b9c62472620a8eb6a2bb007c057941b22ba3a940668e9f01a2107c20c84211d6a140475791c91d71506e5219260a2bb033474f915d02a6506a8aec419019a3a7c03b90af08064574751805b0d5e1b9c05e80251d5e073c15c8ed92837107c75a47098e12173a9fdc4af0b9d49862098eb0a34f033c066840f081a3ad475790ff284d45768ae80cf01a2338466f82970c6a00942bd81aa8b0315ec2c0863493b704644ed515d804a06a2857d0af040600940d490af22ba3ae41088ea52492085c1768eaaa2bb108410188caa2733dec46a82d0a15f3a8c1038ea704260c047554709883a3dda2e8c571042a067c38487730ba13e7e01294b10812290c2b7802919c2337c02c8f9f215e3a8c10d816b0b021afc7528eb700f208442f392610ebe1e643b685cd0b423abc20c90fb078e11741e69267085d42be7cf8021215e01e403d8ea51d5e086420c80aea15f085402c84091486056c8f7922903460a0c1428ea905fa3aaa7cfc02102ae055475a8eab083e48b27c9c409081a3ac43998eae9e9b102410b91ee9e5f) (ReplayFast.packedGroup 6 0x3abc20c91bd015e3aac1128eb9020615bc7a89267103d040e0698ea32956211a04fc0a31d4a02040078eb10006027c0818375237a02bc1b98eab044a3d42081c2371c62015c00187c301a63a8c10384191d5e107c75a8ef90e32003c758842125323ae2051c00f1d62017400180d31d46081c11b8e310f86015c03c871b23de15bc90f809d1d5a0c4404f87130b8e3ae204fc2371c62000c0698ea3001e3ac490f809d1d5a0df41cd80d0813b00d41c192e4801f017400180d31d46081c11b8e310f86015c209800f1d6e065c05782251d4a01e404e91ef0e36487c2b78d1d21663ab204ec00f08263adc0cb80af04563aac0ac81511d6a3dac74f400f9d6e003c7578eb90826017400180d31d46081c11b8e310f86015c20a809d1a821c642f5409d83623aaa007ceb900ba000c0698ea3040e08dc71887c3013e3aac00794271b6a0df41cf8eb7013a231425781591d69003e06980031d72027c755805d1d4608dc71887c30ade003c1be88d7213a43ea007c0d300063ae404f8eab00ba3a8c10382371c621f0c3b18493001e3a7425384af1d663ad40ac8eb70722231204fc41300ba08dca0d405d8006034c7518207046e38c43e184030206017404e8e131d5646f4752809f1d62028c09b8eb921663ab401a80610d563adc8d785710419027e04f8eb50006034c75182070f8608dc718810300ba02747558409080a3ae47578083179104de0518eb9081a3abc201800301a63a8c10387c3046e38c4081805d013a3aac8de8ea50ade52d41068763235e1aac38440a3813e3ad400180d31d46081c3e182371c62040c02e809d22d63aaa04fc00301a63a8c10387c3046e38c4081805d013a3aac203840f08163ac475c8eaf04561cca02ec09f1d6a101c02e409f8e823ae405180030f86483c2508ead013e3ac41cf871d1c49027e11b8e310146000c0698ea3080a0e0c757809f284d040e11b8e310006034c751800119c2337c085810d04fa12ac25384af1d663ad4203840f08163ac475c8eaf1d6e42e418c8733072208947528135235e1aac9fa8d1d005a3ab49bb91cb2165034e069810304523ae400181a31d6217b411782371c623adc302838f1531034e08182291d72000c0d18eb10bda10241108ea500f2089c755820301521f0c11b8e3100020df40bf8ea102c63adc09b8eb501a615bc1b581a7021e3a740aa8df2826f08dc7188057000205643cb875f005a1db409b41a38206000c1148eb92966080c1108ea5044e3aac3e181a3037a1c6480e41bd80f21f0c11b8e3100ae1d7c0d8c1591f95068e1148eb9081e3f2a0bfc03303a6058650e80648207040c7588413217202ba081c003045e3adc0cb80af020608dc7188eb7071e000c2f98425045e15fc1b486051531041e102810680073a9c0018eb681ff3aac14294b081ab0e3406a400b82ba00cc972817f0dfa1aca001c197000615bc0058ea31a66086c11b8e3101fe4982005c003032e15c43b08eb8800b00cc8c7400383463ae40cb82371c620584751821500164c140578ea50006087403c820d1d561c1491491af25021e5435581b100d2001474e8e1302aa0a143a0859e836308dc718838907223ab4759920f0e8238bc75a416182c2068c75c81971a66100c10d8197000246fc1b68eb1036200b487381a51f3d06c611b8e310436065c8df8eb1071e179c52180d482c3065c11b8e3102c23a8c10d91bf01fe3ac20b7c16f035505860d18eb9032e08dc0059305015e3a94001821d041a3aac38291af25021e5435582371c6252ec11b8e3100d2019401a80051d5a384c188839b06e9002e10a8197046e38c4056800b237e107c20c8eb11d6a3abc2f3838f0fd617440a9815902c23a7c7558ea5058e38740ae8ea0801708dc0058e308347065c3b0416ba95a3a7209bc02b06220c647568eaf07022362083c1d304690416000810c82073a9c2f987c30842106475c8eaf0356058c0b58ea115023a9207fc0d31d6a101c5218fd71d4200cc46384211d723adc1c785e701ab32ec03240d3883e034c10d88c681a7034c759838d083e338466f8ea701aa0dec24984af1e4e3a7470988510d561b4c0d681ab04fa089c08281551d5503560698eb3071a290c014830d06220c647568eaf080a40649ba8ea51d7217b44ec40d3883e483c5e784a11d5a0deca13803500463abc75b8d331d4e17cc57c40d1840e1f0c000921f245201a43458e1304fa042a04fc4250f86418a04ece9d02aa2f1a02ec5371d61002e0cb8a431d6201748df80039c621f0c753821b1d46087c75c857104323a9410687050f2a4a0410e8eab00060016000810d0216124c257827d1d6a1a4476b852105d60ae427380048007290c7588e9d000614dc70940038f863a9c10d8ea3043a3aac142821f1d7215c410c8ea5041a46bc355870521d6290c758809d17ba03fc249800300ce0df41c491bb1d5900168a78e9e8003000475180d11d3a002c0024001813e0004002827d01a23a7402c80250afe212ca1581a91d723adc7538ea5044e17a43e18eab02aa3e24352901c813f1e6c002827d01a23a74012809f1c2604643a08ea91d721f2c081409f81a6027c0518403000215bc0688e9d215e02f4013806906fa0dcc249810121d64f84751857f1d723adc3a08d7e81a7028c0688e9d017a1aac36981010926034ca538eb081a7))) (q (ReplayFast.packedGroup 6 0x19748da8ed49e6702c48714f2f9ebe1a3c7b74f2788aa373277ec8211f8644c26cdcd9b2912037406d8b589df33afc836426184c226a2773c52325c1084e109820f1ffd3b6623a8fbf15f13b5e7df82669d8304ec07a4ebf99f603d241ec6270c3e18b4319883c9d7318c4313862d0c663e84924945b0b053ade09d84fe9727191c3208b929d6b4d1c3288bac9aa314146a845eb84b217aa6f7c2071bdd0036109800c901718ec405417d8cea05f2759c5032589218e20488628263054409843b5879e0ed26cfc5091b3d38be1c78e2e844f186c11346e78a161b9a0b5c5b702d507960f29218875f15fc1d7410585ba0412758c50d26851c0e8d287029d5f140ca4e4ce58b5e3392714c0b1286d1b1e11f86c69c2300bca2e4dbf883a48c26bcc11727f935862698d7897cb16c45f24d538a0a354a467c45528e119b6339822b25ea0ef40cb8e1100fe35842988e2909d219d4180867b00fa19dca3181fd0cda233c6df45db8cba176a756c25927013aae16d93ce9d5319d49db4ea78c7a4e32453c673114d3a9633a915a97cb0b6c9d2495b92b62f92751c2a9221d3a862ca92a49d3f0c447f34e9d8ec646ec1fe4e7d85a646e272fc04f2269395607580ef00a21b12061c14f0185022e0ea808a9c634ebc1ba4e2f80664b9217cc2f90d1138761128d0c9c2718948fa46fd82b21a4479942278c4618c431486fc835f089c0d74dfb862247126f9c1ab1fae151c2b34ded96060eaa6edc1a502e9374612187ce9b6709248854d9f89be122a64ecc9d247135fe3b186b69aa31b148b78d529a8316dc6a84d1d89824d4a684cb531b99340e2d890ee99c3448424d4cdf8e5e1dd265dc4470a1632b62d78ce5235a0ff2653c63b1ba13276869877a993314ec2c4857299130cb422780dd116106c616d81b0987f112c29c4c0981c211d25ffc0e1028d2fe6642812d14512fd65fa8c9d0b8a328a5fac5bf0b8632625f5cca1195216f4653454b92aa042a0e7c54b039d2f8e22484e497bb0d148534bcf987e131c4c7495b92b612f45f5495b92b613042638be292b7256425c895a979b14342444bc780a2397a3f5c7eb1d823afa5b7c45710e619cc31d906d09a2148c07a8cff28e2031c18987e92336342412a91cb1b692d5e69e8e0896a742d429c4b018a864c5a57cc24704cd2a0697c8dfa82df0a7414f822702dd290e15a83c38786225a50ec2d9056a09d4313866e940f137c86149dd88aa3594244805113b30c441ad497d849a4c624bcc2490f9d1d5e01d83310eae0232499c1790f3e1c9446cc9790aa9235e19180d9258d232e57788c78d262bc2462c6970d2a2bca2fcc5f90d11226e318825904ae214641f90a6908f21942a69111003603aa417c34528d520b62c3882c8583106c160481f9d0e0f4474247c1912a3ea23cbc7970f822a923f5c0851d823dfc0ec8f908f970c741b947c38036009407647c19f4a1e5c1938a928f3709c47044797a3be3e923cac82f0f2a037407089328f2b25f406d8b528e83100428383cb07f10cd62a8806720ba0cd2208c41107891b3e06086ce8e670cb4994471d81964a2215ec5a721b20af238dc24d27721f02384c2db0b6251da382cd570312048a36fc0490d31049e06d82a7024e1b7c85f46fd863a0dda0bfc6830d0e05fc375cd9f04f11b6e36d85850b1a2a4a36dca950b262b5a02ec05d23ce1b6c2ca858f19111b6e8f386db19251b9e30b862121951b6e2a791e726b91b36012801903251af66ab856886430c8485e468b8b5e42822f5d2b314020bb40669019054517462d8823f0c0d171e16e937904f1167e2b4856d0c621a1413c4521865a154a1a8c351233114762a192d488f70b64a02804f280d105612682751b0a061c084802a85a3190456a42c78c7a0b6412694050562501c185829b009e11ea160c31307950ae646a9484851b0a3406e80df13b90a3650380db16ad074e041841b015d028e0518efd1dce074c7794261944e036c5b742378d0a0c2a11ac4432189085673e80ff042a3ca40908e54842b046c08b8e48837b18e47e741b1847e0c2a0d1c24702f20b040da920d028a099a0cec45526f905fe1a08355090e4dca0b5c6730a0e04de31e93d6826b0d0ca2b41238b6a15aa08ac0e92612003a082c18701d209e2081c6310c460a6a07fc115023a049409140fd880e05643af40d387c60bba068c0c70279001e20380b507a213a409986eb0dce098435e83b7000e0232051c0a3205a075c7f740a383b207547f4409f85b2501a02ecbf517fe2fe4604400f849e5052006c2850339000e0b18dec800300040068003083e3ad40ab8e9d021a0034001841f1d6a055c0518e9c8007003411b8e31001e3a740ab8eb5000614bc709400381a63a8c006800f1d3a055475591bd1d4a017400186ab235e04d407e890c801f0174082400380ba003c75882371c62000c3e1809d00d23ab41be928e80bb027c755800d00ba08dc71880a31d3a053c0ab8e9f1d6a01fc5e4828c8147003c758805d01a63a8c00182371c62129c759838d01a21dc4797409f801a05540ac816a801b003c758805d0006034c7518207046e38c43e1800101463a9404f8ead006a0e0c04e92970d5601ec00691af1d5e067420c827d237a03fa04fc0a31d4a02040078eb100ba000c0698ea3040e08dc71887c300ae0c4404f91ef00f6) (q (ReplayFast.packedGroup 6 0x17545f846638cc644d425a8baf013e3bf25d7cbaf24fb4ab467f4bafa26a027c3498abd1592246c5448baf14c1499e933927986d214a2933c3691626175c9304efd8d262af456a8a891dfa2982930c197015d497e12a82ed057144d689a85958d26165289acec717ce11240cb925f013e2f9c2e8819109ba44d491dc3011792181289ac3431b2e5114036836b247644d215cd2b3140249d415c525fa16a11245f352498cb60a6c14e81a7119944d632d819706720d2c9bb91e3034a44d40ba82a3013650a49594e3b9c76244291dc62f108148e631d86350cf2122a918c63b0ce6115c31a52238e221c0a8f1c63b21364e1a8d4c34b0756010c248443f887e02ba179c2f3015d464616d81fea29719f4303513984ee1d9c7a5428f849a0a3c08680c504ed44a625e84c9121927de07489f6a24f0954904919922713c9e0fc91e303f9165654e859515bd3b5e2d7912897f7233c5fd4eada8de122a6a5c1970b5e111c86b92e0980b1a0c3004bfb86b63c9a5f8c5d7015d2f3e2648bf089732f3c25c84c113092fbe3498c9e97cf24c42c888c6975f091c15692b6962309541769279256527de073802a92c7130425c897a92631a5c92f47b1a8520a8a3b3c0c5053d1cfe75693948e7b113c0708ed708e11cee341848888bf117c9a2464b818e03b212ed2a904b907768f7922316f627cc5d78249181a0b843258bfb03ba1cec5f987091df2258c5888bef01f61cf45a282a713ee4c9239ecbaf03ba27cc39d8bf30e122c4422b86730a12358ca198c05036a51b439e80950f7a352c0ef473b84920b84096923b0e7e1bcc39d8bef0a26114c893473ba0da03640a341dd93e609241708be703ba2d148a5873b162246a4133872324222efc0da8c048e7707745a291d30e762fcc28182db0ce616c4344861d03ba2d1412482e1283a1c8c908923b177e04a40d984ff0d8e0eb40bb91911809077639d8bf30a0619cc12482e10c7a0b646b1868b219650cc4988bdf162230140da853d28da0af439e85bb012a1d9c0ee92db07b11cee124864b025a114491d873b0f6214f460252238d262a7290cc5af25d5342622a85091a11485e2688f269a1341b42688d08a417131c4b24fbf8a463efa8fec5af2009352e0bb8d4b29420eb475b51f58a1604da8f7cc0b26951d663ac92b4a3cf09243c9c1b50f25478e0258194a3bf3e840e651dba4ea0a8a8c8c2630e521ef48c893e8a3a70a9c4b151cb8b62329a3c9c3b108a604b43c984eea39346843e851c58fd6046c71a51bf94ca0aac48351bb8f3a1edc9964d6f88a635ba82fc45526893c0ea328e549d1f091c99543d78ca20a9c1eb4e3d8f82207c08c91bb1c7a0f441e78f009c7b417c1ea8f02903f207c74783cf07aa38f28ddcf0520ce0f4c83051b5a36a29328dcce9702323ee25ecc4c117b146d60bc8a32a35346a45a2405d80ba41ca8d6c6330f9546a60bc8b10a34f1f0c13c51a1827a0344366800ea33350a414e41378b6e04da8cbc28f022125e629e8978a32316ec2d24d8d9b1a4d5a8c7c5b72541460631e824d0f9545ae15682a91279437622385d09ab7142c22385af25c20efc30c8f93003a437230ac1b50c290afe09688011ab60afa8aec5871529214e1d888529acf359c27c515b97ce24c45fd514ba4fa2f9a89dc5b3218937be2d790c4979b01f4990802b21360cf45e6470f8e1e37ba89ac1a5269938ee56e82ad14ad207e40f8e3aa24306242da937aa22316cc887c50b1ac5434e8698278a1ff16bc6b150e3a1c609e2290c4c701ba1482876c0ed04f13276195853b19390f5e07d824507ad438e31988069b1314146c450d9a8a6137c3128806878b139c1e250d38c66123a866c63304ed432e2d88136a173112430150b58a12482a840c5090a71068e3ce87a724221c5c39681a2a0fb115c4474d5995362b742c48ae4907b088c41e44e18c4618942708d58900b0374402503da10241f42d0903ca15f18ec9b5847f1cbd42762a381630acd423e92481f68d6f142c35b44678a0614242334adba11e4d6c8f18adaa11f2bbc8f08a9aa10b02240004fb19812038476b4edd80ea01ec76e4b9385ae0b221dac5a107692d563228b92811f10141e8842d16aa023a763c4dd18631424248486790ce19dc6f24895a136123a37cd30f0df1119634986971861118e339863508ca118c01547c1912a1f0476383d51f6116f62db823489d715042de84eaa0c70fcc69c505d899212f44c5502d890a03ba815c157280530e625c8c38801b055414291db001940760409216901b125406142c5858a20327f7d13b0cd12bfe31d8afe9fd30b4c1644fe7a11e410c2d090849f9f4e3c8664f8d80b2016c7c64fcb808652027e1d33514c13efe22e84b29e770a3447c80e1126d32a6637869518e52e165c28ca9129a12e44a14ca98976131c5c84b8592822e142608b8899433cec0004bf5994232a42c28c9697d72fd45f54fa98a163e962238f928a430cb495785209f3f189c31885829f270ff48d683f69f230384227832d22951d664329222896f12dc883875907253e262c4853b28a93dfe22d80ea9e5740ac92b4e4b9c96046c7954eef8d0e104c8a3482190423bbc50580db16b53dbe07788cf01d53dae08480d69eab1a0433d928b0a860d049b58e5e9dab02a49bb8ed49ea301dc274840b0a3504c60a281309dab) (ReplayFast.packedGroup 6 0x176e01385da866b00cc19a4f4b849a3d2a06ac0b901a9507e427941e9be7086c6f946cf82421b3a003c153000d50061c79492932b065c4ca4ee3810a3b8a8bdd17b28011c164118704859b0b34a4f543380a231faa17d421021e094c6af4c0f8b66159a5bfc32b06522dfc4b380fb181d4f5e319826d27ad499e92f83c719f6499aa0dc69717dd5056028835ea80f0cac1948966a64718f40829322a80718d4502847f27a94ff69e5912ea7f7130c2648984a7f31a4c25c53f38c7a115483688cf01ce4d129f0c3230ab54f5e758835184a227dc1a89378855f412483982af20514f2e1a5833913ee426c42053c78912124422c89f6a77306147e051e3832e478a994ca750556245a8f1c3492652478a9dbc3452946142c2d986291ac534761558d1ca767043ca10845b100d4e9626e938d8d8a371422b8eb317f20ce41e35381970e131c4a5535d831a147261cc69314512fbe61c8c3b098e262a2c3cbef0b0e32529adc141118d4d5e0638e54a69b134c6ba534b869249fa8aec3430801448631986270d7e3e7a77cc34b009e1242703c2dd22412f760968e068e8316b4222882f068a2f745418b390a8a1d025c7c643171d05060a08ef9089245742d6924ba5a2108493d523b8a66335a8aecef922b94726063800ea34f1f7c12791c8a1db00a4013801d032643b2162c2c5215f33ec13b509da496292415589008dfb103c37e4f3784ea09dc3668f36a0bf112491d4fc184a2469a77cc141032e112477c8bf197e2181277cc141032e0da488a4c058c1e156212ec2d304b9172660285c9077a181a5c7c6450c8e2e3a645c5231a1130de0708fc08283050461b4bfb814e1c2a0d4c0ad03512fe692f8d96975f41b44328bfa956b16dc57f41418282231a3c9cbf917a916562a1930e828305042d893e90baa2eba0b3c63b20bd05060b385950572050428485ad278e4a2c8ba8197030a358c55a89f70c4241b498c4141a516059c31d85ad0a1222b49d591750a864c3c15c814124ca17546458ef905724d2c3498a6113962a245768aad15aa291c3c98ac89df318ec28488ad08ae34f41d941418c7616b428488ad22ea0d549e3928b032e150c32c906d1df242741b890af0282175c31691b328e9427694585ad0a864db484e818ea00b16cc802534380a203b2936c0ef0001059e46381670b2a198415c947b056e4aaa932d4390bfd1e4e12287929f53091439e43b38a063ada0b3c1670b2a4a2c8ba80530b5a0ae41d98185156a4c64310910f172931e629a8d62956b1e3455a81a8876716542d6928b02ce150c8ac8c790ec63ea20b3c595251645d402981970b5a150c31c865902ce0d8416d823f27d217442eb93e303fa0dbc0b983b324c9059e2ca928b22ea16b49a686750cb2014c2a18639032e059c0c29343140a49920b3c2d30cea18e40cb8d3d24da059c9a290f108ba223a7d8c2471f614d362ca85430cb20dc4945917500a6065c31c934d030a4d0c231935706de0d629abc5ad067e0f2c7d4534d8b5a34f48ac8c791f523b041e5534b8d2629e29a1c19706de4de2994c185031a426c8974ae3a0322b8a992d36b01d948de3969236a633150c18887baa62f118496a471b86821c6a987c34f29454be63309292a5eb20fc2b452eba3b21cd2972c4d719fe3acc1e352db92361a5448b52d98a26448a930c69312350ae615c88c78d2e231a39dc5690ada18bc39d51e3832e15a42cf8ed78a8a151c4fb4b2b8c4618c4314862f0c720fec0b74437886e4b62571c1ab043607e22cbc6431655163e2c7866123c9163e2cb858f15c52a2e4838e3d15150bde17b86888e37150c1aa91e2879311242e842b9857216b41e4844925a2108476b43c985721c6c1e485ad0bfe181c284863925823b5c20e871119ad3b5e2d6926924c11c6e15c8c370882065c2a192db015d0f261e490dd186e0ae48ba8543062231e21e4c2b925ca30dc31c819722ea4a2c02983c9004e0cfc18a831322b23eb438d918b24450f268ba928b00a6150c32d85ad0c72065c3dd8c7926ee069476b92191f52118c2ea8b390791488e911806ca5cb0ae461b854325b60dc4930486983564dd443452db8cb6175c0d38582a5b3509c1fc52d58cba4f2a63cc5ad214e31e42b352c58cba115491c52c1814e01cc2b652ab832e4a969f485d1077a06c27e7c5451f9d10ee21d80ae986f1a4c9d98a9c93af3b5c2d789d71f51258e4b1948b186d4a8676b85af088e4aac7d449d78b76275a94cc5030d114a26014801d03252b9e5738ade85730ae48aed15d250b1a4c56f5267a39a106c92f51a987f60a628aec69315cf161c5734ea19d4245747508a9297cf08dc30046639b1250bc8e642b997ce198c8d48be70572174493351a997ce198c5f391a90b2a48ee0cb923b216946a65f391a9032e3b5c90c85d5222946a632d8be70ba24a1415c859510ca142431d819709ba42d48d490f9256a03ac9bb948500da116c2c05285849a0ac4a0294250535499e07787c3280a11ec0c9525f88ae141489aceb7018e13fa77ec28f053d2ebe0cb9115156a02ba15ccbe705722ebc2228594975f2f9c15c85af032e49a42ff85d5015d0ae615c8be70cc711242ca42b9813e2f9c2e8866304aa0bb49598a0111aa5214a148baf0a460ae25d7c1b919fe497a331c66306d61652331c595175e2f9c331926697e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c712831122e92f9e79b82512972064a2fed001180250ec4ad874901ee0b6431e8c790b5a17dc2fe8f3717ce18cc313824d09e23e7ca2c4c79a0023004a1d895b0e9231e2600c0f705b2139415a912d0a6618843138c011e6d400607b82d90c7a17442d88e6b056a13944ad874921753e8e8a383729f0b1a4c5ef4ed78c4e3cda735d0f72549205640a8e6a943b0fa41ab4989809e439431a8e5f0a8a064a4bdca9d0d262a6a40ad021070640920ebcfe31dd2075c7ff45a3a0020a0440a85a11f090f0e141827f1f4503de03885a3078626244bd8a1d1ffa3b5c152935901ed25ee2d18989078650ec7fe8e971dae0a94158827101ee3dc44bd89a29daf50ec76b8c669ffb4d6c5754ed7a54e31ae8dc907298cf26944d1c69713450f0e27282b50786139415a82d918d644b443b86271e6e09dc0c68c6698d7061c16c84e5056a44b443b862718ce09da554c9151c7a2aa2605d33f06b92dfe3c691630615168e03885a2966f422c74b838328b242524bdc1131dad168e16c85a3277231ac330895b26b6139474b87490c7a097c4bd8ffd166e0b8c88893dd04f2003c31885df039a41240af830920ad2cde2b492a3044d25ee2d18c6b0cc2256c2728749031a25ec8888b9492f7168c635866112b64d6c2728749222247bc8458e97070642543e7c4130895168e635866109ca256c3a485a306ae443c28583eb87d6494a2d1cc6b0cc2256c272935b05b225eca0281111f722d546058e9721160e0c3b19095212251645d8831b004e0074076827b04f2003c7b882a504863ae41d981130cd241243ee85a30d2e1f3c9aa898092f731ac33084e512b61d244bd805306ae0d748fa933e92f731ac33084e526b6256c8458e970e922cdc605811107063ee484a8bb10052009c00e80ed03263dc48fa811316fe25ec8f54b3798d61984272895b0e924d6c04f847b05621f0c0c992a720e647d48dc869723d5261e013801d01d925ee4bd8b37130d347634b8693175631c468e89aa8bbf048c2da85df21dd504634b86931665418e127800f0f7e014432545dfa0c63aaa157d0731f7240a414182ae86db3e7c1b685dea54f0b64a17824d173d078e0f192a69dfb0b64126865b0536093432d8efca7cf0c7487387caa303093431e9181063a439a746ca991d0b1a5454e4e719ce23a342d08e84a6a71c0c1854f1f80a2014c13d4f119e220e0c1c78f169e233c7c1c48f109ce73a4473985a11d354abe48c84bf158d494e29c9183883e4a3a143c2b1109e0a1a83ac8c515dd41c648c8aef158e29dc57980fb0b7e3ef2833c2b105b2377c11390810cbe4f9a830d1d5014e01cc8694e778a6e41ca574cae920c20e3c1c08e76a0c339fc1c19064992f318c63a8513192d0d46242833d06a13fae83890670b4240d27cdd1d5014e09ea73dc5b315fd381e16c878d28fa212a640c9f704ed31ae63588c519012f5e34a8bd69bef03ec5634de995560ec45694c878b1a2b92640caef18d70ad416c8877225a189c13a8277009e319e076802706ed2cde2278b3718c31a544cd4c1d8d2a263a5fbca6901f62aba4c2c69513092f6e06e832b255e22325d2c0ad05e903de26d80f6973f09d413b804f218d26762bd829e859f36ec3ef824f01a20b3c8d344db89b6491a2e1c34926ba494c951868304e2527226dc2b509b612d486144db856a136c43b84e3174a44dca1785d91f3641d44ce85c3134e2e9c07d8c6c933b26745cf80fb18cd03de07b8bdb15d50b3e0f582ce97b712d4a1d40f781ee491a5d2c9a3056a44dc81f942f174a4d4c6354ae9a0de39ec1c490608db73eac0c482e3a86609ea07bc2b521862ba426f8ab7056a22046fb80f709be0b8c36d82d91c0e44b4a1b86270c46504413b818d01da440c2b286830a5e519464046db990e30746308bf70b1a10a419384b685c7153c5ed83570db6419207bc4df056a142c7f585b31ac6176407b82e31bd13fae15a82d9225a189c3738f369bef0ad443b4c818d2a269c5128bd10f16320244ac6931559060e8c184fd069e14342d98feb1bee012c44a81830c31527e22192e10b5e435a8eecdcd23ba504a5b7d27d1b8a2dba977cc650982266a2d2c79f0f7221b497785a4877f111c1df92e0a387115c6e0831309fd37ae6f591c3270d035620380d4a93b061444a532f810201f40ff46eba26211bc06c83230dd542be68290ae9ba319a43ee853d1ba24cba5b7cb6f242d23062d8808111814f96343868527c9524e7f590d306aa4dcaa45c18910460b747d5827506760d349bc4b6d8302171a2a9c53d0aa62db434f5489869e362212dc25b0386034487854819d8e4f2c0c090e286a30d4413b4dc188ae37048e64ef3836a073477954718a121fcaa37c18906921c12235c46b10d9518e4b484bd12ad518647784bd11d1517e131860d0cd151769bc8274a8ab150c405543785aa4ee412787df1b761efc0c6864aa86b458ca159200a80319cc28190ca9e77329c315870b091e44bc8ea428d9e760a344c04fcf86c64de276bc1111f7135766ae84fd1dae460a382c2dd10921c14091863102090d4631983509d43150c7e74d599d42356275ac6451d693ae630f8eb8811702c404550e986fa500276ec2a721d137be2238dee907b01dc76e42c3858620f2758c4591d61021e33d86770402021c0ff441585ba10528e3c057238d) (ReplayFast.packedGroup 6 0x5014a17863d0a6e07b43458c91047a17e404b81dd22422ba46ac876306f22aa41b68ba5207a128c13f85a283db0b6402e812b01ee225c3198dcd0a6e137c318862d04f614240f681f58ad2207a0f3c12b112e18cc3168627280a0b6431e8e0709e20c2a0e4c7c113f62ecc58b8c1b036a04b47ba412b80ba0724387812b01ee142416c82af00a6079c0fa8053268233dc8b6851483cf12140f382770c5a3242157c2d903922dfc09580f70a1201741d48dcd0d8a1894315862f08b219bc64887bb1ab20abc8d381dc855f0abc59b43a982560b6402e80f70a12407c13780e701d207245bf870f285e18f426f847911160ea40c99289239e07740b48675234e2624297865f04ba354c2ea93b4875314242d68c911e760ea48df8b7a911714dc8b6850911160c2c3818c9125122f863c18604911714245f092891922222c4304be18ec608f46868b7f0a6e137c6f785090e2217e45748373083e0c046a98aa906da128c6f485a3028209fc81e436d86da240a0e4c12b01ee142402e82d9013e039c8b681c9090a14549a089a599220d043618197215114562d79477077d072607b809f01ce0934095850905b2072464891750c42212c9ca43eb97c238f49104351934a38f461541c980ba1452095c05d01ee0b64095805306a21c3c0fa805d01ee04ac02981c90a124d045038adb0d860fac6b14351825603dc284809f01ce0d442b183412152358c0cb86c286a3017409594251dfa4d7a0e4c50905b2121404f82770e1e18b49bc83511ac60d042dc412b81ee017409581c88e1f213c3fb41c99b9a1164312862f03920b645bf87bb06ed07266e6862508b218bc31586c505b2142480f826f01ce03a431e873f02c6439c2948c3f2222064a095c53701ee1c3ca1782d90a12407c23c84df00ba45b4137863d16fe207c0c2913b03922f9c09591e50d86358c2af936e82572ba43b183791bbe38940568d5304822aa4095935b190e2bba095cfe71ce60e0c0958fb70506409a5f3c63d00ba03dc284881f0a86159433b913b285e1d8c2bc8be726b62aac71e8918839307240e680ad283d2f9e55488c720e1207e56d86c31ac616e43b183f88e1f03dc16c8509203e11e426f805d22da09bc073827d0a6e14540c2913b10ce176442583791bbe1d8c0568d53039209040868aa9151604ac40f8e7326b62aaa095cd2f1e2204ac9ad8389071e37a4841412b9fce0e0c82a9027208e04ac387484ba2be3f5c1854515a512509477e837686db38f453342cf909e20720fac18503e30d0464041e780a6121467b405d81ee0b6431e825f03ea5284a0288970fbe09ec5f3942f0c5a094416781ad0a1232e48fa81bd148635640ee82af0586079c02e848503e10b0e161823683e307c40f383010bb204ec29b8ae90ec62aa47f3903d1ce60e0c8138fdf0a2a411a167c2d903ea09ec44b82510c5a2f9c3ef940523ea3ae416786df03ed0b3e31886270476212c1b687ba85871b7c16181f683eb39ac07b850903ea061c0c081890c7a281c6ac86c3197247d40f981eb03de08dc8af935f0ec60b3a157d129255d017602e91b9055d170634b9328859f0b6407b8509203e0fec2e08dcd0d8a426c70982cf103917061fd8a071ab214bc29b8d53155203447468ae91c4a39cc7f38d2f070641548138fdf1f6e081c2e041f58ec607d2640d379190107d67358e67030e06240fa8e690b6e2762734c18101ee0b6431e8cb9061618b48d5827700fa34e419e89f683eb399c0c38181031203dc16c863d1cd219dc34181eb0b6e07d480f80e704de3e146e6862527cd3e1616c80f70d06407c11b867709be14bc29b8adb1aa60b3c0688f84a03f43342474f8585b218f4073847904de0fec7c28b7f03ba2ba455485791ce63f9c69783832366409c7ef8fb7040617027c2c65b230139a6733818101ee0b6431e850919720c2c456862b2736373495e853707ed399e0c480f70c7a08fc0f7887715b61b0c65cc50921dd2f867c28be098f331e4808811b1f0d31e609281191f1517f62fe8e69070e407a2fec38d06fe399a2fdc8c720e90fa644a8aaa81ef01c416c85fd1f8203dc52184e512b61d241f4824f0fbe003c76483ef2436072446a9063044a31e21f4c5fd148613944ad874901ee0b6431e85fb07d217de2d690bb1b590fa607b85fd280a290c2fd895b09ca077465c85fd148613944ad874901ee17dc1ab85af07d2358a2fbc0f70bfa501416c8fc114863e7c84384e512b61d2431e8c790bee42ea2fdc0f70bfa501416c8fc114863e7c84383090bf616b49bd5087839a256c272884b2432026477291669f3f1b1ca2d93e887df17445f283ef219532e630385af06ae1e5c50e45fb8bfa290ca0280f705b2256c27281dd0bf632e41ab83110b5e1e0c9324cb98ec628743cb85af07f217fca5c8618943b422c843838f1d1117ee3a4863d0bf632e450e8c7988260de47cf8c7897b72f6c47f502580a24c92810c26d00a243b41ae5001a4c22462600c05106b92f6e51e8a41135e2f6c51b4be78d8e06c416188968bfb029c07b82d9200217f4135830917ce18146d690ed0f052f9e8008c012876256c31e82d901ee1d242fe8be704d631e65d8841306f245d48764be780a6302c2d690ba8bfb400460080f705b217f45f386830b5a3cdc1288193003a3e8a5f3c5fd200203dc16c85ff17ce)) (q (ReplayFast.packedGroup 6 0x14c41ee8cff027a05f40f542e7a432035a0f5ce9720ae41fc8149091212e3ee47f080b708160b9a0e7c5c51235035e006827100ba41b417f80d7039e19dc314885b00d9073e00680d7031a0174138906d04d60ad416c863d0bee1f3c0e785331ac6157c79a41cf92f6061e5ca80f7934a03dc1c8838507163a1a06bc2ff056a035c33b86730d8601b49c48ada81af0034138805d20da0d5c1358287056a18f40e7832115b647bc4d284a50a66127c6b190e50b720c74253818703d600ac9568ec901ae33fc8ce4321850e174494489dc839f1f3c29a8537001a09c402e906d257605dc15a82b1219649f4366813d023e07740be81ce8263415c7f0904920fe3dc40988f22839f0d5c3cb81cf1eca3c4c0a28fd882fb05f4264900083f707ec72d42bf898a132462b426d98ce3f9c1c38e72839f1e5c4e089bb138a12644df417d9576131448c4167830a150c7f2845f0055057e6fc8e371ec1003616c863d001a057c28591110b66357480288ad1f8243ec036939b02f9057e00682b500ba0b6431e815f20da09e4007859f1f8218b431885df230e07347d6848f26b641d20afc00d056a017416c815f09a23f049ee927f0ada4a8c2b486830b6a14bc36f886b0bb20c842d181cd091e3ff42c78de917d6291478d8ee32089057e136800d050e0ac402e919b1d42461c2b485670f9e4f7433b908106824fcc9c7414191fe28ec51b89af145e0afc518400d856a0ac402e849305b2097c0a08adb0d86003488791f502ce12d42688fc1039e09e4007825303ba073417f852f021614dc09d8ec121f60cf40af8a1d07ea1c3219ecd311cea39747488e831d2a396c74c80bb041220420afc3831ff641540af9046839f01740b384d1096a0ad40a08adb0d8600348fa82d9204214dc8b68adb23de2f6c0e78f11067a0e0c7fc81d920a50cf67fd81d920a9073e7318e7503b2390a0b3c2b502822b6c361800d23ea443c158805d05b2059c836800f1f8207740e783f507e226920b3c2b502822b6c361800d23ea0ac402e82d904da059c7e090ed05fe466c8b681cf0cde117429187e919fd073e0ee81cd014625fc5ed416784da0a1c158805d05b2212468488cf242e059c293833d06e9003615a814115b60ac402e849305b2097c42984d106ae073c13c825305fe042c006942b0f2e2872408c0591ea100361ab87971d163fe47d790231ed241ec0ae81130019073e02e885309a20d5c16c8fc1056a050456d86c3056218f4136852f23361b7c29b85331ac6204467d80f5094a3cd487e831d107a16e42a681d1211e07dc0e78f8d04061e5c8298faf211a40ac844481185fe204402e4853856a050456d82b100ba214c836800f06ae2762429c2b502822b6c158805d10a60d5c4c489d983ba1f3c4d2c0f7134a0e1c1bf8e94934b3a2c1c6908893130bfc408d27d0cdd0fbe261890a8583233c4ec92168283486416c82c11f820a1c15a82b1028212d41f7800f03ba3e7c0e6853701322fc46ac870d81462f6a1f7c14105820b647e0828704da0fbc7cf90ed0a6e27721f7c26d0cea0fbc29b921b1d91050616c82c1056a0ac431e825f0e1a09e400786330c5a189c0ee88110b62477c04c81408e1b0b041ab82b50562262433a870d0e921b0c1c281dc93130b641608fc1056a0ac402e825f07de1b7c93e85a303ba07340a0497f92fe26220a0c3570f2e26940a08a1d9d163fe4829815f208527765f8938a934b3a248288ff702be41020a0c391028238d45224989963a131449542c18562017416c863d1916342490b82c110a645a434548538a12017426889dc82ff05fca49481f89121a0c2b5448f8146459a240d4050fbe0bd2157cfb51c163962142c3fb18d507b62a18b2a83530ac4a128efc81ef287407b838107063a5a07bce930712425202ec2d901ee0174284906080bb017407b82d903da0a140d4827104d6123c2408477055e16b41a789a5192251dc177919f00da465c06b42af80ba0a140d481ed055e17449a084f1861248620d4c28503da017414382b5056203dc16c94a10a12123c242847704f2003ca49825127ae3e7c0e6853703523564278866386260bbc95a866289e33eb428483231d6e0c2430280a30b7628d451d8a3d10a629020d4c3110351123e07b8509050a494c157d439050b07b402e80f7050a09c4284848f0922116415743a985fe19ba142c0f705b2207c86981ed07520a1436f8be4855f14dc1848be0850b01740f6881f01ee0abc3b184f1050a0b6431e90d309e211e413685790a6e222e1848604855f03dc40f848908b20aba40fc50901ed1eee177806d25764692337c0d12005168e12782d90a2b03443df44f19d520bf403644a3923237dc53b43a98ec63392157cbb11f450a1629b8284835318c431387bb035234ea142c05d05b203dc28490d304da0ad483341fb9f6e0e0c7d741f59cb60a1473641ed80ba0ad42fd405d85b23e6c02e41e7a372049408e8e5a825750a414c405d8256501416c827b01ee0174387889703ce03a41288311190107261fc81c903da128c14185a283db0fe45c08e3d1299079e07b812b112e18cc6e6805d280a1c3c16c81e7061614dc0f681fb0c0907b607b812b112e18cc6e682d90a6e017413d916d09be18c428481f483cf079c07b812b112e18cc6e684df0a1218b416c827b01d2017412887df039a) (q (ReplayFast.packedGroup 6 0x193c3288c68830752240c1451b9642022460b449f830a127a141c5c10505123e07d848e8933126452244a58a62435a24fcd5710a112665698aeb13922b1c53b8a8723ce2aaa247c12d1ef90a0e1418697058d0a0e9ad8b8f0cd21f743bb813f0d2e0a0c24789a313220ec44b9448f891e12644008a21076227e224ccc5107623042141c283130226444a98d4711f10a0e247828318762004507428388a60a0c277812d138d123e62f8c41100a2852208c4430821120629e869e88bf19443e944398872433a1b8c9870f860dc2211c41f1bd90fd689a92b519f613ea1d9c663285a0eca0fdc1fb22b50fc65e58a1f18d231ec5d08c2523ce2ca21f7d2671bba497a1f5cb1d1826022450443dd994630bc5d48c6f1662289c64191e717a50f0e5bb8a050a990e96015871d018a12ca1bccca11e7109fe02480ec8197032c281827e86e31534868412b82560b2a1b6c02301064f347c9844506b90d463238d8c85072ee41418470863b131c228914485eb108c29c42e7978a26645cd8db318c50b1e5f78b0c8503121414042c38fd6044c71a428393d62ee406e89528503261c600427fa8ca4ad489a426f81d20772136ceef06f109ae2c98589133d08ae29d85730f5215520fdc1fb18920c9c1958c1e83f70ca41958c1283e321bc0da88b2838f071c5fa41dda1364ff20e4c6732531071e2c3858b0b2232320b6c69512e5059e1b480ae8263426c992400380e20b6400181310c5a09d402e888102ce0624735822c82cf0b6400181310c5a09dc339916d028343ec91141318006017416c8131280a027c23d81410cba093431e91f50312059c7a58b9f08c20cf40b74167a646485a0a0c2d900060504185805d02621974126847b013e501431e8167053e058c0b693930a86202c992416d8262501402e865d000609340b39425053d059e16c805d280a1974126847b0c7a2e7c22a9217115243942b0819282830174098865d049a5014001830102820b1c90b91f503124c8a0a0c65d049a11ec04f940505b218f49928b9f053e15ec7eb413180060b6431e8131028217dc73582d90006050431e81310d16059c185816d00ba4a249a092171e6e18c412782f5174a0dd411593ae82cf0b640018141061605b409883a500ba1f7c13d889709022e94318825304560afc90b80ed003a38c20a0c63d05b204c4345800300ba220411f823d01321c3c1808e07222a09ac29384411a12059c0e38c91030a140c299940b04ee43f421093dd01a2387c17383eb028238ac1a88feb071a0dfc738414184da2aa41b681c9078605041f741c7888209ac31e868b11024d0479b86330c4e093c68281c701ea43f421083711ab21e5c7f38aa882cf0174098823f0e1e44542938d0908820b64001826b060218f4345809911021f7c44b82e3215e502c07a853321fa0dc46488d5903ba2ba40fd879706da0a0483d41419c7a0aac55541318006017444082d9026205048fa818916fe2b6c13582c106ae1e5c8118faf20ca3a2c141811912050506098800300ba220416c870f02820c2c13581671b7609dc162863101ea0afc5d290fb03e24444912844b063907c65d28b7f25120dd45d2911d26d9059e16c800302820c2c387813100ba09bc02782c3222206140b381f101da4f7406380f50b46013c5d2827e83e307c490b42c38c7a064c79b816908aa3424256863482831c3c0a082d9000609dc1298631026236ec02e8b390f1a220409d824104d603d410f82bf21f60b0c8888cef063b0c745748a8a863b0db480082ab20e90b0e9b6831c82834294098804f04de1c3c001805d05b20504888816704fe158c3fc93dc84ff485c33580ec82833cdc9f9831c8263000c16c827b112e05048fa81310dbe0b0c10041318602050400182d904f604c40de86db090e1c12098c003112e189c16c863300ba09ec8cd87df19f605048fa86df0c7a04c4318888115b60b0499290250f2e00b48328f171fb63ebc745907b204609fc05889da8283000c44b82510c620b6413d87df00ba220438783dd06160b7c16288b722da03d415f92170ad2077456d80a312fe05021eec00305b209ec44b863d0c4e18cc09890a50e1e18c402e8241057e087c90b9325003a4db41ba435192be0d421d2c2d9109e437c3fb41678c7a059a19ec24d0c7a4c945cf899c8643466c259431da14a4a241ba42e7849e50dc79b42bf9e3e4e0a136c5fd102909ae8cd93d3021508b656d86c283eb3a842b240038612000a0f5c997065626020dbc63128f105f624293dc8263086c35f40f78a8a1c4a06bc527222900366f48aea8007000c17f806d075a2182001c0d722220bfc06b800d04e209ac14382b50562017431e82e715b603dc8b0942b23f250d411480ad0cb207741b7906d23ea1b341d280030276012c07a83cb07f214dc09882bf04d903de15a82e715b60bfc06b800d04e209ac14382b100ba124c31e80f720da142c8fa852f0a6e47bc366810b1f1a05f40db8053009607ec78883f91a5e127c20c8075075a36d487d80af0af2139c101822d036607ac0898c6728964a4c6d8899883d73dcc7b68157080e146a0dbc1b702d23cd20bece831cea394474a8e5b03ea3a6410480bb02aa02fc203921511421a4c44e40f7856a0b9c56d80d7001a09c4158805d21c247bc88791f50d9a05f407b8053181505f608582ff0926) (ReplayFast.packedGroup 6 0x1342b6405585c615742e3819b01de01542b486230c7219dc2da862f23be16b404c935b0fa5015634285b51c7202642b480710c4601542f586bc8b8f15b42aec55d0b6a1aa22aed35f1f5a1e54881922705c64d6c31c865d0b8e19dc342855d0ff21fa412a866f0c691fe67608255114d171e31c91030f2a3eb491382e326b6171c3f4c1cd0fa7028ca0847958b5a1aa47d687952206489c17185ad0c721f4c2e381cc8fa7198427287d28f2b49f40cd832326b61a4c9d187950c8619a43ee877726fd1e563ca8c4f0f562da23e9cee522c91f3ea3084c9098227c23dcd46309922f62354c2db1a720802351c6610d2e4904949828d0f55171e4568ebb25650ea634a8a6085c71a8c17185c713190b8e35484c307520b8c349857516f91c1607087aa8d531aa41d482e325164d6c382832324fd1eae30592730cd11c1638287dd0cd218343218c3713c51c163bb8c0913651aa61d4819b0d262cfa1d4c3a90d52066c4d846a983360ea432382e326b61aa433487dd0eee15d45278a4d064e11d4375c0dd12011aa60cd84c30aea525a1d4c2e30b8e066c9ad86a90dd61a4c32386690fba1c94a0e877713ea27f419383a88dd74d6c32386690fba1c94a0e87770b5a461c93f92d10646368423791050d2626fc67f8a128d531a4c2ba84c3153915d694585ad0892492a171c5c703364d6c34b82e3170e2cec4f280e126c64e0433487dd0e4a1ddc2ba42e38b8e4be40cd869716e21a5c61c935b0d26191ca0e872d0fce0b8c33445c78b8e0d2426e873a8b8f14242e382db0b6a4e7c0de45c78b8e1a8e0cd909c8b8f01c42e388c7033616b431c85090cc20adc3858cd68b8f171c32fd28b118d171e463819b26b6198415b865f1f5a171c73b8dac8cbf485c11385688b8f3c1c7f9904d03b2454c47f45c390ca499a2bad0bf04ca49c45c344178cc230849b343a991fa27847e68a0a85eb105c17a433b8d2e41745f684c112c106dea4a8f3283370cec0db819a8677066c19d82dd04f2000c5f2882f0dbd0cee349819b06761c142ba819b06761c140918543280a0ea416e8ba30b6a3eac152935b0c7219a43ee87770dd60724351458fa3b63dea19dc19b000651bc19d857b8d2615d21a6cd391d550cee191819b1046000c1a6833b0b8e0364a4582a5280a51ec5d1935b0cd21f743bb946f0d2611d41d44575a892131c1d44521838a09720cdd4050335147634984b9a7f6482c5f4419b8d26066a1d4c69718b1066e0cd800f0752261c00180d90fbe0a9433a935b139629e455e891b0c8e131c33487dd0eee2324400847115922b54226911125c90ea60cd87df001e093c3878661294203a40018d570692170c2b586830fe6197c91883a883371c3c330805d105e000a065c4c308dd017634983dd00ba032c0cd449993d22e2c4a78521098e18246c643ef9b1a2af2173c6970d264a4c24c82e3898e26aa0cdc0030d262b7c5568a790c8e246c0cd8abd098e36341b58ae68337272c5568a4701122a24a508c8b1a1204ec04c8ad526222f7457640cba6b61a4c4638a4713962ab454493bd011202647798aec80bb017412983ef0972032c0cd82d9021e0b9c152827b05c6519c56e89c915562aec52284a3065a022476242e7950e15d41738abb0a3a2e444f38afb170232244a6451d958e246428e8cdf1b650b9e624899918c628641738cdf119115d69a3868f05c2163c5c88b8117122e1419691228abf140c27d44db9826022458e44b987de2bca247c32d163d0fbe065819b07e21a4c24783ee89331a5c62c8d8d08c9123e25c8b55157a2ab49ad8d8c87df1a4c625899b18ca286c22780dd07dd0fc634983dd92360aac53c419b80ba000c319825127f9032e02e863104a6094497a800280bb01740cd9171004e032c24c419b891e528402ec19b22e20f7426d80ed00ba0fc228ec9c9158e15ec55d405d8a3a017226dc3dd091f45c406c869312362af453c8ac901f639121eec3dd274a000a1eec19b00060f7483a92792825117e0448ebc87bb043c8a7935b0d26246c4e58ad514f22b242478a8886e31644578419b8c7a197c0cd867322e203641b883dd05b2225c7e08987054a153431a844d07de0fc65638abb150e246425d845e87df1a4c9ad8b55097219a43ee877708e22eec6258c5512f22e2a1eec65f033645c41b8800305b2225c7e082a5107e49fc83a898701b22d549ad850307ea1134349929309721aa433443718ce618f41f7419ba2e2519c32f863d03360f74076898700860dc485e922287bb000c0cd917109ba47641ee94130892108a1eec5090df61b0c141c5b91ac5066e00182d903363f0441f927f050612620cdc897054a000c3e791712696478c13791490336000c46384db0abe0f745f583f10a8215d43d587b917ae48723e7c2d90f9e3f040e647cf80064d2c46384988f1b2814331471d9aae118a389c63d16e910e669f84388e1b16b436b46db93922aac0448a448d7f46ec449466f911e1efa335c24f05aa46848784663a1ca339a22fca7715562b745638abb15d60924196845e8bfb2db401545f78d9a528218ec2490639177e2288dd08b47298c15589048b3f0aac485458f989228645cd8c63207626622c5c23f0b621b5c00145878a7a150456b457b919224622b9c4232169041608282dd04ea0604640455f8abe2e443268ba08abf)))) (q (q (ReplayFast.packedGroup 6 0x3b54293c527015d17062688bae80bb071402e85c08e871a4c977405d80ba071415282db17ca1b7c13d909c8e67005c057405d838a0a9484e86610e1e1f7c02e448b89163ab4a1f84888e3b13445b7471b904e527a38cc50523851c462828dc08dfb4edc00146bd804e4c5a354c5ad0f2119062498eb489c3138489f460d8ce643ec21345c784b249222e1c41b0eb1163e7aa91748b1746848ce457580922f32279c1531ea10ece10b86fc851f0a3c08843718b26327219ac38906690d462828f031b2d0d364108d2085fb1c643a182e485ef1a4c41042e7811206cc90641cd848a091c53141c5a6b61a4c0e281cd05ce2a2446389cb05b616c45f28ca70e121a74a1e812d15a90b9e284863b173a231a0e6c3510d26073455689cb157a2bb407094990e6648dc3d342cd84be0cb42ad87a70e5a15d2131c457274a170c1d982f6839b165c0018693038a01540e683c906e22b7a0e6c59700061a4c0e282db0cc2162c13194a109ba438c36f81cd274a453c34b8465248e20ac642879304de0ec401490bd1fb9098e0e2859704c6162ca0286610d2e4d8c17342638d2601541a685970b16071212dd11f0b764faa0e6c2db0006137487180e90fbe213c137802904b6070e0e182cd05fa07da0e2c1c5280a0ae41a886930b1e171c99a81cd163224cc3ee84f30f4e1cb413182690c1a0364334906d183213044bb44f3912630b20e6c1c5280a0d44349858f0a12171c99a82b90c8224cc3ee8697039a1e943d387690e5a491413182690c1a036433484b50922365c24583230d5213cc5148c8525a60ec465244f3a82613cc95989ef01b6246a354d06d02e1073615c88930ab615541918609242e19a425a86c5039a477432fcc71098226aa320d3350572274c32087a70e5a09a406d892c8c83224c59745c7838a50142cbc69314c1163e53082b90b1e30544fe8705098e25da2c7c2b9266a15d439487a30ab60cb455e4575904209a228ec4c7127507169ad81c486a3015494241c58cc2147416c80030e1e071402a8693157a2b7c5568a7906a2246a28ec0550cc20adc3498adf14c24cd47f94351898e0d4225ec32d0ab5071626e90e304de017412887df1d92047c0e2907d01a23acc05744ab8d8a47721aacedd23624bea1a6c69719290cee169911525520c2a146c69705190bae0bc8a3e85c71124281948c84db04240b7421b84aa1ec4165408f816a023a0e6c69318da12f460341cb8a0a04e48e1419b8d2605c60b884c1097a25920b8cbcf131d04f622993ec824728049599019039501560b884b500aa0b8c13683492696455489786250c5e18cc091813d214a4324057821b061251fa09ec05504da0d24897862f2696048c22d862502e212d428488370dbe1b1495187f305c6066c09e80eb07f6476400d81cd0d2e1a4c59991c5135509b602a81710aea15ea0b8c05505c6066c31c81710692142426e87f3106e455489792a30c4a18bc319845b04da03ac00d939305fe1cfa136c05502e20d24897862f02464d2c171826d214a4324057821b06124dc2136c05502e20d24897862f0ad6048c22d862509ba20dc36f86c525460b8c0cd935b027a08dc15280eb00360734772859682e309b4180817104da0b8c2d6928b230e4ef4318862310d20c2414d426d80aa1c340b8c19b26b60d5209ed2b30bd604f202ac17100aa16d42b68d3905b618e428e8cb90cea12aa12bcbf91b2e1b14189926683af353421340558a3a05c42848055096a0b8c0cd81d721924294699830106120a649b89473100d075e038819b05c6142404c8055096a18e42d6928b03ae19bc3e78b0f0f72022436c82ea82e30b8c0b885b5224a0d320b8c05503360b8c28e84b50b1e05c412b928b0675095e02a819b05c6147425a858f02e20cec02a819b05c6147425a858f02e214242d6807104da095a0b8d06d119e485c34280eb003e05c22c7c509256641f44038ead2539147628e8054895716d411d93c280ab197c02a4355a63a1a8a02ac055118d06ae12a82d305da280446a812a80ab06ac02a830706021aa2175c2f9230e37cc08141d785fa0c0c35441cba4ea0a620d5c05505c618e40d585b505b608ec2e381ff110e51e40b986310c460bb40e4858e835701540eb81cb276202640d5941103364d6c98e903883af0c2402a41aba4fe231c88181cb027601541848301060e489c9d8819b01320b8c13e935b0c7216b411e81c900e606ac17786930e22324429993a3206e416c2cb81d705d63f421a0c8b5284613ea0e5c05505c6280470f92270a8e15a20b8c07306aa0d0432d85430c724ddc91882ef1d521c6c0b881ca85ef170c6c442578c721a240e493a91d51015632f80548397095c6ed41718cb645e446a81cd0396477c0b880ad290a12ac8d6405585c60d3446382e300aa0bdc0cd86850b5a1c740388ea9194e19042b48b2b27c91906342935e85ef0bdc46345978f2a19042cb466f88aa3594756866e85ef16b40cd80550a1218e438e80711d520bdc35e47958cd21f743928693125a274c58593db15ed1c762d6923d27591af602a83050d5316b46539477275201b2342d06d119e1154268866f90ca4b54075434d8b6a0b6c1a682008b8f4e742b6455d85da4e6a1a6c34d0aba188ca3c434d8b6a15b41b0834c8abb28040e185b50bd60b4c71c82ed04aa18e4571858f0e3a) (ReplayFast.packedGroup 6 0xc178909f23b215ce26e85728933196c24c47679cd650923acc68d26591d3688b814c82470bb4091865b1621068e38b80a30346297a235c5af1f49068e235871701460a940d192ab123206ac5758a87148a06d429e81791392036c57c8729012a1ef496689d71555068e23582a51cd61c5c05182a5139229140d58aeb03462a1a116c22d156911ae38b80a315de1c5c462412b85b609542358a0105da196c80c812a8e7f24d4371471b8d2a2af238bc65725b91c163e1870527261d9c9ca470587f60a7234fc001194207647a4468592120cb4485451f8a3e23fa27bc8651d3d06ae27b865d0355199612c93c88c8f219475845df83fa08040b2855c8b9738d408c87ea8b7b137c89b45a58eb21a12115c1790455167e31786330e7d165e94187b88a3b19342c4888d0f524bf2115c5890455068e0bc81a28a2f02e42e5851687ff1d8c74e83fe882b16bc21d80af1de23e4a12ecf8f091105a67d0949a814710540b4854f002e00840c9940502d2153c20a80170042064c054807d01020ae428e805d104e090405141698cca10542a7931d05b209341528f370a9e105498e8597280a11ec0c98169239e2804a128177054a462c001824d057213743a4947f0c4a37348a183230ab61e743db869304ba2ab22cbd40508f6064c0b49425054a0b64001809f049a18f433988a70e7e18942cb84dd1e6d165e1fd8eb3053215ee17880ae8a3f05e4480451d945a0ab447f44ed8a2613b2261c0af0882090224cd2f1018a4e5220ac415054a39ac415441589320b741528ccd057210542db910f23161b0a20ac4c309320a94001851d06d6105219ec65b0679147628f82dd1cd6506c666817701b2198423292932672491a261c49905ba0a9466681810a3e013c0ee8002895711847b54499854a39ac3c8434781220d1c2de44158cba0b7412682750302147c4c38b9f082a457c14f446b85da449a1aec01700460d749e6441785da48221f7d1431efe04d21eec59f14d10efe7528706874f188492642a9856e379a12bc029251908be0c881c483a71a4c1ee81d283bf08bc90c41d3a6b6077c34981d30c7a000c16c82a90b6e095c32389e90c8e2d5463e8b8b0a1622b40e4894f16f20b44263878a84af077c15485b703a6000c31e86930a1647d41d3869704ae0c761a183ee84af14f42db863d0a1622b416c81c90006095c1e48bd518b226ac18e8c84874f289424c90c08553074c0ef82a9118d0c7e2218343216a44bc763831f22da0fe2154c2d9000618f42d791fd0d160aa46f783bf074e1b0a154d1f30d85095e5c5894f172e131c2ef41d383be095c286863b03a61a4c33084170b6e0b6c65c8d41039212ac2358245118e191c42181770c7616dc65c850d0a7a08fc15492510d8e1ca43e685bb0366300c191929e88d718ec2db8cb9233e0b6c0e4850d1a822de44f4846b172d12ae8cf866113c22d0c5b1846b825a0adc6aa44178b2e095c0e9869303be1a5c20b87a117564d3c5994417882e2bf47478b7884af263412b81d30d26272c349846b0985095e3498b5b03be1a4c0e9922f0cc2095c92082a90fc6147433442578cc2490428e84470b5e142c255866916c61f7412b85bb0b4911ae12286470a7a507438287290e461e8c235869e84b70b6c2db823f088a096a20bc2452656291a0e9c69303be19840e985b7082e1434512857b0f42491a2bdc63b17a2126616d90ef03924a5220bca5b0d26315451280e10f56131c4d341d3a6b212640ef844714b61e843fb85af0a1a1a4c20b92e11f26106c0e991150c062e9c59785d7048a05e44168c9a882f12d42688b55082e19a43ee893316162c8c3d8892c8933126438b941112661a5c3ee93630af619a238bc49924b1130e5c58705098e253a255cb5b0cd21f743bb8821226112660ef869314b621345d38647217e1cb43f38669096a1c6c4af441793a627844f78b5502f23fba1f7c2db214644ba154c2db0b6e08fc223825a84af111c413850b0b5e180c7c983c12229077e2a781de81970cac06541df912a4d6c34983dd0552000c02e81df0a12137477c8257030245040ee425783be1424154800300ba137477c86930d2e489438786cd239e095c514941101120fbc3358793229e3b7a1f7cc8b1b2e4ecc1388d1c84af0174284800309ba3be48e7928902ee504c16683230ab61e743db82570cd609765238ad515da43d4544425784ae149412e42cd89ba12aa0efc69303be191c1f78abd098e246a0efd44f07e20aa4001805d07921a4c0ef84dd0931077e0bb8ba711261e9c38b88a313d20b6457e808903be06cc0da8b79049e1f443359201093241f475992a885534d6c16682a9082d068e0d18892882f105c166805d02ee130c1228693108630b2261c6931705105e166869316990b369ad8693082e1a4c261805d059a231c0c882db047e1c242d88ca70c561eec3ea874c8fd32ddca0c42cd80ba05dc1668abc89871a4c02e81770cc206442618a5b11261e8c3f1924105b6017411f922f0b621c243348ca7096a18ac3dd8dcc89871984920922f16b636341e48b4709862d6a3e9c4d10a460d423e7c5131c8d1ee619684728f63036c26086451e550aa652782a914cd1e562dd93e88f234964156944a80bb01740e2940526391da66da8cfe8eb31374284865d242e233c6b2833901d6009400f80c5074a)) (q (ReplayFast.packedGroup 6 0x22c4042877b164a07fc3de81b30b52323a0bdc6d714be4b848408123031e1b5c0fd83572102178c0778d9b00e23cfc7b38f631eca39340bd80d48daf14e434186070612430a0c7c12325161fbc93f41238a72048c21086830dae087c1d5873300d5048e21085390d061b5c9708d39031e017410f83110fae02bc98283090792065c091903910dd063e3b2876900a6087c21080af079200840c74769a3160eaa3b2c5390d061b5a34fca53054e2432157c4f5281907c61be81f126be0ddca2c8027021e0aba1bcc695126d0b0e161869f06f11d0600d8cc480f301e4659442f8bce10ba39acff5209e0764784471783224d846c04705804645ac01191d316f51bc60018a4d0dd3241c01182a714c91b6622985130f1d1aa67068a8e8ccb206454745c9898606c215ec2e1057916960da8ce324ad167e3ee81771da1165600b806e8adb511485685388acf05c490b84b889ef16b45b385ff1b42107485386e91b5a51d42d686390a06335a261c003056d0ff603e808307f912ae0298349239d0f6619691ed02ee17449f486c717ca10942dd81b3010a4cb43b283d8893f1d8ca2c935f07ed119e0bc8cb484db18e4136413589ba04d2231c44322b910fe6b587a686c312b425490e486b30d4c8a891b686a710141e787d8867f263c34a898a867b1a5456442ad8a5e04ec2af429391fe24144818909121e3e5448a428f9d02392c09081171cad09ce312945284db16cc85041f1a8a20dda0f6c4f706ed075e12c911a834f18942cf40ff8a0613e2011c0ff0046065c00b806b0d8504c60f888dc8147005c01090f710b9008e07f80a3003e0a940988fd30246093416c802328aa3d2a011c0ff014604c47e98123000609346f282d9002e01ac0cb80ab0152008c00f82a5119a119c7a58c9109ba079c415880e8263028c07f8023003e005c152813100060b640358f4b09ba14241a487f30e6904c607f8fd3024720e43fa82ad10ad028e051884501ff04c4091833d01fd069623d818504da25f20b9c6fb0d8504c609180ff054a0a3a091c123054a03fc126809f09320694a02918b00060b6423d865b0c7a05cca3d81ed0de2118c09892250c56219c9a982ef084d05ce152812310ee028c095412383ae05cc07f81a704e6048c0c682a5049a0a4c2d6849f1096039c8d48705074e0c042e44293918e0a4c0eb817301fe069c1398123054a212c8d482f1087e0c046d642938e2e41d20ebc00301fd069ea0280fe82e703fc12682a51abd04ae56f869315b9048e07f82d90006093405182a52692048c79b8e6b12622b72091c2a50f2203fe0eb80ff26920a94735931d20e903fe05182a501fe220471d81d70b6a0d4c892818b06c20b6c31c81c90a86048c09580ef06de10da095c5b5224a062c8368173053203aa07fc0a3054a372c71d83530cb6075c2da85430aca4c64892818b02560b6c960863902e6256c27280ef067e1d2466d829301fd05ce0d385b50a86159416d8639039232e42ca817305de105c036433f8b6a18e4285833f277643ba1a9c1d7054a12ac2da84c306c20d641a9829904da00ac18885648987075c25582278b6a089a07fc0ff2176061c48344ab81463f4c71d4445a0324e4c1644437a6ee00ac37c919f047909b631c862f0c52151413642f785ee366a20bc2db06024af21acc2db10962b8a1a9c36105b616d40c5856d0ace2b8c0268623082e4f3a19fc5b50036062c0488eaa84db19749bb826d00550be63398507231d0a6632e866483af4c740eb829906d60a640eb8fd30f520a9421b8d9b01de1ec4945917522b2014c1ac850b243216cc2a1863906a601cc19f81190dc64e1c37c82f9034a4dc221bc5430c7241b4467921708aa06743e9886523aa03ac9c382ef1a7a0efe03683011d510a660eb865b0f520a943d8928b077e45d469e889b272e20fa0ebc1d70f620a942d280ef1fa6366c52287a9086e026414c44378b5a18e42858447088a3e4c3b4807123261b8c1e58cd724790a6600089c901122aaa11ec2590955075e3d48fd3053241d42d680ef1b362bcc52284370e82026400086a9047a0c040eb84c30a5614cc925895b1e5d1aa6386895b09ca01c407f8f4f021a076469e8f40886f16b42858447086e172e3b18f9283af16b431c8cd70ce6075a14cc7a90c723f4c28487b10b5a1aa4038818301322914152891914be272406d8aab01121b6400093f719ae0fec14c901924ba172a0c1c447069e44ec8b681828f633f4c83a47ab869244ba3d4c0a31fa62b720cec4d103391e766ef942706ee0c6c27c47938cae48123a0c92b12ea03bc6cd8099210a23ea222c3670e8110de2d684450de20d144178a8324d22ce421b43bf8cb645d4945931900a6505a113c22726be15920eec25523320b2a0d1c3bf0dc9064e21d933a82330cfc1a993768147068c2a781190042005c0518717280a23940c9411983ba04640d1833d86d6000a0eec1190346093438b80a30a9e0a94a02847b00060b6404f91d909320694a1281dd02560cf4339943d13922b4c0968a86826318f4126863508f604c404f411983460a9408c828f8cba0934a02800305b2212c14f829b173e0bc428489fe8233068c1528791054a068c126940505b2212c04f91a9051e476400187170146153c79b83c90df626b42ec8beb1d3604647de4791a80a0b64425809f2352) (q (ReplayFast.packedGroup 6 0x39941c684a7202108662989012842738a40588cbc80cf3994003806680d3487c03441ef879a0f5436f8ee883ab2b6c80a4155a18e3e1a0a0c493092a0dcc20f9012807747647324007807639940a08c79202204847a280c5000e0fec009c0031edd001e01d8e65028231e480881211e8a466c0628007201e10f40aa801300fe0bcc09d401383aa401c01d8e65028231e4003900f087a05548de8fff040a14c4809901102423d141fd84932336004c77480b100ae363c6c88fc501ea13cc80685db08210556003900f0a62404c22181d5200e00ec732814118f240440908f4507f6124c8cd80c500263ba405880572012152c9b8820902a90756003900f088610f49828301000e403c2989013007639940a08c79202204847a283fb0926466c06280131dd202c402b90090a964dc410981558eca157c87e8fc509e640320a0c007022f14dc807403b80e2001c1d0900e8027001c807917f1cca14dc8088c7902423d1436f84430075001e003917f002500ee024800321f1004e003803b1e8a1b7c8b685b71cca004c2128d8f1b22045c1f290ee822f45b435b86de80773994009900b070602e408981211f0e4044253810d2852009c7e290150076332ca1385cf2026403480b84e9079e46dc8a8842e807739940898f870242404425381110026402c3c7810d0076405415c8d8f1b22069c003807d084a0da42e38579245a405c30285e71b962bba01dd4291f8a1d8c63b900d083e404c27483588027001c6c78d910622004c7a2811302423e1c80884a70736483c0889429034e1d8c8f490131f8a140480684e9202a0ae41c7912d17e5004e36f916d07e64622003c0071f0e004c805803b202231e408b8e651e8a03f61ce91d4808b0c04804403b9b1e004c805803b000e3e1c3a58e6502263d1424280511b220c1c2998cd701da31fc2b181ef0d99001e02283fb1e8a3ba4a148fc5028a043405e80132016001c1cd839d01fa4042003cbc30ec6404c003900c808b004c80580450216466c00c8f45094e404409080d58d423992022c04501a903f60908e6481ab3d14440906d013e366c15c9014808b004c80580510076364480a8197008a0c5418b8ea721f1011602883010281010e1c790148077401c38390150026402c7ac8e65200e3ba401d838f1c221ad43b980430a5e52bc8094043a1864d6c54d403b8026402c7748e65005e0e6c732901118f2048406a8f4520261da41fd401380260df41c180711cc9004e77483d506461094009803b008a0c0402140458f5a39941ea804503a233d436087730fb1011618090090f5a399402b83d5016a01d43ec876f0eda369402282410406086410f875f01fa3ffc80b815502a2404c1da8f871f8a46548064045860e1eb405a8075084a363c6c89115008a405c10b875f01fa05540a890131f0e3f142929274808b43542fc85330245010e804807f0102020c6c98fc51ffe0fe415d88a48077004c73290071dd21c5401cc3d50d761dc43e2917710c607440ea8fe30b6a405a009cee907aa00ec0358017008a010c7f18f45202a15440388753200e45dc01c86bb00264fc23a9c3d500761eb43d8875307460cdc23690108f630f5405a91a28f5b1024203901721aa404a3abc3d50ead1ea60cb90148f23496c67a478f819e4c2a3b2d0110eca31e23b4c4a1095e31e23b2c1211a223d1412a8cfa885f102421747339c2a403238ad21f1c211c1e2f990148e0b0e2480a46d787224052307ca0322ee07440ea8fe30b6b38747ff45a99a5634a4344447388764612210c02303a61eb21d3c2b5074e44b21c5c6530cb213921a2c9bb14a2036c48541b7822606da150c38d1e4905069bb82a081a718a4696919f0ce619d42da9479261e15940bb818906460d140a08b3901a60fb47768dad0e0e1c5436185f315320e2c3a4920f0f9231045e08a151f622d7a0a0c06f0ce605020ffc0230e15063e9df8688831741b446b9216830f0adc6b6417b813e0ac480c91a88247048c00180f6824714e4341860701ee14e4343908107920c242109115003e3d2c38740f78a721a0c0c3817b024610840c5917501ee15920c5c5390d0649a4970805d10fe02ba0c3d2e102f60174091908100a62e520bdc6d702f605dc091908125c2061c2a781fb0316063c4fd8c13258630aa0c7c18b21024b8409181870a9e07ec0bd81771b36063c0ff87b90c1e4ae42ac41ff83fe1e9c396826904ce008c1228b8883ff385c629418f8ef61dfc3d1872d1b5d062e0c3817b02ee14e4281908125c22d845a58b59031e11442cb8a5a830f05ec09185390a064204970818b16ca277c5b08b4b16b22d142288327031e22c40c38af4831f42046cd418ba10205ec0bb81230a72140c970818f1b36420455d92e12102048c0c5817b02ee07fc5ef89f301de1c14134872b0de6053404283d51bf23d5c17f84f683ff4b8484085390a06048c0c5847302f60c9c0ff877f226213144ba44739886306c1938bf2831705ec09185390a0642040c58c43142e2fcc07081ff0efe11d42628992831742040bd8d9b03fe1dfc9e28aba830f062c053818683ff05dc396826904ce008c1228a76831f07ec50c8c751892114407084730efe1cb41348267004609145cd417b824614e428186870d06420497085bb031e1b5c0fd817b1432307c5b28c7518921144070883b08e6) (ReplayFast.packedGroup 6 0x23653f901280d302d4203849501a901868ca80cd1d7614e2023ce65016200de80680371cca4044807838d005e3d14003803100c61ad43b9840700d2405201bd011005e3d147328007006e110c1ed94572016010e1c3803988da256201bc50f202200bc7a28e650062001c03086ab0d621b4c3c38d791f0e45bc805838708da132c267849321fa405415c8de12626157a008c02f1e8a00dc00380110072031c0218e651f02084a021cf59002100e601c90110022403c0178f45006e001c80683d10086399437f802f1e8a00dc807900d07a202d404686c10ee63852021c38d042500e6807802f1e8a00dc00380430e960046807802f1e8a00dc003900b19822edc73286bb0da200441bf9011008e04cc071846900710046807900b000e3304732802f1e8a04bc808801108d2011c01c4133805e3d1405f80c11f0e48ac7e24011976e1aec36880b5006e1d5c00880e2825f2edc35d86d1016a11b458280110ead022e041802f1e8a00dc0038e2904260f3487e82af09ce022c7e24047816a00bc7a28037000e0e8c25084a720263e1c07980bf0daa1ae48c68bb7011a038c80583cd08d2011c5ca40439cca3304805804304260f4480680d181a203f61cd87628087403c0218e6481e700bc7a280070926129c9ef8f8681a30e6c249802f1e8a001c0639483094e404c7c38157274e43ac3588e290e963992063c37d01a2031c09b40d186fa404c079807301a103ce956837d0ec6124c20c83db07c6403c77480b5080e03547c380730481035603a802f1e8a001c05f81571be2080c21840d19cca031c1be831308323ddc3b140c786fa1d8ca419011071a403c85684f501e9022e0178f45028a030435586ad025e1ae4099802f1e8a05140a981512026402420d91bd245a022a047c537202100e601c8f5900720c44807802f1e8a001c73280310172023c1b98403202a030e1c788af00d1023e8078e65017200bc7a28031000e0df41cd8063202a430c35a81970ee601a42018409160602bc80b85d726b6087c80a90070be62bba034c19708664a6c2f390070ec2405a01cc0392016403c2979013080e01a437b8e6480d3001c61e803b0d6a40343b98f810fb1016615c8918807730f495f83528073402c808802f1e8a11b4003901521864d6c4c1402f8072402c01d8f87018a00bc80781ef00b24744732806904fe3ba202cd21707f500be01c900b005e363c6c88413011e016428492170912189431990ab0f9639941be803500cd016601d8f87018a00e4805802f20224744732838700b1023e209803b1f0e00e4805802f2022001c3588787011e030c1b98493242e47447328387099a4d6c80a40c3805e00e418d8dcd003a00ec0aa408f8d5a1d4401c900b005e0df41d084430892399436f9015218600d4774808f061a0c641b2900d07a6308c199408fa02a065c01790c3088600ec7c380c50072402c6c78d91011e18cc31386311cbe3f8c2b4805d0aa22b72047d015032e00ec7c3841307f602bc8cd84b105e20a6a01dc039201600bc80880070076031c7e2808f23b2399401a80c3201e019c35586d3101a0862061d1d91cca00ec0638fc50072402c0038d8f1b220bcc61e84090d56405c369857d0926030a047c039201600bc8088385202900ee01c900b005e404401d837d070e4754732403b8072402c0178d8f1b2200ec80985310a56403c0f791d91cca01a41798ee9081245b436f901723ea07cc80e932104ba15d201dc08f1f8a00bc8088007092a203436e90eb0f121ac42658469007601660038d911c523ba48b680590dbd023e01c802f01a233ec36280ef01da013c3ef4059a3ea4c8201cc0590a16121c343868300a20c4401c835f27824dec80a8197215203ca02cc05101aa00e40178059201e50e41cc8881268611fc047844726fa0752047c03907324d0c23f90b32872196420980511b2237ec2258c910f52163a02cc0591dd201a41e683d1255a4032034c007005e40441c68e290d6a1dcc35686b9016210b42048405202e4034041860f0f5a401a02cc02f2022001c9f1900f01fa399405c838d00b2023a01cc311005e404400380bd018a031c7c38fc5029e00e477486df27c6403c034814102021b743b9808f026f01cc732408fa7c6403c36f802f202202e41c682ba80d3001c1be839d1cca02e415d805980d21dc201cc0c51f0e031c7e2814f00ee016400f8311005e40440038d8f1b2200e41be839d0732399480780b11c521aac369880d0186404c249841f0afa02bc80b8203196100e60628f87018e3f140a780bd005e40440038141020243ac35891d51cca1b5c714402f9b1e364409b802f0072402c028848506224d0c51193d50192142c2d983ff19aa150c7f24039822e00bc8ec8e6505e6101c202901329064032017c08f23b2399409b8ee9005e02c4003837d073e0e6c031900f202a402c35a921f03de1dcc01c842f086a401c80b85e326d1023e09b8ee923b2399400381d10a6e403c047837d0736280c1ea900a811f023c8068537201e4764732876329060b6c268901301de101c179900b00a2288c0c48c7e811f14dc80781d123b2399409b8ee9005e010c0474137822e1b7c285916d084a04dc26e84d1090a35fa09bc6df0a1645b46c8813701dd0bce00381ef187a4afc3ec42bb879a0f8c399408b9ffe022c8034241a01e))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc1ab808f01422644281879c8143023c4c081eb25b226aa047c3cd08523184a03826b21110236152912d0ca619c4706822680f30f340338045054a01e44958e0d0ce2430c503912d0ca624b4490891d096a247c31286230c7e249c95883270ef6448c34a87a30a1e144c4948f8912462494045c5030b5a216c27c407981120f340338045054a018c34a80791232383433890c3140e243400184b512163ea4480407980ce011415281771232245c503912d0132290c311890101de147c8c388db0001018e022891a808f366c9364045808a383402380598046427452f8ea314ed011e0228023054a0b6400184d700b20114706800309ae0b6431e8023054a01e48c5804f00c6079c0cb8367283e011c75f8d090a12485c63e807b04de3eb42b6922306c1011e02380230c9603d404582ab0b460f74333878b14d9022e5698abb150e1e2c096811d024a394a03cce0d0006135c16c863d00460a9444b87df0c5a189c318825106d620741b182bf1f960eac224844300ba41d2031c0232335016613b827b04a6462c0858214808b018c022802300ce011c53b8ac709462aec328805880c7011403182a5004650bc00182d900ce137403091d901160a140cb807b22da0c7c25186db00f1022e15282d900060474092806110ae01ec8b68e33063e1b6a03dc4dd290203a4137802903025172031c067008a018c1538a5e80f34ecc765406380ce01140314069804629dc033c02307e1018e0118a7680c343344204059889e232425d8ce0808f011c15589c8808f008c4d94045804601144d98023054a281c3388003008a21dc8968625218612d4524802314d629c45348a7911921dd43bf87810dea406c24b850f008e29b2022c2a5140e19c4001912d0c7e430c25a82a713621a7c0228a50808f140c27d812917fd011622788c901f63382021d2190c6e142c2d78cd68077008c01d909d127100ee28582a50b5e18dc89692190c42335a01cc0b7037600cc39040378a821714008402f8a160172008c1b504920af2003c007079a00e480580370732403c00880472019001e00380591cca00dc1be802f1e8a00c401c900b0732403c05c80630d6a1dcc0088732807300dc1be802f1e8a0164732803100721ab40334039805e3d1401c901108da001c02c8e6500224034187803700620df480a83351fc61d4419883cd07a64aec7744039806e01647328011201a001c1cf839b201e00ec805403780b2399401b900b0e0a010c8098045006e402c02c8e65000e00e407990eb0d6230f408b4039808a00dc805802f1e8a001c8088d750071010e022803720160164732802f1e8a001c25084a920221234021404580c2403c0348045043101a601b900b00b21c147324045805e3d1402c8e650062019c5478011201a102c022803720160c3c00386ab0e9e0edc2898964808b01141b9801d006e402c008900d079a0f4c03440618022403401b900b00b23994003803a808b00dc80580591cca00448068007082600ec8074037862200dc2498373083e404ca1c900f0f064d7c02c8e65002240340038d8f1b220114a148111034e3f1428084e9202a0e3c4ae4045883e404c02c8e65092650e480780b9202e100c2b7802f1e8a00c4008900d00f6001c7c3815700c20114803820b238d01860ab80591cca02e480b80570022403403d802f1e8a001c7ff885f00f2084490f8ed324d64e143cc8da50ba6173428984290775011620f90131f0e055c02c8e650172405c02b8011201a01ec030921f1e9a0112030c41f20263e1c0ab80591cca02e42b7802f1e8a00c402b8011201a01ec00393850602402410b83b30bc610a485281e503a20284774404185b606f201bc0591cca4054030900f006e3e1c9f18ee900820e440474041805e3d1405f80591cca001c71486ab0da604040ab8218806f42cca1c8413202a065c188802f1e8a016473280310022403403d8007178600dc02080af202640fc101840b011640240ac808d19ba401c05b91c6811b40248099017275e1a442a18103181a074c5fe408b882640540cb8011077a46f442f8a9680c340540178f4500b239940188011201a001c20280b9018501667ac86f7202233448078011201a00bc7a28007201600f4187837f079e11b419887550f0e40549ad84ce808f0f4403040418722404401bc4a72871004600885370106106405780070106403c02380410832509c80a80591f0e00dc8058e65187a1acc352921f0172015c101808b200e17cc11c408b8f5a087498290090b3a3ffa02cc11110ee0162023c0372016001c02386ab187a0104732404780221b4c25080f32025010637b8010806f004401b80d11dd100de02683e30d3100460088ee922fe010480980111dd20eb401b808c8083022c0088ee900820f9c1f28d8f1b2243ba020c02f1e8a0044774808b07c6402c1ef900f28ae0f340238fc5018218640178f45202211b401e837f000e01040258e651fc630f43568751231a0cdc0728179146d022e045801d25690236442900e81170044034c6991dd1018669c8ee8808f02340088ee9075a011c80780370a1e1a741f28538806f399405c8036808f00444428ee880230eb4008804720263994808806114fe3f12030c319016200bc7a281450d9e022c063900a8023334420c9011005e3d148078011028a3f140308f8700d2) (ReplayFast.packedGroup 6 0x2b447948147060a04a409682cb150903ce70688ca811f0ad404740d1849a0a6c14e816301a245ea072c97b0006293407280f3151a1364547890726663f4c53240f381fe039654e80e512f644dc5328003149a26dc4838edd0e46484439487a3005e1fb45498a950a764bfc22680f3146646d423385550646352c6e6879681e725ec54e80f30c6e0b6c2d886c7039206cc548946d08a229ec5468509115903ce079897b01ee0acc53240f79d0a2a64017897b01ee2a343328003149a03dc7428a9902062a540bb80f3054a4bec3918a930a764bfc2268257151a114c080810f152237346a5930906b5040e4bd81010fd903de0018a4d01e603dc532897b120e4ccc35440f7856625ea079ce8d020603dc079410392f62a343c9897b151a25445478003005e26dc5268a650206241a087c53b0e521c8c3d192ff0aae114c19186c51521040e8ff82a701b603ec3ea810f1e51040654680ff89be25ea07bcdcb12f503ce4db8003149a0384234897b0bc605dc3308a65048a099c39586f301e60b7c0d8819116ae153c37880a71eba05343da8e4881e7000c52689b701c205dc12282670e461cbc4bd86e9120e442c4408a8e81cb1a5454c40e385da06c40d5403d82f214f412381b5248a44cc88487290e4600f404a87bd242248340ed85a70b562efc059814507a6085c206815123ed03561238179248a1ca439187bd24221fec346904a81a3093c16a86750c7a111414a8297266e0772063c4570a0a13fc1f08718818736e426f93568183146c50840bf9b36074c46840b9889215cc8ec90d8816b142c6a040ad8516043a051c91b1212243c3e78914809744047e68327151d00be01785ad009614dc30385330c720c0466b84f700d900be05185ad009614dc2ff92690c0e14cc017863919ae2ce40568192814716b402585370c0e14cc31c80a2809716b431c804b0a6214ac86b86070147020c2138cd6809716b405185350c724b8459380b50cf64fdc02540b58b5a18e485d80b50cda109c30040a3824617fa025c3050b5a4b8434385390892012c22084f7005e18e405383071cd6000c45686012756028ca2180af045234f4409854b0526273c10a40a39cd616b469e881312aa058c9ba80a3290d012e6a8804a815b0c04036841d28e900be2d6802f1b4e14dc3038639230e18a491d40678a8a15aa025cb271acd00be0178309005e16b41808307016a4dec2ff804b274100be94585ad0c721c3400180b900e2019c02a802f104e111c4568603018206c405f84151f26060c2b58def015a08a4077862f250e186408180192002042c156821481834e445d281ff27ed02fe38680b900ce015494585ad088e1fbc30140b98e1a000c2d6863905fe0c140e480b50c06012c648862900da15ac17783e3247a34da05ac6390b5a072422384410a6a063a033c70d00060164038928b15ca16b40338603088e14d4385804101322bac5798a4500b2171439a4067a5161c3457280030b76019c05a80ad044a0cec3638aeb1392297c48c8a45150e01642a080db0b4902d694592f280cf02a405585e0809714cc29580f6801f0124025800e80c718e458040438086018c2d786730a0e019c97b819080c7141c0218447195a018c22385af25160f0493d40b1949228bc0bc8a6e80f33f0c56f40638a0e16bc031867300ce06e402184a50b5e141c03c40a1a6c235b2046c51f1221022e9b08ff280f3005c439836c80cf18f47e440638a0e11ac021c5af0a0e19cc16b8043192205ac460823f00c607e40e0901d0876180a031c0630b5e141c16b86730d1232440b588c10086019c0e081e908e5019e11f861f05ae23042d78b931792493a031c04305ae16bc283867309ea0f0434482d70c3e3dec8de90f08087010c283867305ae16bc96784f8808705ac0dc403b80460a9402280670076253470686712186281c8968653129e250c49e84b512821894311863f1292113c0219123220e1a5428785130a321dec3ba894b128a1d6c3d787810936018c4a385890a76326425b83950a2e15da031c50309f216b4853885b07b63abc93d404386460cac1938947294624fa01dc067008a0a9401d88fb1c1a19c4503912d0ca623f447788e911da23d402188f30a3a23da021c04500ce00ec47d82a5225a010c046865311fa1a5495088f88087011401d82a500ce23ec33888e9225a194c47a8e0d11de18fc3118625140e23b486184b511fa23ac95883270ef61a5489187a311f2143c2898f8911e2022c479403b808a0a9403c80631c1a19c48618a07225a194c25a86250c4618fc01d895712de25dc4b489670086028419190a702d9028602289670d2a448c4b9850f0a2616b44b5885b01fd010e4b68589193900ee03182a5225a1884285918f00c60a9489686230c42430c25a8a071c1a0114050803b048a02c402189291302262c39e817702f2303c4cb40b180c60284022803b054a281c89690c3096a194c3388e0d183a02c434a89a081632614378824506e21cf40bb935f0d2a51ac4cd403b808a24ec01d83788143018c152808f8ce2000a031c07900ce011415289750a16016400182d90dfa018c047831f1e6e18b434a90ff15dd023e735943080f301e40478067008a0a9473589a90d2a018a047c079054a39ac03c808d054a44b431f90c3096a194c50386711c1a516402283cd0de2)) (q (ReplayFast.packedGroup 6 0x2734861913714e2028c056808d018e0ad452480db02da29bc6cb8a6d0172074415282ff06124f447af8f4f14c608240d282e51e8e1d1c94092290e3e475c540823280bf44dc86180a3015a023406382b51492036c0b68a6f01720b6c6918ab514ce3cc407c8d9714da074415280e506523d940398e4f05fe0c2402f93d1051e3d3c10482fd046105b6249818e8173031c05690c3011a028c24982b5226e05b408881ad1492036c05c818f8fda13840c741ada26e430c0518493015a031c0b68111011a0ad407d81ad1e62036c18483051f2e06bc76580990c320134a2b41af9a8a02240ec8a4f1f0639ec0c841ad811a03ec2498a2d01b607220b6c0ad2186023405182b5226e076c0d680e50fda05b20d6c7410f8e124ca10808d01f63e0c43281cf139a06b40d78a58835b124ca10808d01f61d044e681ad1f16219406c81bd0ae2173c7dd41dba26e430c05180ad09260ad443281cf01b20a945248a2f14de02c413487290f46076c4e68a7108ce0c8c97541dba1860ad489b8a4901b20a9405180ad10ca073c05882690e521e8c53780e5264e1fb453841cf89261fb427083768397430c15a8865015a141472a84570d8a072c1fa40c78146430c0469137136603ec24981cf2842351405682b50a12076c4df83510186115c36288b5018e51347c191b1231e170a063c4e1069e031a0edc1cf01b2430c15a89b1226e26cc04680a308a60f5c28989ca839f436405641c9a7663cc2056d0c3056a023408b80ef0146124c89b81c9015a292407d81111e6102b689b90c3056a028c24981c9039e03bc04681171a460a94056850b231e076c4d988c91f8e1dfc531872d05a609a413680b083b74ccc04640ada26e430c15a80a3092607240e7808d022e03bc15292071f8e1dd439781db136626d407d824522160b4c79882df0159076e051913721860ad424981c9039e0234903877f0e5a1bd408b80ef054a42fc1348a6702ee4ba40008089145e2f9407981d58d2a29e20d3c0a30926069a0e7c08d13762fdc534812714a1072686182b5011a045c05182a5226e18dc25f84bb01ca26ec5348a51217e09143948723012a1cbc88582df157a1a5417080f314fa00bc3c2867505a62acc31383c90d160b2451b82e7153d02b66f080ad059506f67dc94211ee106ee326865114e105b6249816c835f0bac56b40b983223cc47a080fb0161028e05190c310f6023405c8aaf035e1314547830915921a545418ac4835f028c28590c310f606ec55f82b5017203bc529808d155e037c691918f032228e40bc8f40814721ec0d78abf01462b220d7c87b21862a8415a8a53011a02e4557913714d60a945618245065a037c9638a39067a2b1421f83d8817321ec0d787ed037a02e454741bda18621ec0dd8abf226e29ac3f68ac10c9e0a9404682b514a626f406d90bf0e521e8c39182450b123e24550850d0aa62b0a0ddc02f035f03cc43d833c834f44dc08841a5a13247ec0d78fe883370c1485b419390ca03bc9c784550641063e1bb935f1dd5062603991d50921060e8bf918b040105c68ff879a82db03ec25f81f082d70b6c58a4155a61a296a0a9c62b28ea37320a8c6970d26197c0b893f902a24534a094151a7f2066c25a86c506921d0c25a86c502a21c64094832302a64d6c43687a50de61a4c25a8d9701b205542608147142505560a388fc82a71a4c4d384c118d9054625a93f91b8a066a0a7c025019214520a0c50920da504c42084dd05ea115c2944137a2fe3d6486241338be203ca097c5ad0b62162a092c05316e9048e52d935b112502ee69780bb016638fa08ec50927964f1a08bc34501ba037c4d840d594f2299c5368a71173229cc2e287ce818f000c26f8509018e00bc139848a818f03cc34a89ca811b4004046890b023a12d406a8909022e240406389110f0a18fc32986550cae244c48689030a7609147c888e6823b400408e80d9022e436445c411da00200ec06a80c712220234342890b08ea1dfc3968117120242fc091408d811a4364800408da4c2246406a8909022e03bc26f92db022e031c488808d0fda244a06ac91b24c2246434a80f3023a035447f41239fa6240a08ec6370b5e142c456890511ce0be43738d03121e4b7c8cf812d00e21b2a06ad261123218dc34a80f30b5e142c4568905022e240406389110076035448a4117a0024b6c08b80c705b20ad48968e6b1dad045e001811724c20ad448c4117a002137486140c79236028e017869501e5023604688191219023648a80c70a760f3408b891b1202239c2a786370b8a028c28181c905a643bc131808d2606242a063c3cd12362404473864d0a76153c2d8891511fe02342e293030456028c48580e50186138c06386c4822f19cc48a81cf0145043e0d2854312f9040626e8100819f048c58940ad819e02b2081c0a90a41040616e948081ff140c1a040f786fa25fa079c917119603fc46580f704be03bc2de8a75048a03cc562865101b20a9c85f872302022b44229872f01f6442c3c08af10d1e1272080c8cb01ee036412f80ef0b7a29d415390bf0e461cbc12280f3158a442c16f84df10ca1b140618af100a20b8473e8a8481ef03dc7e98a7481ef271c70680f701ff023c52e40f7958a03ec13e82a7048a3b7406d87230e561cbc379877d2216232416f8ab909be367c6dc93b30c66) (q (ReplayFast.packedGroup 6 0x47407390db06120c7429c86df03ee10f40df80ae801b04b400682dd10ae04048ec80d90d96472c0208ca8818751bc0618873109e13f4437883311a622f409887fc81870d2406180e70f56116423c90a90e75030e1a480c3030a063426e87e081874f940bf40a785b20934158865d0ece44e2007c00f012d024e5a589df01122bd203bc28925cd01d603a869310b101d642a805f09c6000c26f807700ea024c43c8803104a3f4c88c88908127017c271800309b212d4049881700be12d426c84e30006024c3f8805f096a136427180030126029c3bf872d26623f4c40d40a780be037c26c91011051024e04986ef0e4e1de405380e108e2184c01d8264814f2404464887c812701dc03a8d4f0dd6052a043c2d5280a11ec1588a0105da05ec32e80d080df0ae4011866928be18248864041828e1bb4889402586d60092013d2770401009690b8349001a0d2c01284d30012115431d906d0a122d4c0758847095a4daa006c009001a213c1b5881c801b00340c0845527f9003690b834b0672002416d836b059e4dcc004836b059e485c19c89f718fa1b7c16d8021004e0dac90b834b06720d242698c7d001a070c9c6400d80ba0bbc43d8be50df617645f5800d2125009e0748fcf04e9009626980090cea31f4339867924060bbc036887b174a45541b59391073a4fa40b9400988aa197401380410012009463e84d3242e0ce403786290ce648e485e806d06d619748af8087289a0a7a043c0530046042403580d280df002431d80270082009490b865d08aa0dac3c640258c76115432e80270082002401280ad00de1e3490b406f9ab2029c36140258a12009431d865d001211548728041260e000c0ca402586de485c01281970b2a1b0a012c455001219e49838629004e18ec0128105030209c421b402588aa002433c9307018e41b2004c00918fa0104013865d05b6115431d806f010e22a4049933d004a1a0c0614093810e01bc0208027115250144234087a80a002426980270cba115431486792472122475680c680df0dac004c00920d9006632e863b078622a2004c041001216dc16040098082009c32e82db08aa18ec0498009003600740249191279e021c398854d0b0215741514009812601bc90b82db265e01040138455090a3984188850f083e4e3c1ad80190c1a4e6400481f9044610e200cc4550c7600646f5409385b64cbc013865d0046115431d8109242e014403780d3140a00ac7d080932321034e33990fb0e1645f403640418a12010426886790c52034c339802708aa4b1424482ef00da183436f91a4818f006407540c38a9a198c00d8168815b135432e8784804f233c12c824d01d641b2012c3392699007e26b8019047a1974084836b0bd63efc8ce401988c2042412c801f0cba0064012836b06ce0e7401380ef0c7651c405782f102a6075a013d405004618f4138870b02dd009626b80198032007c01280230186009c140848502fa02b4077827117f5009e06186bd0cba009c00f8019004a0e9420f8c4701aa031c077855d23fe34f42b1834f082d0356230810904b2009c32e93991b0a018ca2340c784e2029c06340c3804e006400f80250cba01bc0618c01285a2f1c07383a5083e035433a86770cf618349cc91f127363c9c75440d5803201bc31d81090cba039c286866f018e118412c858105fe0a8a063c46104b2008c14c870b0b01030e31c801900de042412c865d000603bc816834f1d424ab4a019479077d02e68c5870a815b18e408c85610df1028e6898d150d1101ce9a3864118e5017e051808d015a017c25f80e500e614348a1862b231e0c7a039c0ad2186028c046805f097e039415a80730d8a030c19c871080e702b405190c3011a017c15a8073092644dc9d984bf01ca273452480fb149e26c452a80b9018e02645168a6101121a5476680f3059a11247ac8422818f01cc86182b5136244dc52480ad0146023402f84bf01ca273452c84e114ae14ec22981bb0a1202e44618a4b149e18dc52d84eb173a03ca05cc51314c101ce89b90c3014602b4046805f097e03944e681bb056a138424982a500e6091405c93b3018e035406d90bf0e521c8c3d180f915ae2b345708453090103e605680a3011a017c25f80e509c2273407c8acb15b2161c73740f9815a028c046805f097e03944e6913703761424122853b1cde2b3c2a98585079203ca06ac2451382270c4dc89bf138a14ec1d886d91395031e046819106aa026439180c71382270c6b789be818f1cac3798723011a03ec06d814d01aa022455380c71549035651e8a3f018f14ec73787371476117c55140b9a1860ad405c80ac80e702b486182b500e602e6061845701fe1b12039d137015a028c046805f097e03944e684e101a9017e05690c3011a028c24982b5226e031c05c82db00be50844328073039603e4315847d02d603cc85e814503aa03ec0934145949205547d940f9a186017c05680f909c251344e680b905b601cc0e580a3092644dca1080d9011a1b7c5f280f301aa176407d8fbb0bca06f207cd0c300be47543a480ad01720b6c03982b50a1201042454073956a18ac3a4889923a9017e0d380ad01720b6c063808d0146017c07d8f311a8a2ad403981451d9634e4618407381f63de483e8d9e80bf031c05690c3011a028c15a91371492036c79880f900be) (ReplayFast.packedGroup 6 0xd2040c6390c6e1bea01ac03501aa02fc31d863d073e02040778d20810318e431b863b0c7a034a01ac0d5017e020431c86370c7618f401a814501a632ba01ac6390c7618f40b8808d0242046c1be867f0c7218dc31d861d1a36340401a82ff02ae05ac1639429022214c427d80a31a4a161464b416b9a2e18e431b836b095e349434781c682af0ae44ca836b0221035605f837d0102005c33f86390d0218ec33e8dab19b2376401a80b702ae16a469a8da3040e4fd435986a51c0203520abc0bf073e388466c81210119053e79381908147005c687827d0522028c68541458c7218ec31e8170817f039400b86390d0219f431e8413026633646ec8057026e02dc055819104ae07441ba8373092612842538e271a92055c05f857f1b4605142058e0f188a36fc0fe4145840e05aa05fc157002e376405b80570cfe186c30b86810cfa38b42c1820b081e02fc0b685a921d6044c9d341338c7218dc56d41318c7218ec1cc8a22804f014c00b86390d0218ec33e863d0322095c68f835f07da009a040c0a90102379a051c20703424fd2040c0170266370a00bc081002e18e431b863d00e2336456d935b047e06449b08cb68103028c04094390261020605180170ec619fc33e814501020ffa0a2c0170c7218ec1ab8130826f0e441c38e028263005c07280a30c6e18ec4ad84e5015737fc1c48e20814300d40198d72810321d41fb407d8c7218f46c080430155005e0508309002e0204010807d1f4e1a0430f8efb0fee008c0cb8de6817f013c6e340a18612028431b863d00b2379c15c80be814318dc31c863d01424d8411d80af047e18dc31e80590c720c246f383690df5028631b808d0c7a016433f86390d0218ec33e80a1047e0c246f38d6d1bae2aec8ff8136814318dc31e805906120282058d0bf016103d631b863d00b236046b682b9056d028e054830901ea19fc31c86810c6e18ec33e863d1bce0ae4050823f1bae2aec04680df01de028a050c6390c6e18f40c880a081eb04c407a823b18b62d3a05fc67f0c721a0431b863b0cfa18f407780be81eb03d431c86370c7a2b6c15441379c12037c051413181ea18e431b863d032204c49b08186826318e40a240f58c6e18f415b86390c7a08fc0c8863701e902ae31c86370c7a1c5a054c6370c7a0162041c6370102020c05480ab032e36f470785dd1c5a168445d88dc821f4d8468340bf817e028a07acd6d01c7010c9b040b38166076411840a78a16029c1ae408b8322022a066c421045d029e22183fc80ab151c93140438d2601e200cd2e70435004e05386970572008c34980e30032029c34b80230d26197441589ab01ea004c16c940508f609348c5870b021e1c4c22a8f3680271a4c34b80a71356004c26380cc8027029c34b92590572008c34989ab003250443348043029e24c462c819d28e201548368d3d002503d6053801928221a5c15c80230d260ac492c80f50cd2010c0a7893118b2067402a906d1a7a436a07ac6970cc2131c2648c5923de51c463e822e819b316403ad06d119e031c90b4019814e1a5c34988e30032029c34b82b900461a4c03a80cd01c74d9432f8668819b1a5c15c8661004600244d59293098e1a8a03ac2db0572008c3498003049a0ac403d8b9f1356361403a8c7080330b6c053801902f61a5c15c80230d26198417f8a29135601d463880092526131c3c586690d460b4416280f4814f1a4c06680a721ee04c40d882f101c504c616d85b1001243dc0178023056243740e2817104ae17442248441097215ec9cc90bb0a6e0d32053c02f019a0ae434980a709a2135c0018079032203bc4108f42814f008c349801902f6033409b802f0cba05fc6f1817d00ba04c423d80a708aa1c4a0bfc02f00460ac41178079032235f46bd83050d1504de0178493004612d40bf82b1045e01e40c884470b5e4b8409b83050dca066c57f892f25d905fe25a817d24fa2b540bf883511be21c43ff88be82ff12d40be802f00ba05fc22481850c0e1a0c11b853905e2149a0c2c44900ba00bc01180d7216a029c117417f80061fa42b3417d9dce356a098c023045d03360a8802305721a4c3348645159101be1588e6a808705e4037401984aa1a5c15c80230d26198417682d3294a006402186690c864d9464f89ab019a4a4c0a79259056204c20a7c0df0c15033612a86750c76115483688cf00121c740a7934480870954a528a0105a619d40a8865d1356131c62c863b08aa41b4467921700121c745028fa1029e00aa00cc255294a4acc50082ed0cea1a4c02181510cba00bc0bf817d0546159c25c80cd0c76115446787a1268a0062021c2b9004619a431f8255294a4acc50082ed02fe0a8c021942882ff088446a80e38ba248d49f4404381c60ac40178255294a4acc500802302fe08bc021927482ff16c411f81c124ea02bc91e8cfe82fb0b8c93a82a3079223520bdc693151101d632284c10cd100f603a803c82e701d494b416f80ea1a6a0b6c0750d5d005603a801482d701d48b9416998562c5c0da8bb282ab41b446780c682a7502413c4147879647f41e3413185b204c4185414583a624c2098c7df03c64802093c69515a90466262931e81ff091496340f989c6017a070c4df00bd03563cd8271160d034e6cd82b9017d01062108a76801b0b7442b800d0a1e01ec28484dd0202)))) (q (q (ReplayFast.packedGroup 6 0x18ac26e910f07dd013612682b1093100fe5ae80db142100e62df8a5a806b1634072403386460ca416680e480630ac404382ed0cb60342016c42901c9007619580e4802f005c00e402b800a02d200bcfd3002d009e1968c050f71005e00b8ad3004e2954093805f09b2137c07c80e5096a00ac5c68a0d186a317c122803b005e30dc1958c5c80570234015933314d900ae02f84df1561009e047801d95a6005e3498ad48017030c0014005800a462c005801d0c6e18ec31e8d9a801700148ec867d002e1a040058201003a18e431b863d021d0076002918b0d26001400b86390d0219f431e818300f203d2005d17f000b001400b914b0062009c072801d000a002c1c880a0803b009c25a80e5003a332401f8cd8803b007400286390c76220a013c0270066334a013c027002e18e431d802d0066374c6ff835710ea0c445e183cd19f2300491f8d431a4200ac6bd402d803a03941c480270a5a3882013c033005a009c00e8005088e039431c863b06ae04dc05540338a6e0072018c449000900b60028449003900ae0ec81b6804f007400286170c3a00ac0168cd30966009a016c4b5003a109400286390c6e18ec31e839f01ca111c1ab80a91992330c0fd82b70572004c3f283968057007400286370c7600ac66984a717c500ae00b8cbf000a1a0431b863b0cfa18f40138493125e32bc06293211c1232ac1008cb703b203dc22480e4804f18dc31d844912b50076002800b802e452a002c027003a005c31c8637005615bc00280f3001632fc6d48d8b189a08348d786ab005a47846ec402d802e18e431d863d19d601946b4802d006247fc0788d0e80170014015856f004e007400b86390d0219f431e803503220744793815b001631340198d99040e4704a474033802e313431e867d0d0218e40c88f2702b6006c0e891ff01e615bc33f863b0be643a40198065006203c42d440338d561acc8d786a5291e08c41028d86801703cc00e8038800b18f4002926f003a059468f8053005a18e40c881d1004e005c079800b017600e433e867f080218e431d80331b3237f4103879706fa0582019c5f31c06027435686b919ea33f2005c0171b9e32fc6768dc90f220272002c02b0ade009c00e80170c721a0431b863b0cfa03cc01a8dcf197e35a46c5803302ba00146ec81d104022b6c8f08e2f00160d943558551235e37240cf804d073602941af8dd3079a0a8201ac0f3003a00d401ccccf0be6336201ac02701e6007401a8d990be6368a01ac02b0c6e03cc01a80330ade007431c94910e0246bc35c86ab27ea0df48f08e19019a027443a8e02806b00746bb85f31b010016015856f004e007400b86390c36185c31b858301e601f48f080350be6333c6cc8d77189a0014a4840358c6e18e456d80f30c7a005c33f867d1ad24d84210822f0b2236fc1fb80350736374a015c01d002e18e431b86fb1bb238642fa80f2804f005c31c86810c6e19f431e80270df640640158d8103f2231c9b0402b802e18e4340867d0c7a058c0a740278056009c00e857f1c3238b42f680f28057009c00b8dd8804f03cc00b8027003a17bc6e74027803a03cc2f485f30afe386a00ec027003a14dc02b80810056334c01c8034805714dc00e80570102009c00b802b1ba635a46e48551006b18e431b863b0df62b74559836b115500ae00e80570102009c01a837d0c7218dc31d80b700ca1aac8d7808300561bec2b78443012e2b7455d8aab065a35cca488d94812f199c0e2402b8106015c1be8027010200d405b801d00ca1acc3d986390c7600ac2b7857f06d603cc2f48d831c0a15444b1859a8107015c1be8027010200d405b801d00ca1acc3d986a50d5646bc29b8d7b1bfe15440418097014617a41d78e22814718e431b8c93020e0ae484c8db6812f0df42b7857f0b3217a47114083804e14dc6bd801d0c7218dc6ce86fb0ade5242040c39900af04cc00e403f870a0e246694039996e1544664402b81020076051839f003a10f4051401d9c42007466c80a306fa00fc0138017073237646c08035016e019435586ad235e1ae4a488da3237a36f401c83af005638b42d08e0e8057005c6ec92ad110a0f348bb8cfc803b3364051837d007e009c00b867f0d0219f42b783991b56376401a80b700ca1ab43a8802b284e0dec707801d061a015c2d4846d06620f341e98cfd012e46f40fc40578c7618f4948402b81460df40138399006a33646c080171bb202dc03286b30d4a1ab435c8dab0ade015c01f867f0c36187c340867d0926020c1b1892f0b52033402480b3017e383c6d1830f040e05740b780bd00564aa40ba823103a245e2066cd81002e376431c86810c6e19f431e820119fa4d8406683cd22ed02ce00b8dd9016e02fc6d18207046202cc0e8946919f902fe31e8cc52725028e29b8cd90142388201fc537007e009c66c8e21014236ac1b58d810066005c6ec80b706fa019435887870d5a1ae433f86810cfa110c05180bf0b5211b4090805d099d02fe29883fb1c4e12546a440a38cfe1a0433e892f0b521b7c6c080171bb218e4340863b0cfa080467e81d922ee123c58d40a1882619fc340867d01ca04dc94781310926014449785a8807f14dc298802719b2388485981370bb2005c66c8dd91b0237d47138e2d016e00cc1048159081e05ca01ac0a1199200fc65b4027804e) (q (ReplayFast.packedGroup 6 0x14e42d7933b0e96025c18087030101025e285853926761d2c2d7802f0d92020c04b830503223fc204dc1850372142c0468045037606648f981a30d9249042d7808300ca025c3018305013605bc81741a385f60c040d18083248106ee04680450376070417d830105fe33c40de8ef4838302340228eff19e60c241828ef7037b020c2fa924283734c0404981b70a1242d4840808d09a20264022813f037600b4921802f020604ac01981bd05fe3c3c7858513285a11dc05f813b037203420dec0451e021fa40718ee083773c3417f8f04836f024c0234043808604aa023c099008d06c61be842a81cb0e4c07241af870203920d6c38d01c9069e25f80e4834b164c07241a189ce42f200bc4fb002d067e27f8016833b149400b419b8a46005a09cc139002d065e2828016832b140c00b418f88ba005a0c6c673002d0336066800280df0934037404180460102063c051018d047626e811c830f0b641d3403185a600c2061c4e1018501ee16e807a830b01b4920418382ee5014071417f8652039204ac179262a028c19187291bde025404281df03c105f695c93c50ab21dfc30892c8816f0f341d683b1002e497c05b406d8b620b6c87b823f0ba24fa490c92bd0882484a009c3c902fa008c384800305b608fc2d891cb00da004c2ef417d85b605f48e5406d80da4e2491e8647273105f61e4800300b2172411f91a500273bb417f870a8017004c005403f802600fa045c013011505a600981688127004c049400d80260032061c013018505ee00983ea80e7004c03940c180260302023c013008d05d60098ae482e7004c26d417180261b6a0b7c01316d505b6009923282d7004c2514165802609820b1c01317d50586009888882bb004c44f4159802620c20abc0131065054600988e0829f004c5c8414580262ef209fc01316b904f60098c12826f004c5c041358026305a099c013139104c600989fa825f004c4e8412780262d02092c0131679048e0098b888233004c5794117802630ca08ac0131759043e0098bb2820f004c5844105802622ca081c01316e503de0098afa81eb004c5d440f1802627b2076c013150d03560098a2a81a7004c59040cb80262b1a05ec01315e902ee0098a5e816b004c53b40a98026279a053c013157502460098a0880fb000c1698675016a329c166866b025e12ac08f87de80d7004c575405d80262cc459685bf166900e60098b730072490a026c457002d010e01792408057501404f94252351007e28580648027004c942802f118d004e009802303a5004e0e982b900261f743cf801f00ba05dc449802b009a1164319804300d62024037c2b1020901ae0e982b900261f743cf801f00ba05dc035404d83a6007c02e80130fba1e7c15c804d02ee156c191802b065244bc0724053849a0ac432d80b900a501ae39280ba809b1a5c0158043009a0b5c33a801f03a60ae402e817700261f743cf8893239630a2026c01f03a6017415c801302ee1f743cf88931852074c00f802b00861c24037804d0d262ed2026c01703a6004c3ee813f0056010c004801f009a2d345a484ed13a9013600f81d300ba167c009402b83a6013400987dd0f3e0ae400f802b097a05dc02e402b8056007c232404da5f200ae00f81c500261f743cf82b902ee224c9658177008601bc00f82b900261f749ec832d0f3e224c09190f301be25c200fc091003e141c02185b70ce601f200fc01f03a6004c3ee813f0e721f6c13e83cd002e05ec01580bd08a614f429f8693144a04b48898d1924aa13bc2888159041e0ba41dc8da50e8900ae0e9817b008600ac00489bd0d26007c0e980130fba1c9492b80db008600244c7402b83a6004c3ee87770056039400b80cb131900ae00f81d300261f743928043009a01ac92b86970d2600ac5ea406b8092013400f825f0519013600f825f03a6004c3f182b900860d1c02480ef0156096c035873e803f074c02680030092007c4c3809e803f01340e982b900261f743cf801f112605dca0240918056010a00fc01f009a074c02182dd0063501423d8030803f1984021804d003e5004923401f809a000c221850b0086012433081d3014e02a404885b7003e0fdc1e5841d280a2ce485c9246803f005c00180130fba1ddc0218323003e054423792ca8153013402180030092074c05482dd0b6e4f3c11a817700261f743cf82b927c1029e0018049008616dc2a780a6803f007c07685fc809b074c00987e30572010c2db8a5b009a496411f879527d5013616d80438d26010c597804303a6004c3ee879f0572153c0698003280a027c0bb94251baa326c1b5804c81a7074c02182b90046004c3ee893314b5010e0e980130fba1e7c15c854f112605dca02804281a313e400b40cd85620b6485a8f4a817f473400b40bd8c8a04f205dc8d9024502de38c8d88816b115c00193fd022a13740148eb3020602ba059c0dd119212ec97140ab8b6e142c03e40a985ba06047e040a589c6039426c80a5064e30644bb93331fa62e0a052c08d014a09147e98a78814b029426f8abc814b00ec27180e502322982051c17904d1028608b88b8800b0014092409d800a340a04bc00519ad021e0028b74810700143454081800a4fda03ec00521dd019600288ac80af00143444053800a18d2024c0490b6e0c7a024c1350a1a118c0248343225e) (ReplayFast.packedGroup 6 0x1852012c02f05b201b41278f36801f029c2fd8025011a0a9400c8027019603ec0074027856202d2012c06d00060ac426b8449005e00e4067401f8352501200bc4bb0119002667d8008802701b42fd4009833e4ad400b40018bf600042d7801e800317ec009800900020fa40179167003204ac0028179004a0914091832d02f900960958179003200140118267012205cc3a64023865a099c95c872b0efa009a009c2550cba4acc50082ed11aa0a8c0008109288100262fd80bb005e000416a824f000a3cdc08f94410d9a4722002c0091032008c095800522ce02d40358033017609140c540099032008c004802500262b6a012c033006a008c0048819006e0b6c836802523b208b201bc0331032008c0028042806b2064004800509862064019805900462064036808a806700240014025804600242e04023a0da00bc04680090006008c40c800508aa011490b88cf09a203ac0c484c301921c2c0318175006a0212011c009000a115434184870906008c012881f00ce188c2a38543198e27dc0c94025804603142438683000a013c2b28cc71aad008e24184870d0607d4004c0250012008c0618d6127de01549a5402386d6009440c8005016a008c08c817500121c3c03e806b22ce00dc07640239032016440c80250256038c05d8819242e0064191931500d5002e01983e8801320642fd4005815a001490b800b02a9001632e800908aa01d400280e901ce5014011808721b602e2002c65d001211541268003267a134c9a68679000a054a023c04d017e067c6e6819d184d010e01d82b7011500e600180f906c6066c20f808d003200e48bf839d1bde0f148ec815f07d100e638780d700060d8c1b584af083e03e40a38605197602641d58143282a35c4161916680030004099400fa20212ec370400180d60b4c04680450032000401881ab256601dc094800f008600e401785fa807304ac0c180391c2e05fc1f44043940206cc959812900620bb40468045003217ec017812b0306064401c8e170646010c166826901de04643948f3d0f7a1d6201cc7a50f4e1bcc396814b04d2024a007ca0103664acc09c82d3031a0064041826d0256060c0078adb0df6196c1b58b50801f14f435f805d014200e2000c00105a6063404185fa80030654032808d008a028c000809301121c3c05e817b001e02cc060400f832a066c06340018146065403282d3011a0064023812502ba0454001824f001e02f400081230f861efc094814b0dde1de48808695029e03d40cd9350808f028c04680450032014405782b70206011c68880811a1202a2040c08d008a03bc040868f1eb502be0ca80af018f063c95680d0815f0654032870f017a023402280cb0166029a028c19500ca0b4c04680190a1e066c08880af00061c3c127800f000202f44c387c3256a1efc3258051018e16e49ae81630bb205ac76740c78892032c81d80fb0f8204f205ec003018601f42dc40af811a011415b80a9827e03ec04c8ec2814702340228019016a42fc39586f302e20532030d13d00c20532023c0bf008d022607b8089026d02860bc910d01450186030810681371a540a840618112043a01ecf5d007a4d7c7a9403d835e51647ab4019807a03e400c80a7007a03e404680dd026500fe1819218807b0064016c0030141006606c906d011a00640168ec709ba210422d810d1eb20852016c0e1011a00f400c804500da026c04c802f0006038c0c881711dc10066070808d007a00bc04d812b01b241b400c84250892000c01f8061034e00cc01681751ab241643ae80e4805b00b401e4019807a036405480d920da142400181ed007a02bc07080d920da02340018018813700f403680d920da142402485af088e172a030d30101b604c201ec03d01b2000c16c80610a12036401e8003050e012441b8841020218ac141403d81c2059404d808c805b038404680d920da00f405e80af0033006401f80db034e00b2057c0e10bae175476d80ae805b0384035806d0a120c24858930101260264016852f0b86201c78c83b1009902f622480a98282222a00cc0d9007a038400c92d6807b000c16c84490282222c030401981c201b40978159005e04ac035808d008a03648368179007a03c416987a1026200cc8848243048a02a432d81ab05da006204dc6950206036c06a409780da1bea01ac03501e50216046803b010a455c73f853720e604842988f5d2872342400180c6810b00ec83780711cfe06b483984d126be460c3a58e7f01fa41dc8358533010a11dc242808d01a23d7427481131faa50a47ce408589ca0e2c8964057a0d239e408d83fb1f31010e980802f025600cc0b6402d80ae040c0c29301010a026404b90b5005a05fc021402da16a420404681850126020434793011e3a3c54016902d0e96490c0008e41005e044ca16810d1d99025e042808d030a02640498057027e040c040853724821a3ca0981a71e4102160c281b680af061402b8093248200bc0429413008d02162e0804680af040c040850b011a0114042853909a20bdc07792410d1e16bc6938f5b060a015a042c447248102060c280812482109405e92d7005e111c2248441020604ac9808093013205fc9ff876b0dea05340a480d905ee04a40b0906d017e04fc0968513024e4aa47874081830a06e40468045017a026c04292410a16))) (q (ReplayFast.packedGroup 5 0x12d4706801901f22abc3cb86a701fe065404e8a36801b0034003871a801b000402f800b0006001434a801901f20294055800f00f2064400681a515bd003e000805f0012002c0028695000602940468e0d05660a9413682d3039a4adc564400d800a001c0778f428013000407c800110ee00048968655000a001c00c803b01de00f2001c00101f2001c004800306ae00bc00640038002003c1598005000e03bc00180191202294c0088a4901f60444796400f800a001c07780190076003c7a98011801200140038fec801f0004001887726bd0026000800f001a16bc00180050a1601c40048083007e21dc24f400f81f20002006c0f3000a0ea2005c00100be138c00086790cee061c0388009800e03bc003802d0dc5001e0708000800b023c00040039c1a000600c800300262314079806b007600bc07180bb22ce00bc0958001012a002c98a40038002001400182d9011a0124061812b000e501404f82b1006205dc006801f251205d429d85fb0056462c16280090342417c03580d9008a000402480050aaa1e9426e86f300ae018405b8130801b01b400382b10002023402280030186003422c800f012e17640b19078801f50142a48052801b001c0008031013e000c024806f001201fc082800d02ad001e00980070006000400780c3025605d40359167023214ec2e280ed002202d2004c197009a0022007c0010006001c007811900da026c08e80010006012400d802103021a6403d830903ee06fc0b3400f8006137428480c3009200142fb870f01320474014800f1ac616e4a09813b008e0da4674400f89ba0124315818d100e06848ec9222800f000428480030092213c03280130179000646285fb002e00bc2fd806d000e038c095800f000203b405380bb003204cc76c801509ae007200bc00f014e001c2fd806d096a00bc00c8133002b02ec00080ed048e04ac071802304ce0fa439592e10de644f40cd400f800e17ec03680a7019600bc00c80e3002e113c05d813308e21cf43bf82450e5a01041344007801e17ec03680070006135c224802f05b23cdc129824d0072042ca0540078bf6003c012802f02560b6403680a7000e023479b862d0486020c1f4832d00d609f4039853d019612ec98d400780d202d400782d90bf6501400380b90105001e2fd806d005e5014944847b239e027c895806b001e5094003805b02b6000c22486cd019a00ac16f8183014e04ac1af801501a6051409a81b5065a40c200ac06b0bf600bc0958019089e165c22785fb005e04ac035853d00061124007806d06be4ad408b940f02d2043c81890330c9240d41978325080a06c43b880150496) (q (ReplayFast.packedGroup 2 0xc0038e0d00162a7c53393331541002e2788008800b0004001808d0016037c1e6800d01e600bc02f84b5000e383407c83570f2e012c3bf872d00da00040048005000e03bc00680f3005e0acc1528003032202c479f400b800e2adc000800700120034079802f15662af41598a69079a023402f800b0006) (ReplayFast.packedGroup 0 0x800500120034079808d0566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37079 : (runProg 6 (evenMask 217) (s37079,get4 s37079 0) p37079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h112 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s37079 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4008 u76 76),Z7569,(R u1 Z4 1)⟩,⟨Z1128,(R Z5015 u78 78),Z1128,Z1128⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R (R Z2926 u116 116) u128 128),Z6620,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4284,(R Z7796 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1347,(R (R Z5110 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2173,(R (R Z5834 u117 117) u127 127),Z2173,Z2173⟩,⟨(R u126 Z3206 126),Z6852,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z515,(R (R (R Z4752 u20 20) u76 76) u84 84),Z515,Z515⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5224,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2347,Z6102,Z2347,Z2347⟩,⟨Z3500,Z6993,Z3500,Z3500⟩⟩,⟨⟨Z895,(R Z4865 u76 76),Z895,Z895⟩,⟨Z1830,Z5462,Z1830,Z1830⟩,⟨(R u99 Z2659 99),(R Z6394 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4076 u78 78),Z7608,(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),(R (R Z5051 u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5742 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2954 121),(R Z6694 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4367 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1392,(R (R Z5139 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u99 Z2220 99),(R Z5868 u127 127),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨Z561,(R Z4775 u76 76),Z561,Z561⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2427,Z6154,Z2427,Z2427⟩,⟨Z3550,Z7031,Z3550,Z3550⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4897 u76 76) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1851 99),Z5501,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2735,Z6440,Z2735,Z2735⟩,⟨Z3778,Z7259,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4148 u20 20) u84 84),Z7663,(R u65 Z62 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u112 Z2064 112),Z5765,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3019 57),Z6728,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4556,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5160 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,⟨Z3380,Z6906,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u78 78),(R Z4803 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1746,Z5338,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6216,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7091,Z3596,Z3596⟩⟩,⟨⟨Z1051,(R (R (R Z4915 u20 20) u78 78) u84 84),Z1051,Z1051⟩,⟨Z1899,Z5563,Z1899,Z1899⟩,⟨Z2828,Z6492,Z2828,Z2828⟩,⟨Z3809,Z7309,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4197,Z7743,(R Z162 u20 20)⟩,⟨Z1302,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z5803 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4724,Z459,Z459⟩,⟨Z1566,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2282,Z6032,Z2282,Z2282⟩,⟨Z3439,Z6949,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z823 1),(R Z4846 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5395,Z1764,Z1764⟩,⟨Z2596,(R Z6288 u116 116),Z2596,Z2596⟩,⟨Z3663,Z7146,Z3663,Z3663⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z4951 u78 78) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1956,(R Z5662 u127 127),Z1956,Z1956⟩,⟨(R (R Z2877 u117 117) u127 127),Z6552,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3861,(R Z7393 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4020 u76 76),Z7588,(R u1 Z10 1)⟩,⟨(R u7 Z1137 7),(R Z5019 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5705,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6656,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,Z4308,(R Z7810 u116 116),Z267⟩,⟨Z1369,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1369,Z1369⟩,⟨Z2183,Z5854,Z2183,Z2183⟩,⟨(R (R u126 Z3210 126) u128 128),Z6859,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z535,(R (R (R Z4757 u20 20) u76 76) u84 84),Z535,Z535⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5233,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6116,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3506,Z7000,Z3506,Z3506⟩⟩,⟨⟨Z908,(R (R Z4872 u76 76) u117 117),Z908,Z908⟩,⟨Z1834,Z5471,Z1834,Z1834⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,⟨Z3732,Z7221,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4087 u78 78),(R Z7628 u116 116),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R (R Z5055 u78 78) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,(R Z5747 u117 117),Z2042,Z2042⟩,⟨(R u121 Z2958 121),(R Z6704 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4388,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1398,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1398,Z1398⟩,⟨(R u99 Z2226 99),(R Z5872 u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3337,Z6891,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4781 u76 76),Z599,Z599⟩,⟨Z1724,Z5305,Z1724,Z1724⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6162 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3568,Z7043,Z3568,Z3568⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4901 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1862,Z5506,Z1862,Z1862⟩,⟨(R (R Z2743 u54 54) u61 61),Z6450,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4172 u20 20) u84 84),(R Z7683 u116 116),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R (R Z5073 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2073 112),Z5777,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3030 57),Z6738,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4592,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1495,Z1495⟩,⟨Z2262,Z5998,Z2262,Z2262⟩,⟨Z3386,Z6912,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4808 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1752,Z5364,Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z6226 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z4919 u20 20) u78 78) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z5578,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,Z6502,Z2839,Z2839⟩,⟨Z3825,(R Z7330 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4224,Z7755,(R Z166 u20 20)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5092 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z6813,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z486,(R (R Z4739 u76 76) u78 78),Z486,Z486⟩,⟨(R Z1578 u32 32),(R (R (R Z5187 u20 20) u84 84) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3447,Z6961,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R Z4850 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1797 99),(R Z5411 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2610 u116 116),Z6358,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3677,(R Z7150 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z1108,(R (R Z4965 u78 78) u127 127),Z1108,Z1108⟩,⟨Z1961,(R Z5671 u127 127),Z1961,Z1961⟩,⟨Z2885,Z6568,Z2885,Z2885⟩,⟨Z3866,(R Z7510 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4048 u76 76) u127 127),Z7593,(R u1 Z16 1)⟩,⟨(R u7 Z1145 7),(R Z5027 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z6668 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4331,(R Z7838 u116 116),Z292⟩,⟨Z1375,(R (R Z5130 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2188,(R (R Z5859 u117 117) u127 127),Z2188,Z2188⟩,⟨Z3231,(R Z6872 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5256,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2412,Z6128,Z2412,Z2412⟩,⟨Z3522,Z7011,Z3522,Z3522⟩⟩,⟨⟨(R Z912 u84 84),(R Z4880 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1838,Z5479,Z1838,Z1838⟩,⟨Z2677,Z6412,Z2677,Z2677⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4113 u78 78),Z7644,(R u1 Z37 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5059 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2054 u48 48),(R Z5751 u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2962 121),Z6713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4412,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1421 96),(R (R Z5149 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u99 Z2235 99),Z5960,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨Z620,(R Z4793 u76 76),Z620,Z620⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6172,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R Z4905 u20 20) u78 78) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1879,Z5534,Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6464,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3795,Z7278,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4179 u20 20) u84 84),Z7708,(R u65 Z70 65)⟩,⟨(R u121 Z1270 121),(R (R Z5078 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5783 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6746 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4640,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R (R Z5169 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6012,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3415,Z6918,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4822 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨Z2576,Z6248,Z2576,Z2576⟩,⟨Z3633,Z7128,Z3633,Z3633⟩⟩,⟨⟨Z1076,(R Z4935 u78 78),Z1076,Z1076⟩,⟨Z1928,(R (R Z5583 u117 117) u127 127),Z1928,Z1928⟩,⟨Z2850,Z6516,Z2850,Z2850⟩,⟨Z3837,Z7358,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4252 u127 127),Z7762,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1328,(R (R Z5097 u20 20) u84 84),Z1328,Z1328⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5815 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6821,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4743 u76 76) u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 Z1584 96),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2332,Z6064,Z2332,Z2332⟩,⟨Z3455,Z6978,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4855 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1808 99),(R Z5416 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2620,Z6368,Z2620,Z2620⟩,⟨Z3691,(R Z7168 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z1118,(R Z4993 u78 78),Z1118,Z1118⟩,⟨Z1966,(R Z5679 u127 127),Z1966,Z1966⟩,⟨(R u64 Z2896 64),Z6588,(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨(R (R Z3975 u76 76) u78 78),Z7522,(R (R Z3975 u76 76) u78 78),(R (R Z3975 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u78 78),Z7599,(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R Z5045 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5724 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2950 121),(R Z6682 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4356 u117 117),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1388,(R (R Z5135 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2212,(R Z5864 u117 117),Z2212,Z2212⟩,⟨Z3318,(R Z6881 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z554,(R (R (R Z4766 u20 20) u76 76) u84 84),Z554,Z554⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5267 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2420,Z6136,Z2420,Z2420⟩,⟨Z3545,Z7023,Z3545,Z3545⟩⟩,⟨⟨(R Z916 u84 84),(R Z4892 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 Z1845 99),(R Z5495 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2689 u20 20),Z6430,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3756,Z7251,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4128 u20 20) u84 84),(R Z7650 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5064 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u112 Z2058 112),(R Z5757 u117 117),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6720,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4504,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,(R (R Z5154 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2245,Z5976,Z2245,Z2245⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨Z644,(R Z4797 u76 76),Z644,Z644⟩,⟨Z1740,(R Z5323 u117 117),Z1740,Z1740⟩,⟨(R (R u112 Z2501 112) u128 128),Z6192,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3591,Z7083,Z3591,Z3591⟩⟩,⟨⟨Z1044,(R (R (R Z4910 u20 20) u78 78) u84 84),Z1044,Z1044⟩,⟨Z1894,Z5548,Z1894,Z1894⟩,⟨(R Z2821 u117 117),Z6480,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3803,(R Z7288 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7735,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5083 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z5787 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6760,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4700,Z440,Z440⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u112 Z2274 112),(R Z6022 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3427,Z6922,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4839 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5380,Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),Z6272,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,Z7133,Z3653,Z3653⟩⟩,⟨⟨Z1088,(R Z4947 u78 78),Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z5654,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6526 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3854,Z7373,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R Z7768 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1339,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1339,Z1339⟩,⟨Z2166,Z5829,Z2166,Z2166⟩,⟨(R u126 Z3198 126),Z6842,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z500,(R (R Z4748 u76 76) u78 78),Z500,Z500⟩,⟨(R u96 Z1634 96),Z5214,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨Z3489,Z6987,Z3489,Z3489⟩⟩,⟨⟨Z882,(R Z4859 u76 76),Z882,Z882⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5430 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6384,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3710,Z7184,Z3710,Z3710⟩⟩,⟨⟨Z1124,(R Z5009 u78 78),Z1124,Z1124⟩,⟨Z1972,Z5695,Z1972,Z1972⟩,⟨Z2908,Z6600,Z2908,Z2908⟩,⟨(R Z3988 u76 76),(R Z7544 u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4011 u76 76),Z7572,(R u1 Z5 1)⟩,⟨Z1129,(R Z5016 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5701 u127 127),Z1977,Z1977⟩,⟨(R Z2928 u128 128),(R Z6622 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4292,Z7803,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1349,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1349,Z1349⟩,⟨Z2175,Z5835,Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R Z6854 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z517,(R (R (R Z4753 u20 20) u76 76) u84 84),Z517,Z517⟩,⟨(R u96 Z1643 96),Z5227,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6104,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3501,Z6995,Z3501,Z3501⟩⟩,⟨⟨Z897,(R Z4866 u76 76),Z897,Z897⟩,⟨Z1831,(R Z5463 u127 127),Z1831,Z1831⟩,⟨(R Z2661 u116 116),Z6398,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3718,Z7211,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u78 78),(R Z7610 u116 116),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),(R (R Z5052 u78 78) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5744,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6698,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4368 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1393,(R (R Z5140 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2222,(R Z5869 u117 117),Z2222,Z2222⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨Z562,(R Z4776 u76 76),Z562,Z562⟩,⟨Z1712,(R Z5284 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z6156,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3563,(R Z7032 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z943,(R (R Z4898 u76 76) u117 117),Z943,Z943⟩,⟨(R u99 Z1853 99),(R Z5502 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2738,(R Z6442 u116 116),Z2738,Z2738⟩,⟨Z3780,Z7261,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u20 20) u84 84),(R Z7665 u116 116),(R u65 Z63 65)⟩,⟨Z1235,(R (R Z5070 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u112 Z2067 112),Z5766,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3020 57),(R Z6729 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4576 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1484,Z1484⟩,⟨Z2256,Z5990,Z2256,Z2256⟩,⟨Z3382,Z6907,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u79 79),(R Z4804 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1749,(R Z5339 u127 127),Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6218,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,(R Z7093 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z1054,(R (R (R Z4916 u20 20) u78 78) u84 84),Z1054,Z1054⟩,⟨Z1902,(R Z5565 u127 127),Z1902,Z1902⟩,⟨Z2830,Z6494,Z2830,Z2830⟩,⟨Z3822,Z7320,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z163,Z4200,Z7744,Z163⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5088 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5805,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),(R Z6804 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z462,(R Z4728 u127 127),Z462,Z462⟩,⟨Z1569,(R (R Z5184 u20 20) u84 84),Z1569,Z1569⟩,⟨(R u112 Z2285 112),Z6036,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3441,Z6953,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R Z4847 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1793 99),(R Z5396 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2605,Z6292,Z2605,Z2605⟩,⟨Z3670,Z7147,Z3670,Z3670⟩⟩,⟨⟨Z1103,(R Z4961 u78 78),Z1103,Z1103⟩,⟨Z1957,Z5663,Z1957,Z1957⟩,⟨Z2878,Z6556,Z2878,Z2878⟩,⟨Z3862,Z7491,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4036 u76 76) u117 117),Z7589,(R u1 Z12 1)⟩,⟨(R u7 Z1139 7),(R (R Z5020 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5706 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6660,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,Z4313,(R Z7813 u116 116),Z268⟩,⟨Z1370,(R (R Z5127 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2185,Z5855,Z2185,Z2185⟩,⟨(R u64 Z3219 64),(R Z6861 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5234 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6118,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩,⟨⟨Z909,(R Z4873 u76 76),Z909,Z909⟩,⟨Z1835,(R Z5472 u127 127),Z1835,Z1835⟩,⟨Z2671,Z6406,Z2671,Z2671⟩,⟨Z3733,Z7223,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4088 u78 78),Z7639,(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1175 71),(R (R Z5056 u78 78) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2051 u48 48),(R Z5748 u117 117),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4392,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1404,(R (R Z5146 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u99 Z2230 99),Z5954,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z606,(R Z4782 u76 76),Z606,Z606⟩,⟨Z1726,(R Z5306 u127 127),Z1726,Z1726⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6164 u116 116),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3569,Z7044,Z3569,Z3569⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4902 u76 76) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1870 u116 116),(R Z5507 u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6452,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3786,Z7267,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4173 u20 20) u84 84) u117 117),Z7688,(R u65 Z67 65)⟩,⟨(R u57 Z1254 57),(R (R Z5074 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2079 u72 72),(R Z5778 u127 127),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z3031 57),Z6739,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4608 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,(R (R Z5166 u20 20) u84 84),Z1496,Z1496⟩,⟨(R Z2264 u48 48),Z6000,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3388,Z6913,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4810 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,Z5371,Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7108,Z3611,Z3611⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1923 u117 117),Z5579,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2843,Z6504,Z2843,Z2843⟩,⟨Z3830,Z7333,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4236,(R Z7757 u116 116),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1316,(R (R Z5093 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2138,(R Z5811 u117 117),Z2138,Z2138⟩,⟨(R (R Z3118 u116 116) u128 128),Z6814,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4740 u76 76) u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1579,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1579,Z1579⟩,⟨(R (R Z2316 u46 46) u61 61),Z6056,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z6972,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z849 65),(R Z4851 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1799 99),(R Z5413 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z3679,Z7158,Z3679,Z3679⟩⟩,⟨⟨Z1109,(R Z4976 u78 78),Z1109,Z1109⟩,⟨Z1962,(R Z5676 u117 117),Z1962,Z1962⟩,⟨(R u64 Z2887 64),Z6572,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z3868,Z7516,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7594,(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),(R (R Z5028 u78 78) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5715,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4332,(R Z7842 u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨Z1381,(R (R Z5132 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6874,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z548,(R (R (R Z4763 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5257 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6130,Z2413,Z2413⟩,⟨Z3524,Z7012,Z3524,Z3524⟩⟩,⟨⟨(R Z913 u84 84),(R Z4881 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u35 35),(R Z5480 u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,⟨Z3739,Z7229,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u78 78),Z7646,(R u1 Z38 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5061 u20 20) u84 84),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2055 u48 48),(R Z5752 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2963 121),Z6714,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4416,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1427 96),(R (R Z5151 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2238,Z5964,Z2238,Z2238⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩,⟨⟨Z621,(R Z4794 u76 76),Z621,Z621⟩,⟨Z1735,(R Z5311 u127 127),Z1735,Z1735⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6180,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3581,Z7055,Z3581,Z3581⟩⟩,⟨⟨Z1023,(R (R (R Z4906 u20 20) u78 78) u84 84),Z1023,Z1023⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6472,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3799,Z7279,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4180 u20 20) u84 84),(R Z7710 u116 116),(R u65 Z71 65)⟩,⟨(R u121 Z1271 121),(R (R Z5079 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5784 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6748,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5170 u20 20) u84 84),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2270,Z6014,Z2270,Z2270⟩,⟨Z3422,Z6919,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4823 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5377,Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z6252,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,Z7129,Z3635,Z3635⟩⟩,⟨⟨Z1077,(R (R Z4936 u78 78) u127 127),Z1077,Z1077⟩,⟨Z1931,Z5584,Z1931,Z1931⟩,⟨Z2851,Z6518,Z2851,Z2851⟩,⟨Z3839,Z7359,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4256,(R Z7764 u116 116),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1331,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5816 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6827 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4745 u76 76) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1590,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1590,Z1590⟩,⟨Z2334,Z6068,Z2334,Z2334⟩,⟨Z3456,(R Z6980 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z856 65),(R Z4856 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5417 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2634 u35 35),Z6370,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3696,(R Z7170 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z1119,(R Z5000 u78 78),Z1119,Z1119⟩,⟨Z1968,Z5685,Z1968,Z1968⟩,⟨Z2897,Z6592,Z2897,Z2897⟩,⟨(R (R Z3976 u76 76) u78 78),(R Z7529 u116 116),(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4063 u78 78),(R Z7603 u116 116),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R (R Z5046 u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z5730,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6686,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4359,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1389,(R (R Z5136 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2213 u35 35),(R (R Z5865 u117 117) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z555,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z555,Z555⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5268,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2423 u48 48),Z6138,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3546,Z7026,Z3546,Z3546⟩⟩,⟨⟨Z917,(R (R Z4893 u76 76) u127 127),Z917,Z917⟩,⟨(R u99 Z1846 99),Z5497,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2690 u20 20),Z6432,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3763,Z7253,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4132 u20 20) u84 84),Z7654,(R u1 Z42 1)⟩,⟨(R u96 Z1210 96),(R (R Z5065 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2059,Z5758,Z2059,Z2059⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6723,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4524,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R (R Z5155 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2246,Z5980,Z2246,Z2246⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4798 u76 76) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1741,Z5324,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6196,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩,⟨⟨Z1046,(R (R (R Z4911 u20 20) u78 78) u84 84),Z1046,Z1046⟩,⟨Z1895,(R Z5550 u127 127),Z1895,Z1895⟩,⟨Z2825,Z6484,Z2825,Z2825⟩,⟨Z3805,Z7289,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7737,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z5788 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6762 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R Z4712 u117 117),Z452,Z452⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5180 u20 20) u84 84),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2276,(R Z6024 u116 116),Z2276,Z2276⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩,⟨⟨Z811,(R Z4840 u76 76),Z811,Z811⟩,⟨Z1761,(R Z5381 u127 127),Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),Z6276,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3656,Z7134,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z4948 u78 78) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,(R Z5659 u117 117),Z1951,Z1951⟩,⟨(R (R Z2873 u117 117) u127 127),Z6532,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3858,(R Z7375 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R Z7774 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1340,(R (R Z5103 u20 20) u84 84),Z1340,Z1340⟩,⟨Z2167,Z5830,Z2167,Z2167⟩,⟨(R u126 Z3199 126),Z6843,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z503,(R (R Z4749 u76 76) u78 78),Z503,Z503⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5220,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3491,Z6988,Z3491,Z3491⟩⟩,⟨⟨Z884,(R Z4862 u76 76),Z884,Z884⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5452,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6386,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3712,Z7185,Z3712,Z3712⟩⟩,⟨⟨Z1125,(R Z5010 u78 78),Z1125,Z1125⟩,⟨Z1973,Z5696,Z1973,Z1973⟩,⟨Z2914,Z6608,Z2914,Z2914⟩,⟨(R Z3992 u76 76),(R Z7559 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4012 u76 76),(R Z7576 u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),(R (R Z5017 u78 78) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5703 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6626,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z247,Z4296,(R Z7806 u116 116),Z247⟩,⟨Z1358,(R (R Z5112 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2177,(R Z5836 u127 127),Z2177,Z2177⟩,⟨(R u126 Z3208 126),Z6857,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z518,(R (R (R Z4754 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5231 u117 117),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u126 Z2380 126),Z6108,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6996,Z3503,Z3503⟩⟩,⟨⟨Z899,(R (R Z4867 u76 76) u127 127),Z899,Z899⟩,⟨Z1832,Z5464,Z1832,Z1832⟩,⟨Z2667,Z6400,Z2667,Z2667⟩,⟨Z3719,Z7215,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4083 u78 78),Z7623,(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5053 u78 78) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6700,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4380,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1394,(R (R Z5142 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u99 Z2223 99),(R (R Z5870 u117 117) u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨Z566,(R Z4778 u76 76),Z566,Z566⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨(R u112 Z2429 112),Z6158,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,Z7037,Z3564,Z3564⟩⟩,⟨⟨Z958,(R (R Z4899 u76 76) u117 117),Z958,Z958⟩,⟨Z1857,(R Z5503 u117 117),Z1857,Z1857⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6444 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3782,Z7262,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4168 u20 20) u84 84),Z7677,(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),(R (R Z5071 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,Z5774,Z2068,Z2068⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4580,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,(R (R Z5162 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2257,Z5992,Z2257,Z2257⟩,⟨Z3384,Z6909,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4805 u76 76),Z657,Z657⟩,⟨Z1750,Z5361,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6220,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z7097,Z3608,Z3608⟩⟩,⟨⟨Z1060,(R (R (R (R Z4917 u20 20) u78 78) u84 84) u117 117),Z1060,Z1060⟩,⟨Z1919,Z5575,Z1919,Z1919⟩,⟨Z2836,Z6496,Z2836,Z2836⟩,⟨Z3823,Z7322,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4216,(R Z7746 u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5090 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5806 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3090 64),Z6808,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z464,(R Z4732 u127 127),Z464,Z464⟩,⟨(R Z1574 u32 32),(R (R Z5185 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2292 u76 76),Z6040,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4848 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1794 99),Z5406,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2607 u116 116),Z6352,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3671,Z7148,Z3671,Z3671⟩⟩,⟨⟨Z1105,(R Z4963 u78 78),Z1105,Z1105⟩,⟨Z1959,(R Z5668 u117 117),Z1959,Z1959⟩,⟨(R u64 Z2883 64),Z6560,(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z3863,Z7506,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4040 u76 76),Z7591,(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R Z5021 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5707 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6664,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,Z4316,(R Z7815 u116 116),Z269⟩,⟨Z1372,(R (R Z5128 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2186,(R Z5856 u127 127),Z2186,Z2186⟩,⟨(R u64 Z3220 64),Z6862,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z4759 u20 20) u76 76) u84 84),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6124,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z7004,Z3519,Z3519⟩⟩,⟨⟨Z910,(R Z4874 u76 76),Z910,Z910⟩,⟨Z1836,Z5473,Z1836,Z1836⟩,⟨Z2672,Z6408,Z2672,Z2672⟩,⟨Z3735,(R Z7225 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u78 78) u117 117),(R Z7641 u116 116),Z35⟩,⟨Z1177,(R (R Z5057 u20 20) u84 84),Z1177,Z1177⟩,⟨(R Z2052 u48 48),(R (R Z5749 u117 117) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2960 121),(R Z6710 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4404,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1410,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1410,Z1410⟩,⟨(R u99 Z2232 99),Z5956,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R Z4783 u76 76) u127 127),Z609,Z609⟩,⟨Z1729,(R Z5308 u117 117),Z1729,Z1729⟩,⟨(R u112 Z2485 112),Z6166,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3570,Z7045,Z3570,Z3570⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4903 u76 76) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,(R Z5508 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6456,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3787,Z7268,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7695 u116 116),(R u65 Z68 65)⟩,⟨(R u121 Z1265 121),(R (R Z5076 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z5780,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6740,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4620 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,(R (R Z5167 u20 20) u84 84),Z1497,Z1497⟩,⟨(R Z2267 u48 48),Z6008,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3390,Z6914,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4811 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1754,(R Z5372 u127 127),Z1754,Z1754⟩,⟨(R Z2556 u117 117),Z6240,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4923 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,(R Z5580 u127 127),Z1924,Z1924⟩,⟨Z2848,Z6512,Z2848,Z2848⟩,⟨Z3833,Z7334,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4240 u117 117),Z7759,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1317,(R (R Z5094 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2151,(R (R Z5813 u117 117) u127 127),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6816 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4741 u76 76) u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 Z1580 96),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6058,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,Z6973,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1803 99),(R (R Z5414 u117 117) u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2612 u116 116),Z6362,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3689,(R Z7165 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z1114,(R Z4977 u78 78),Z1114,Z1114⟩,⟨Z1963,Z5677,Z1963,Z1963⟩,⟨Z2888,Z6580,Z2888,Z2888⟩,⟨Z3875,Z7518,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4056 u78 78),(R Z7595 u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R Z5033 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z5716 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6676,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4336,(R Z7844 u116 116),(R (R Z295 u72 72) u78 78)⟩,⟨Z1384,(R (R Z5133 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2196,(R Z5861 u127 127),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6876 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z549,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z549,Z549⟩,⟨(R u65 Z1694 65),Z5260,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2415,Z6132,Z2415,Z2415⟩,⟨Z3531,Z7013,Z3531,Z3531⟩⟩,⟨⟨(R Z914 u84 84),(R Z4889 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u35 35),(R Z5484 u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2680,Z6418,Z2680,Z2680⟩,⟨Z3754,Z7232,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4120 u78 78) u127 127),Z7647,(R u1 Z39 1)⟩,⟨(R Z1205 u20 20),(R (R Z5062 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2056 u48 48),Z5753,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2964 121),Z6717,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4420 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1433 96),(R (R Z5152 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨Z623,(R (R Z4795 u76 76) u117 117),Z623,Z623⟩,⟨Z1736,(R Z5312 u127 127),Z1736,Z1736⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6184,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3585,Z7058,Z3585,Z3585⟩⟩,⟨⟨Z1032,(R (R (R Z4907 u20 20) u78 78) u84 84),Z1032,Z1032⟩,⟨Z1888,(R Z5541 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6476,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3800,Z7283,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4183 u20 20) u84 84),(R Z7725 u116 116),Z87⟩,⟨(R u121 Z1274 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z6754,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4645 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1533 126),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2271,Z6016,Z2271,Z2271⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4825 u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5378 u117 117),Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),Z6256,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3637,Z7131,Z3637,Z3637⟩⟩,⟨⟨Z1079,(R Z4941 u78 78),Z1079,Z1079⟩,⟨Z1937,(R Z5585 u127 127),Z1937,Z1937⟩,⟨Z2857,Z6520,Z2857,Z2857⟩,⟨Z3840,(R Z7360 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4268,Z7765,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1336,(R (R Z5099 u20 20) u84 84),Z1336,Z1336⟩,⟨(R (R Z2162 u46 46) u58 58),Z5826,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6837 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4746 u76 76) u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5206,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3458,Z6982,Z3458,Z3458⟩⟩,⟨⟨Z859,(R Z4857 u76 76),Z859,Z859⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5423,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2635,Z6380,Z2635,Z2635⟩,⟨Z3707,Z7176,Z3707,Z3707⟩⟩,⟨⟨Z1121,(R (R Z5001 u78 78) u127 127),Z1121,Z1121⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R u64 Z2898 64),(R Z6594 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7530,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u78 78),Z7604,(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R (R Z5047 u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5739 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4363,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1390,Z1390⟩,⟨(R Z2215 u35 35),Z5866,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨Z556,(R Z4772 u76 76),Z556,Z556⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5275,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2425 u48 48),Z6148,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3547,Z7028,Z3547,Z3547⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4894 u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1848 99),(R Z5498 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2691 u20 20),Z6434,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3775,(R Z7255 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4136 u20 20) u84 84),(R Z7658 u116 116),(R u1 Z44 1)⟩,⟨(R u96 Z1217 96),(R (R Z5067 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 Z2061 112),Z5759,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6725,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,Z5984,Z2250,Z2250⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4801 u76 76),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1743,Z5325,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7086,Z3594,Z3594⟩⟩,⟨⟨Z1049,(R (R (R Z4912 u20 20) u78 78) u84 84),Z1049,Z1049⟩,⟨Z1897,Z5557,Z1897,Z1897⟩,⟨Z2826,(R Z6486 u116 116),Z2826,Z2826⟩,⟨Z3806,(R Z7292 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4192,Z7740,Z141⟩,⟨(R u121 Z1280 121),(R (R Z5085 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z5790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z6777 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z453,(R Z4716 u117 117),Z453,Z453⟩,⟨(R u126 Z1544 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 Z2279 112),Z6028,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R Z4841 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5388,Z1762,Z1762⟩,⟨Z2592,Z6280,Z2592,Z2592⟩,⟨Z3658,(R Z7135 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z4949 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1953,Z5660,Z1953,Z1953⟩,⟨(R Z2874 u117 117),Z6536,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3859,(R Z7386 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4279,(R Z7785 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R (R Z5105 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2169,(R Z5831 u127 127),Z2169,Z2169⟩,⟨(R u126 Z3204 126),Z6844,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,(R (R (R Z4750 u76 76) u78 78) u127 127),Z512,Z512⟩,⟨(R u96 Z1637 96),(R Z5221 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2345,(R Z6094 u116 116),Z2345,Z2345⟩,⟨Z3495,(R Z6990 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z885 u20 20),(R Z4863 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,(R Z5453 u127 127),Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6388,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3713,(R Z7186 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z1126,(R (R Z5011 u78 78) u127 127),Z1126,Z1126⟩,⟨Z1974,(R Z5697 u127 127),Z1974,Z1974⟩,⟨Z2920,Z6610,Z2920,Z2920⟩,⟨(R Z3996 u76 76),(R Z7562 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u76 76),Z7578,(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z5018 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6628,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z259,Z4304,Z7808,Z259⟩,⟨Z1364,(R (R Z5113 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2180,(R Z5853 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3209 126),Z6858,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z519,(R (R (R Z4756 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5232,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u126 Z2382 126),Z6114,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z6999 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z907,(R Z4870 u76 76),Z907,Z907⟩,⟨Z1833,Z5470,Z1833,Z1833⟩,⟨Z2668,Z6402,Z2668,Z2668⟩,⟨Z3729,Z7217,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u78 78),(R Z7625 u116 116),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),(R Z5054 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,(R Z5746 u127 127),Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z6702 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4384,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1397,(R (R Z5143 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u99 Z2224 99),(R (R Z5871 u117 117) u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨(R Z569 u16 16),(R Z4779 u76 76),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1723,(R Z5302 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6160,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3566,Z7041,Z3566,Z3566⟩⟩,⟨⟨Z961,(R (R (R Z4900 u76 76) u117 117) u127 127),Z961,Z961⟩,⟨Z1859,(R (R Z5505 u117 117) u127 127),Z1859,Z1859⟩,⟨(R (R Z2741 u54 54) u61 61),Z6448,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3783,Z7264,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4171 u20 20) u84 84),(R Z7680 u116 116),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2070 112),Z5776,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3022 57),Z6736,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4588 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R (R Z5163 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2258,Z5996,Z2258,Z2258⟩,⟨Z3385,Z6911,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4807 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1751,(R Z5362 u127 127),Z1751,Z1751⟩,⟨(R u121 Z2542 121),Z6224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7103,Z3609,Z3609⟩⟩,⟨⟨Z1070,(R (R (R Z4918 u20 20) u78 78) u84 84),Z1070,Z1070⟩,⟨(R Z1920 u117 117),(R Z5577 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,Z6500,Z2837,Z2837⟩,⟨Z3824,Z7329,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4220,Z7754,(R Z165 u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5091 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2131,(R Z5807 u117 117),Z2131,Z2131⟩,⟨Z3091,Z6810,Z3091,Z3091⟩⟩,⟨⟨Z476,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),Z476,Z476⟩,⟨(R Z1577 u32 32),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3446,(R Z6957 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R Z4849 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1796 99),(R Z5407 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3675,Z7149,Z3675,Z3675⟩⟩,⟨⟨Z1106,(R Z4964 u78 78),Z1106,Z1106⟩,⟨Z1960,Z5670,Z1960,Z1960⟩,⟨Z2884,(R Z6562 u116 116),Z2884,Z2884⟩,⟨Z3864,Z7508,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u76 76),Z7592,(R u1 Z15 1)⟩,⟨(R u7 Z1143 7),(R Z5026 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5708,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z6666 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,Z4328,(R Z7817 u116 116),Z270⟩,⟨Z1373,(R (R Z5129 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2187,(R Z5858 u117 117),Z2187,Z2187⟩,⟨(R u64 Z3221 64),Z6869,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4760 u20 20) u76 76) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),Z5249,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3521,Z7006,Z3521,Z3521⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4875 u76 76) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨Z2674,Z6410,Z2674,Z2674⟩,⟨Z3737,Z7226,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4112 u78 78),Z7643,(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5058 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2053,Z5750,Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z6712 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R Z4408 u117 117),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5148 u20 20) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u99 Z2233 99),Z5958,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4790 u76 76),Z615,Z615⟩,⟨Z1732,(R (R Z5309 u117 117) u127 127),Z1732,Z1732⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6168,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1876,Z5530,Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z6460,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3789,(R Z7270 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7696,(R u65 Z69 65)⟩,⟨(R u121 Z1268 121),(R (R Z5077 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z5782 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6744,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1498,Z1498⟩,⟨(R Z2268 u48 48),Z6010,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3413,Z6916,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4812 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨Z2560,Z6244,Z2560,Z2560⟩,⟨Z3620,Z7124,Z3620,Z3620⟩⟩,⟨⟨(R Z1075 u117 117),(R Z4926 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,(R Z5581 u117 117),Z1925,Z1925⟩,⟨Z2849,Z6514,Z2849,Z2849⟩,⟨Z3835,Z7340,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4248,(R Z7761 u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1322,(R (R Z5096 u20 20) u84 84),Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z5814,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6818,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4742 u76 76) u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u96 Z1581 96),(R (R Z5190 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z6976,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R Z4854 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1805 99),Z5415,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2613,Z6364,Z2613,Z2613⟩,⟨Z3690,Z7167,Z3690,Z3690⟩⟩,⟨⟨Z1115,(R (R Z4978 u78 78) u127 127),Z1115,Z1115⟩,⟨Z1965,Z5678,Z1965,Z1965⟩,⟨(R u64 Z2895 64),Z6584,(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨Z3881,(R Z7520 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4059 u78 78),Z7596,(R u65 Z20 65)⟩,⟨(R u7 Z1149 7),(R Z5034 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z5723,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4340,(R Z7849 u116 116),(R Z296 u72 72)⟩,⟨Z1387,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1387,Z1387⟩,⟨(R Z2210 u35 35),(R Z5862 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6879 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z550,(R (R (R Z4765 u20 20) u76 76) u84 84),Z550,Z550⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2417,Z6134,Z2417,Z2417⟩,⟨Z3534,(R Z7014 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z915,(R Z4891 u76 76),Z915,Z915⟩,⟨(R Z1843 u35 35),(R Z5487 u127 127),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2683,Z6428,Z2683,Z2683⟩,⟨Z3755,Z7244,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u20 20) u84 84),Z7648,(R u1 Z40 1)⟩,⟨(R Z1206 u32 32),(R (R Z5063 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2057,Z5755,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4472,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2244,Z5974,Z2244,Z2244⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4796 u76 76),Z625,Z625⟩,⟨Z1738,Z5321,Z1738,Z1738⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6188,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨Z1038,(R (R (R Z4909 u20 20) u78 78) u84 84),Z1038,Z1038⟩,⟨Z1893,Z5543,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6478,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3801,(R Z7285 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4184 u20 20) u84 84),(R Z7728 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5082 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z5786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6755,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4648 u127 127),Z436,Z436⟩,⟨(R u126 Z1535 126),(R (R Z5178 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2273 112),Z6020,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3425,Z6921,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4838 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5379,Z1759,Z1759⟩,⟨(R Z2584 u58 58),Z6260,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3641,Z7132,Z3641,Z3641⟩⟩,⟨⟨Z1082,(R Z4946 u78 78),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5586 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6524,Z2858,Z2858⟩,⟨Z3841,Z7367,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4272,(R Z7766 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1337,(R (R Z5100 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2164,(R Z5828 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3197 126),Z6840,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,(R (R (R Z4747 u76 76) u78 78) u117 117),Z493,Z493⟩,⟨(R u96 Z1633 96),(R Z5207 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨Z3488,Z6983,Z3488,Z3488⟩⟩,⟨⟨Z864,(R (R Z4858 u76 76) u127 127),Z864,Z864⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5427 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2637 u35 35),Z6382,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3708,Z7179,Z3708,Z3708⟩⟩,⟨⟨Z1123,(R Z5006 u78 78),Z1123,Z1123⟩,⟨Z1971,(R Z5694 u117 117),Z1971,Z1971⟩,⟨Z2907,(R Z6596 u116 116),Z2907,Z2907⟩,⟨(R Z3984 u76 76),Z7542,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4068 u78 78),Z7607,(R u65 Z28 65)⟩,⟨(R u71 Z1165 71),(R Z5049 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5741,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2953 121),Z6692,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4364,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,(R (R Z5138 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u99 Z2217 99),(R Z5867 u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨Z560,(R Z4774 u76 76),Z560,Z560⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u48 48),Z6152,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3548,(R Z7029 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z940 u20 20),(R Z4895 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1849 99),(R Z5499 u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2692 u20 20),Z6436,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3776,Z7256,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4144 u20 20) u84 84),Z7659,(R u1 Z45 1)⟩,⟨(R u96 Z1223 96),(R (R Z5068 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2062,(R Z5760 u127 127),Z2062,Z2062⟩,⟨Z3018,Z6726,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4552 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5159 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2251,Z5986,Z2251,Z2251⟩,⟨Z3378,Z6905,Z3378,Z3378⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4802 u76 76),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1744,(R Z5326 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z6212,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,Z7087,Z3595,Z3595⟩⟩,⟨⟨Z1050,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1050,Z1050⟩,⟨Z1898,(R Z5562 u117 117),Z1898,Z1898⟩,⟨Z2827,(R Z6488 u116 116),Z2827,Z2827⟩,⟨Z3808,Z7308,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z159,Z4196,Z7742,Z159⟩,⟨Z1288,(R (R Z5086 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z6794,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z456,(R (R Z4720 u117 117) u127 127),Z456,Z456⟩,⟨Z1553,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1553,Z1553⟩,⟨(R u112 Z2280 112),Z6030,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3433,(R Z6930 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4845 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5394,Z1763,Z1763⟩,⟨Z2593,Z6284,Z2593,Z2593⟩,⟨Z3661,Z7141,Z3661,Z3661⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z4950 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R (R Z2875 u117 117) u127 127),Z6548,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3860,(R Z7390 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4280,(R Z7792 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1346,(R (R Z5107 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2171,(R Z5832 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6846 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,(R (R (R Z4751 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5223,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4864 u76 76) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,Z5454,Z1829,Z1829⟩,⟨(R u99 Z2658 99),Z6392,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3715,Z7203,Z3715,Z3715⟩⟩,⟨⟨Z1127,(R Z5012 u78 78),Z1127,Z1127⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨(R (R Z2925 u116 116) u128 128),Z6614,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨(R Z4004 u76 76),Z7568,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37079 ok37079)
