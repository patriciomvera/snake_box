import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s25388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008926175781404730) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1130514569493037112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 58829979639883) (lf 7986798647)) (node (node (lf 81000834017446539126980612) (lf 15302656100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 5534689831825006821388) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 3440925)) (node (node (lf 10182981059645083369476) (lf 1103492968776024076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 828753594659684384) (lf 101717107957927) (lf 101717107957927)) (lf 1008928926708973774) (lf 3227993)) (node (node (lf 121506572230805) (lf 134701180551200) (lf 121506572230805) (lf 121506572230805)) (lf 401441) (lf 1925227) (lf 136354475507740))) (node (node (node (lf 1597573) (lf 136354475868232) (lf 1597573) (lf 1597573)) (node (lf 3825508361) (lf 134703328395332) (lf 3825508361) (lf 3825508361)) (lf 8634058123378647646346) (lf 2007261)) (node (node (lf 385055) (lf 2031856) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 6789095450437302304780) (lf 12819226791) (lf 12819226791)) (lf 14967038163) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 1130493676355878932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 7453367401470543560740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789635) (lf 3359079)) (node (node (lf 4228112407) (lf 1130494776941264932) (lf 4228112407) (lf 4228112407)) (lf 55531042086981) (lf 15906726061) (lf 131956429127724))) (node (node (node (lf 4630683653) (lf 1117021364139409484) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 5460866824533992112136) (lf 129204227498147) (lf 129204227498147)) (lf 8707854107422429315212) (lf 3178761)) (node (node (lf 1140957193) (lf 1130500272620437512) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7453313345080875483148) (lf 3959873587) (lf 3959873587)) (lf 122610379350219) (lf 3391803)) (node (node (lf 12416360585) (lf 1130534358286712852) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276715) (lf 7010591507102250238000) (lf 105015911276715) (lf 105015911276715)) (lf 15369543845) (lf 3219847)) (node (node (lf 11208532131) (lf 1130534359360454692) (lf 11208532131) (lf 11208532131)) (lf 125908377182341) (lf 1080995317913796782) (lf 136354475704372))) (node (node (node (lf 13490004101) (lf 16644735060) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510409228) (lf 6789149491433807593480) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 12396576851988690042896) (lf 3326223)) (node (node (lf 1812111379) (lf 1130484879725854732) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 6789149498030877360148) (lf 101716973740197) (lf 101716973740197)) (lf 15101305037) (lf 3457357)) (node (node (lf 120409073901723) (lf 1130525562327777302) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 909828285167910968) (lf 4228341807) (lf 4228341807)) (lf 16577781927) (lf 8043555121041219354652)) (node (node (lf 125905692565667) (lf 1130514568553513002) (lf 125905692565667) (lf 125905692565667)) (lf 126458200178888) (lf 2056439) (lf 1008922876978036790)))) (node (node (node (node (lf 548869) (lf 125356808634426) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 1130525564609478712) (lf 126455515504802) (lf 126455515504802)) (lf 99740291233317385855918090) (lf 16712130743)) (node (node (lf 112711552868493) (lf 1966304) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 6124985642184786214924) (lf 4228243499) (lf 4228243499)) (lf 1531270608053633044) (lf 3211553)) (node (node (lf 99516339626131) (lf 134699570364428) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 855785088431357984) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926440472734) (lf 3490139)) (node (node (lf 990895282651873428) (lf 138000520839200) (lf 990895282651873428) (lf 990895282651873428)) (lf 13624713411) (lf 131407411962059) (lf 126454307012636))) (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138002265931850) (lf 1400875) (lf 1400875)) (lf 44535388921869) (lf 1810621)) (node (node (lf 1187979) (lf 1103464381204840456) (lf 1187979) (lf 1187979)) (node (lf 401455) (lf 693631314334793740) (lf 401455) (lf 401455)) (lf 135804653068439) (lf 3326251)) (node (node (lf 84023517546408279781031942) (lf 1130496974890811412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 466999) (lf 8781415882289246978086) (lf 466999) (lf 466999)) (lf 15504007331) (lf 3457387)) (node (node (lf 12819095707) (lf 1103483074781839396) (lf 12819095707) (lf 12819095707)) (lf 112713432342723) (lf 15906676941) (lf 126455380754476))) (node (node (node (lf 13221568645) (lf 1008926177526235220) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 5682263782215928414216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6376005711) (lf 3326217)) (node (node (lf 2214731785) (lf 1130507969201946632) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 6125012668180596998164) (lf 12148170899) (lf 12148170899)) (lf 122610245066907) (lf 3178821)) (node (node (lf 101165137297544) (lf 1130493676490096662) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150620029098) (lf 855780692129726512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1612353544697692198) (lf 837769590141796359)) (node (node (lf 11476983971) (lf 1130504672680280102) (lf 11476983971) (lf 11476983971)) (lf 8412670170696942895236) (lf 132507192107185) (lf 128654940913716))) (node (node (node (lf 221195) (lf 15034138710) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 765686709349597192) (lf 130303739125925) (lf 130303739125925)) (lf 1728595) (lf 3277077)) (node (node (lf 12013707411) (lf 1130488178260787212) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 6789149499130388987926) (lf 103915996881045) (lf 103915996881045)) (lf 14832738461) (lf 3211601)) (node (node (lf 8043618172539944263818) (lf 1130493676758532122) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 909831583702794302) (lf 105015911309471) (lf 105015911309471)) (lf 16712081639) (lf 7527109337371195686940)) (node (node (lf 125906229436549) (lf 1130525563669954602) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 2056419) (lf 119858981978166)))) (node (node (node (node (lf 286731) (lf 16107651130) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 1130514569895690302) (lf 3288653861) (lf 3288653861)) (lf 120410282221763) (lf 136905708437688)) (node (node (lf 6346382602072256233604) (lf 16107995236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7010429357724455305228) (lf 7449600047) (lf 7449600047)) (lf 1098999269653364932) (lf 3162407)) (node (node (lf 14295474325) (lf 1130534357749841932) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 6789149506826970382372) (lf 100617327796375) (lf 100617327796375)) (lf 15101313244) (lf 3342687)) (node (node (lf 1302559) (lf 134703328296992) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 9224444023324234498250) (lf 16107405340))) (node (node (node (lf 1089541) (lf 1117009269511323724) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 16442392656) (lf 58827831894059) (lf 58827831894059)) (lf 1495239061920055308) (lf 3219847)) (node (node (lf 1302667) (lf 134699301470216) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 882782497342226444) (lf 97318457409680) (lf 97318457409680)) (lf 1549287205854937160) (lf 3391797)) (node (node (lf 12282224791) (lf 1130507970007253012) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 7231952430489609371686) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 3342703)) (node (node (lf 14966841503) (lf 1103492970386636836) (lf 14966841503) (lf 14966841503)) (lf 125908377182403) (lf 61030076833871) (lf 16644407340))) (node (node (node (lf 11074183301) (lf 1035951073825439828) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 74772696530952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449862223) (lf 3260685)) (node (node (lf 5436088337) (lf 134699301863432) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 693635711844433940) (lf 12550824099) (lf 12550824099)) (lf 9224371956933029609626) (lf 3342661)) (node (node (lf 50029725442067) (lf 1130500273559961622) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107381) (lf 7231979461982978293816) (lf 12685107381) (lf 12685107381)) (lf 16040911015) (lf 918844280247222279)) (node (node (lf 15235113123) (lf 137999850012710) (lf 15235113123) (lf 15235113123)) (lf 15503794371) (lf 811091) (lf 8043618185729653817398))) (node (node (node (lf 1269899) (lf 15034171482) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 792708306576998408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430150867) (lf 3277079)) (node (node (lf 14161207443) (lf 1130493675819008012) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 828746997589868570) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1576312102153994270) (lf 3342673)) (node (node (lf 18143888236565) (lf 1103483074110750746) (lf 18143888236565) (lf 18143888236565)) (lf 105015575691422) (lf 16175112393) (lf 8633995046589074866204)) (node (node (lf 1026919682161262724) (lf 1130514568956166192) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 13490495625) (lf 1859763) (lf 125356540198966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009269242888264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 1130525565012131902) (lf 3288653833) (lf 3288653833)) (lf 129207314768067) (lf 2056429)) (node (node (lf 7527046286980775231620) (lf 16108011622) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 666609716570521612) (lf 16040468655) (lf 16040468655)) (lf 1098999269653250196) (lf 3408169)) (node (node (lf 99516339626117) (lf 1130488178797658132) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 6789194542823244169252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181475939) (lf 3424613)) (node (node (lf 6375612447) (lf 16442392608) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 9224444022773874507946) (lf 8043618180232095678508))) (node (node (node (lf 4630585349) (lf 15034056780) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 134705073340504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1062970472097464516) (lf 3285391)) (node (node (lf 1695903) (lf 1103473177297993736) (lf 1695903) (lf 1695903)) (node (lf 131953275011216) (lf 7231889365801174908940) (lf 131953275011216) (lf 131953275011216)) (lf 52232909840411) (lf 3522869)) (node (node (lf 963870386419851410) (lf 137998642053140) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638576050203) (lf 8191183122324250886182) (lf 34638576050203) (lf 34638576050203)) (lf 1603336999258325028) (lf 3424627)) (node (node (lf 1335331) (lf 134701180977188) (lf 1335331) (lf 1335331)) (lf 117111478853765) (lf 132507192090831) (lf 1117004869854134324))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 7231862342004387381256) (lf 24741897609229) (lf 24741897609229)) (lf 1827023) (lf 3211535)) (node (node (lf 11879456905) (lf 1130525561388253192) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 855765297221861396) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14832853205) (lf 3260747)) (node (node (lf 85232590957989897477251082) (lf 1130514567211335702) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 8191210153817619808312) (lf 12685058205) (lf 12685058205)) (lf 131407143526567) (lf 15435874315)) (node (node (lf 6778363941) (lf 1103483075184492586) (lf 6778363941) (lf 6778363941)) (lf 15503909071) (lf 2056437) (lf 109963377180726))) (node (node (node (lf 24740152582149) (lf 128657491050586) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 828737103596027912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14430134467) (lf 3195163)) (node (node (lf 1220629) (lf 1130500272888872972) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 84668301180954) (lf 34638441930775) (lf 34638441930775)) (lf 123710025162959) (lf 3539285)) (node (node (lf 1279039888305635348) (lf 137999044706330) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 4228259873) (lf 131956832239816) (lf 119857237147676)) (node (node (lf 3691307043) (lf 1130534360165761072) (lf 3691307043) (lf 3691307043)) (lf 50033081294923) (lf 2007269) (lf 16107618358))))) (node (node (node (node (node (lf 90117) (lf 8634058113476532584506) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 134702523088952) (lf 127005875298467) (lf 127005875298467)) (lf 58829979607107) (lf 7986667575)) (node (node (lf 81000834017453136398098442) (lf 15436873830) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 5682263784414951669772) (lf 4228259887) (lf 4228259887)) (lf 46734814781461) (lf 3490077)) (node (node (lf 10537312403) (lf 1130514566540247052) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 91264834125856) (lf 101717107957911) (lf 101717107957911)) (lf 8265145767599913156766) (lf 3342681)) (node (node (lf 103914386186381) (lf 137999715434528) (lf 103914386186381) (lf 103914386186381)) (lf 1597507) (lf 61030076604459) (lf 15033663516))) (node (node (node (lf 1204363) (lf 15034024008) (lf 1204363) (lf 1204363)) (node (lf 3825606665) (lf 1103512763743715396) (lf 3825606665) (lf 3825606665)) (lf 8634058124478159274122) (lf 2007229)) (node (node (lf 647199) (lf 1103458883646619656) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 7010456379322219577356) (lf 16040452263) (lf 16040452263)) (lf 14430134423) (lf 3244331)) (node (node (lf 10256777031044682629126) (lf 1103473178103300116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515577) (lf 882795692287361060) (lf 1515577) (lf 1515577)) (lf 15369789603) (lf 3408231)) (node (node (lf 6375596055) (lf 1103475378200330276) (lf 6375596055) (lf 6375596055)) (lf 97926090784102505085681668) (lf 16175177957) (lf 136354475638828))) (node (node (node (lf 9463472261) (lf 128656551526476) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 5682227753418909384712) (lf 129205167038635) (lf 129205167038635)) (lf 1062970472097415308) (lf 3211529)) (node (node (lf 2214731789) (lf 1103483072902791176) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 828739302619283468) (lf 12282405043) (lf 12282405043)) (lf 122610379350171) (lf 3277119)) (node (node (lf 101165137297544) (lf 1130488178931875862) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911276699) (lf 7231952435987167510576) (lf 105015911276699) (lf 105015911276699)) (lf 9003074083391570215076) (lf 3416479)) (node (node (lf 11476967587) (lf 1130496976098770982) (lf 11476967587) (lf 11476967587)) (lf 8412670172896167502018) (lf 1080995317913600174) (lf 15033860148))) (node (node (node (lf 13490069641) (lf 1117012568717344854) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 7231871349203642138632) (lf 97318390292645) (lf 97318390292645)) (lf 1513254010252525584) (lf 3178773)) (node (node (lf 1812127763) (lf 1103464381473275916) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 909808493958610964) (lf 101716973740181) (lf 101716973740181)) (lf 15101304989) (lf 3490125)) (node (node (lf 120409073868947) (lf 1130534358420930582) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309039) (lf 101160975990840) (lf 4228309039) (lf 4228309039)) (lf 16175128805) (lf 7527091322972686172188)) (node (node (lf 125906229436579) (lf 134701583564842) (lf 125906229436579) (lf 125906229436579)) (lf 126458200178882) (lf 2023651) (lf 116560447045686)))) (node (node (node (node (lf 155655) (lf 126456320278586) (lf 155655) (lf 155655)) (node (lf 126456052375714) (lf 1103512762938409016) (lf 126456052375714) (lf 126456052375714)) (lf 99740291233317385788735498) (lf 16577781975)) (node (node (lf 112710479093893) (lf 2031840) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 6272559594774731063308) (lf 7449468971) (lf 7449468971)) (lf 121510330785989) (lf 3244321)) (node (node (lf 117110136283283) (lf 1103503963892465676) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 101160975794208) (lf 135802102669479) (lf 135802102669479)) (lf 1004422578034032798) (lf 3162463)) (node (node (lf 990895282651873420) (lf 134702522892320) (lf 990895282651873420) (lf 990895282651873420)) (lf 14161584323) (lf 131407411962027) (lf 1080992563899219996))) (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 138002265997386) (lf 32438747504683) (lf 32438747504683)) (lf 42336231399437) (lf 1126034063100707004)) (node (node (lf 1302673) (lf 1130485978969063432) (lf 1302673) (lf 1302673)) (node (lf 401453) (lf 747674506507845644) (lf 401453) (lf 401453)) (lf 16577650839) (lf 3440941)) (node (node (lf 10671546515) (lf 1130500273425743892) (lf 10671546515) (lf 10671546515)) (node (lf 466997) (lf 6789194543922755797030) (lf 466997) (lf 466997)) (lf 15772442819) (lf 3506539)) (node (node (lf 14966579355) (lf 1103486373316771876) (lf 14966579355) (lf 14966579355)) (lf 117111478853827) (lf 15906676909) (lf 128654404042796))) (node (node (node (lf 10000375941) (lf 1117012568583127124) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 666607513789169672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7449747535) (lf 3178765)) (node (node (lf 3288473609) (lf 1103489669972656136) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 6789095454835348815892) (lf 12550856883) (lf 12550856883)) (lf 122610245001371) (lf 3195205)) (node (node (lf 12349259912) (lf 1103473178237517846) (lf 12349259912) (lf 12349259912)) (node (lf 9224227824150620029082) (lf 882802289357127728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892579) (lf 837769595577647158)) (node (node (lf 12013854883) (lf 1130507971215212582) (lf 12013854883) (lf 12013854883)) (lf 8412670172895966150788) (lf 16175194289) (lf 16107601972))) (node (node (node (lf 352267) (lf 16644751446) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 8781415865796572561416) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 3162391)) (node (node (lf 14161191059) (lf 134699569905676) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7010591492808599076886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826911) (lf 3244369)) (node (node (lf 8043618171440365453450) (lf 1130494776270176282) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844192430) (lf 104459510874174) (lf 105015844192430) (lf 105015844192430)) (lf 16175128777) (lf 8043618171436002656284)) (node (node (lf 810742502000967812) (lf 1130534359763107882) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933166948361) (lf 2056403) (lf 1035951071812173878)))) (node (node (node (node (lf 286739) (lf 16644522042) (lf 286739) (lf 286739)) (node (lf 3825524773) (lf 138001460625470) (lf 3825524773) (lf 3825524773)) (lf 129206375243971) (lf 2056427)) (node (node (lf 7526974222789667537028) (lf 16644866148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 7231790286609372577804) (lf 11879702699) (lf 11879702699)) (lf 1098999269653364884) (lf 3227943)) (node (node (lf 12147925125) (lf 1103464382010146836) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 747687703466000420) (lf 105015642742935) (lf 105015642742935)) (lf 1843422) (lf 3514795)) (node (node (lf 2214846491) (lf 138002265882656) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 9224444023324234498218) (lf 16644276252))) (node (node (node (lf 872488965) (lf 1008926176989364300) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 138003608223824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121509793849541) (lf 3227907)) (node (node (lf 1433739) (lf 137997836353544) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 76971182915596) (lf 131953275027628) (lf 131953275027628)) (lf 189121973370952) (lf 3424565)) (node (node (lf 14429708439) (lf 1103489670777962516) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 7453313359374526644262) (lf 16711622837) (lf 16711622837)) (lf 195719848542276) (lf 3482023)) (node (node (lf 999903581552459926) (lf 1130514568150859812) (lf 999903581552459926) (lf 999903581552459926)) (lf 117111747322053) (lf 13503516619794991923246) (lf 1116992775226048564))) (node (node (node (lf 13221666949) (lf 136354475966548) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 6125057697579801018376) (lf 1417261) (lf 1417261)) (lf 1695947) (lf 3293453)) (node (node (lf 5436219409) (lf 137997836746760) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 693635712381304852) (lf 12550824083) (lf 12550824083)) (lf 9224362949183415074970) (lf 3162443)) (node (node (lf 50031738724379) (lf 1103483073842315286) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 7453340390867895566392) (lf 12685107373) (lf 12685107373)) (lf 2023655) (lf 123158724673543)) (node (node (lf 8338730055520019054755) (lf 1130525563401519142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430101705) (lf 679987) (lf 8633913996089433210934))) (node (node (node (lf 1400971) (lf 125358956118106) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 792708307113869320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698586323) (lf 3293463)) (node (node (lf 12013756563) (lf 1103473177566429196) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 855768595756744730) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12913148743045081579550) (lf 3375445)) (node (node (lf 18143888236557) (lf 1130504671874973722) (lf 18143888236557) (lf 18143888236557)) (lf 860289795624386718) (lf 16711983305) (lf 1117004868243521564)) (node (node (lf 8412526040113556504708) (lf 138000521101360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1646729) (lf 1728691) (lf 126456051843126)))) (node (node (node (node (lf 1138821) (lf 117661166649416) (lf 1138821) (lf 1138821)) (node (lf 3825524745) (lf 1130534361105285182) (lf 3825524745) (lf 3825524745)) (lf 8043708269824413548682) (lf 2056413)) (node (node (lf 385041) (lf 16644882534) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 8191020978444014092300) (lf 11745452199) (lf 11745452199)) (lf 1761367) (lf 3457321)) (node (node (lf 117110136283269) (lf 134700106776596) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 792723699739787300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181492323) (lf 3457381)) (node (node (lf 2080595991) (lf 16845045792) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 16175177963) (lf 109962706092076))) (node (node (node (lf 1409392645) (lf 1117018065604477004) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 138003608223832) (lf 102816082665643) (lf 102816082665643)) (lf 990904631520952460) (lf 3318163)) (node (node (lf 1695919) (lf 1130494775062216712) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7231916387398939181068) (lf 1466419) (lf 1466419)) (lf 1558297154224275530) (lf 3359031)) (node (node (lf 10134659209) (lf 134700107235348) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 8781478932684030279718) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 195719848296484) (lf 3252619)) (node (node (lf 2617548835) (lf 1103503965503078436) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 132507192090799) (lf 1008922876843819060))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 738665111048454152) (lf 26941055082509) (lf 26941055082509)) (lf 1958095) (lf 3244303)) (node (node (lf 96766755176584) (lf 1103512759717183496) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363446580124630417428) (lf 882786895388737556) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832853197) (lf 3293515)) (node (node (lf 85232590957989897410068490) (lf 134700241387542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 7453367412465659838520) (lf 12684992669) (lf 12684992669)) (lf 15504007335) (lf 136355146457194)) (node (node (lf 6778429477) (lf 1130504672948715562) (lf 6778429477) (lf 6778429477)) (lf 117661570236610) (lf 2007267) (lf 1008918478931460150))) (node (node (node (lf 42334217805837) (lf 16107913306) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 828737104132898824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430134419) (lf 3244315)) (node (node (lf 46731190509573) (lf 1103483073171226636) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 6789149501329412243482) (lf 31339772698647) (lf 31339772698647)) (lf 123710025162911) (lf 3359063)) (node (node (lf 1279038238836817932) (lf 134700509888538) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 516145) (lf 136354878750920) (lf 1026943870812586012)) (node (node (lf 3691372583) (lf 1130507972423172152) (lf 3691372583) (lf 3691372583)) (lf 50032947060803) (lf 2007253) (lf 16644489270))))) (node (node (node (node (node (lf 155653) (lf 119859250413626) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 134702523154488) (lf 127005875364007) (lf 127005875364007)) (lf 99739700883462732043010058) (lf 16712130791)) (node (node (lf 95117487743109) (lf 15705309290) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 666609712812425228) (lf 7449485359) (lf 7449485359)) (lf 48933972254741) (lf 3522845)) (node (node (lf 12147925139) (lf 134699570298892) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 91265370996768) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708973726) (lf 3359067)) (node (node (lf 846763051944411276) (lf 137999849668640) (lf 846763051944411276) (lf 846763051944411276)) (lf 5033730115) (lf 1630363545429098538) (lf 1117018062383251484))) (node (node (node (lf 1335435) (lf 1117018065336041544) (lf 1335435) (lf 1335435)) (node (lf 1333096279248781348) (lf 1130534361507938372) (lf 1333096279248781348) (lf 1333096279248781348)) (lf 1679437) (lf 1941725)) (node (node (lf 647215) (lf 1130480481410842632) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 7231817308207136849932) (lf 16040583343) (lf 16040583343)) (lf 16577716439) (lf 3260715)) (node (node (lf 10256777044238822162438) (lf 1130494775867523092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 90165859713060) (lf 3825655861) (lf 3825655861)) (lf 15772475619) (lf 3359083)) (node (node (lf 6375858207) (lf 1130496975964553252) (lf 6375858207) (lf 6375858207)) (lf 97926681079912863791333380) (lf 16175177933) (lf 15033794604))) (node (node (node (lf 10000343173) (lf 16644669516) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 630578716770140168) (lf 129205167055019) (lf 129205167055019)) (lf 1695823) (lf 3227913)) (node (node (lf 3288473613) (lf 1130504670667014152) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 7453340366678639755276) (lf 12550840499) (lf 12550840499)) (lf 121510733439179) (lf 3350935)) (node (node (lf 10067542152) (lf 137998775877654) (lf 10067542152) (lf 10067542152)) (node (lf 105015911211163) (lf 828759093828583472) (lf 105015911211163) (lf 105015911211163)) (lf 1892455) (lf 3383707)) (node (node (lf 12013838499) (lf 1130500274633703462) (lf 12013838499) (lf 12013838499)) (lf 7822338331541218279556) (lf 1080995317645164718) (lf 125356405981236))) (node (node (node (lf 109960827576452) (lf 119861129461846) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 747672310303211528) (lf 97318390292621) (lf 97318390292621)) (lf 1513254010252492816) (lf 3195157)) (node (node (lf 10134659219) (lf 1130485979237498892) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7010456384819777716246) (lf 99517816152213) (lf 99517816152213)) (lf 14832804045) (lf 3539277)) (node (node (lf 6862900449933387776138) (lf 137999044313114) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 882809986475393086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16711999717) (lf 1008906382558543900)) (node (node (lf 125906229502117) (lf 138000118448170) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 2023635) (lf 117659958689846)))) (node (node (node (node (lf 548871) (lf 1080992565912485946) (lf 548871) (lf 548871)) (node (lf 126456052433063) (lf 1130534360702631992) (lf 126456052433063) (lf 126456052433063)) (lf 113813212455107) (lf 16577781943)) (node (node (lf 112711552835717) (lf 126459138850916) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 6493920523659648335884) (lf 4228243495) (lf 4228243495)) (lf 117112149942421) (lf 3277089)) (node (node (lf 10537312389) (lf 1130525561656688652) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 104459510726688) (lf 135802102669463) (lf 135802102669463)) (lf 15101313244) (lf 3277151)) (node (node (lf 8117414155484147122316) (lf 138001057775648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15235326147) (lf 131407411765419) (lf 1117021360918183964))) (node (node (node (lf 1597603) (lf 16107765832) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 1130525565817438282) (lf 58827026571307) (lf 58827026571307)) (lf 44535388872717) (lf 3187075)) (node (node (lf 1433745) (lf 1103466580228128776) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 828739301008474124) (lf 132503030849709) (lf 132503030849709)) (lf 1108007568553951382) (lf 3522861)) (node (node (lf 12282159251) (lf 1103483073708097556) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 792724799788285990) (lf 12416639157) (lf 12416639157)) (lf 15772442787) (lf 3285391)) (node (node (lf 12819095703) (lf 1130507971080994852) (lf 12819095703) (lf 12819095703)) (lf 117111747289283) (lf 15906480301) (lf 136355549380652))) (node (node (node (lf 11074117765) (lf 119860995244116) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 693629111553441800) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6375989323) (lf 3195149)) (node (node (lf 5435957257) (lf 1103492968507588616) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 7010456383720266088468) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029675210) (lf 3227973)) (node (node (lf 12349243528) (lf 1130494776001740822) (lf 12349243528) (lf 12349243528)) (node (lf 9224227824150619963546) (lf 882802289893998640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15504007335) (lf 1053944574500093959)) (node (node (lf 15235080355) (lf 1103489671985922086) (lf 15235080355) (lf 15235080355)) (lf 8412670172896167501956) (lf 16175177905) (lf 16644472884))) (node (node (node (lf 614411) (lf 1035951074228093018) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 6789194527430081380360) (lf 130304007577765) (lf 130304007577765)) (lf 6107603027) (lf 3211543)) (node (node (lf 10403111059) (lf 137998104789004) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8191210135125922136086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12913148743045081579550) (lf 3260753)) (node (node (lf 8043618172539877081226) (lf 1130496975293464602) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 105015844192414) (lf 16711999689) (lf 8633913981795782049820)) (node (node (lf 1026919682631049378) (lf 1130504673351368752) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 48933703852041) (lf 2056371) (lf 136354475720758)))) (node (node (node (node (lf 548883) (lf 8043699260418551283784) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 134702925807678) (lf 2617548809) (lf 2617548809)) (lf 129207314784459) (lf 2056411)) (node (node (lf 7527046280383705464964) (lf 1117021365884239974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 7453151215494289850380) (lf 11879702695) (lf 11879702695)) (lf 1098995421161226388) (lf 3260711)) (node (node (lf 14295408773) (lf 1130485979774369812) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 747687704002871332) (lf 135802505322663) (lf 135802505322663)) (lf 1843420) (lf 3375461)) (node (node (lf 2214846487) (lf 16442327072) (lf 2214846487) (lf 2214846487)) (lf 14161633475) (lf 9224444023324234301610) (lf 98967589650476))) (node (node (node (lf 1409359877) (lf 119860458373196) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 134706147213392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 112713566560397) (lf 3252619)) (node (node (lf 1695883) (lf 1103472077786349576) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 76971719786508) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 189121973354568) (lf 3473717)) (node (node (lf 14429905047) (lf 1130514567077117972) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475188) (lf 828753596270444582) (lf 136351858475188) (lf 136351858475188)) (lf 195719848542244) (lf 3359091)) (node (node (lf 2214846493) (lf 134701180911652) (lf 2214846493) (lf 2214846493)) (lf 125907840344261) (lf 13503516619794991923246) (lf 100067638165556))) (node (node (node (lf 13221798021) (lf 15034122324) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 6493992579054663139336) (lf 26941055131685) (lf 26941055131685)) (lf 14966972619) (lf 3326221)) (node (node (lf 9731940489) (lf 134699301928968) (lf 9731940489) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 747678904554356756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9224371956382669815962) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 1130504671606538262) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 855785089639366712) (lf 12685107357) (lf 12685107357)) (lf 1892519) (lf 123158724673547)) (node (node (lf 1351717) (lf 1130534359494672422) (lf 1351717) (lf 1351717)) (lf 15503909065) (lf 1666396739890462770) (lf 102266795671606))) (node (node (node (lf 1663115) (lf 126458467762266) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 7010591485112017682440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295916739) (lf 3326231)) (node (node (lf 14161240211) (lf 1130494775330652172) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 882790193923620890) (lf 1499191) (lf 1499191)) (lf 123710025195735) (lf 3424597)) (node (node (lf 15944730714125) (lf 1130507970409906202) (lf 15944730714125) (lf 15944730714125)) (lf 4228325425) (lf 16712081609) (lf 1008922875233206300)) (node (node (lf 1026919682631049348) (lf 138000521166896) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13490495625) (lf 9224480056518695862450) (lf 1117021362663014454)))) (node (node (node (node (lf 1204357) (lf 1008926176720928840) (lf 1204357) (lf 1204357)) (node (lf 3825606693) (lf 1103492972534120516) (lf 3825606693) (lf 3825606693)) (lf 8634004080183119200394) (lf 2056381)) (node (node (lf 647185) (lf 16108044394) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 8781316788803793485836) (lf 12819226795) (lf 12819226795)) (lf 52232775720983) (lf 3522857)) (node (node (lf 7822230220957683957892) (lf 137998641659924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 792723700276658212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504023779) (lf 3506533)) (node (node (lf 4228112411) (lf 138003608223776) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 15906726117) (lf 8634058105779951190060))) (node (node (node (lf 2483134469) (lf 125358016593996) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 138004682096728) (lf 129204361732267) (lf 129204361732267)) (lf 1062962225558880396) (lf 3350935)) (node (node (lf 927837191354318986) (lf 1103475376321282056) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691421747) (lf 7010591487311040937996) (lf 3691421747) (lf 3691421747)) (lf 1558297154224275482) (lf 3408183)) (node (node (lf 12416376981) (lf 1130525562193559572) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648923) (lf 855775194571587622) (lf 103916399648923) (lf 103916399648923)) (lf 15369789605) (lf 3449251)) (node (node (lf 2885984291) (lf 1130525563267301412) (lf 2885984291) (lf 2885984291)) (lf 117111747289221) (lf 131407411994799) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 1117021364676280404) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 738665111585325064) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 16040845519) (lf 3260687)) (node (node (lf 1204243) (lf 1130534357481406472) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 81369229426708) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832853149) (lf 3342667)) (node (node (lf 102814874558611) (lf 137998776270870) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 882806687403638840) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 1966219)) (node (node (lf 55528894341157) (lf 1130507971483648042) (lf 55528894341157) (lf 55528894341157)) (lf 126457663258818) (lf 2007251) (lf 1117004869988352054))) (node (node (node (lf 80999653353768227677749252) (lf 16644784218) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 855758701897170952) (lf 1433647) (lf 1433647)) (lf 14698569923) (lf 3277083)) (node (node (lf 46732801187861) (lf 1130507969470382092) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 7010591495007622332442) (lf 34638307581975) (lf 34638307581975)) (lf 122610245099727) (lf 3178841)) (node (node (lf 86322065875085) (lf 1130525562596212762) (lf 86322065875085) (lf 86322065875085)) (lf 516129) (lf 136355549855944) (lf 1035951070067343388)) (node (node (lf 6912598055) (lf 1103489673193881656) (lf 6912598055) (lf 6912598055)) (lf 58829040083011) (lf 2007221) (lf 116560715481146))))) (node (node (node (node (node (lf 286725) (lf 15033909306) (lf 286725) (lf 286725)) (node (lf 100067236438178) (lf 1103503966845255736) (lf 100067236438178) (lf 100067236438178)) (lf 99740291179273090748661770) (lf 16712130775)) (node (node (lf 112709673787525) (lf 16644964576) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 6051198665889813790732) (lf 3154468903) (lf 3154468903)) (lf 1531272257522516036) (lf 3178785)) (node (node (lf 14295408787) (lf 137998105182220) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 96762929217568) (lf 105015777091735) (lf 105015777091735)) (lf 1008928926708908190) (lf 3473755)) (node (node (lf 990878240020267148) (lf 138000118136864) (lf 990878240020267148) (lf 990878240020267148)) (lf 1614019) (lf 1630361895557480490) (lf 125354795368476))) (node (node (node (lf 1597579) (lf 125357748158536) (lf 1597579) (lf 1597579)) (node (lf 1333096279248764936) (lf 134703731048522) (lf 1333096279248764936) (lf 1333096279248764936)) (lf 44535388921925) (lf 1941693)) (node (node (lf 81605370723245044590002182) (lf 1103463281693196296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 693631313797922828) (lf 1450033) (lf 1450033)) (lf 14967038103) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 1103475377126588436) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655861) (lf 6789167522324991524902) (lf 3825655861) (lf 3825655861)) (lf 15504007363) (lf 3441003)) (node (node (lf 10671579287) (lf 1130500274499485732) (lf 10671579287) (lf 10671579287)) (lf 97926681115943860034904068) (lf 16175177901) (lf 125355869110316))) (node (node (node (lf 11074084997) (lf 1117010369559838804) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 630578720528236552) (lf 129205167022243) (lf 129205167022243)) (lf 5436465227) (lf 3260681)) (node (node (lf 5435957261) (lf 1103486371437723656) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 855760900383555596) (lf 12148170915) (lf 12148170915)) (lf 121510733373595) (lf 3547567)) (node (node (lf 12349259924) (lf 1103472078725873686) (lf 12349259924) (lf 12349259924)) (node (lf 102816351084699) (lf 828759094365454384) (lf 102816351084699) (lf 102816351084699)) (lf 13208400242012121219110) (lf 136350985707564)) (node (node (lf 15235063971) (lf 1103483074916057126) (lf 15235063971) (lf 15235063971)) (lf 8412634141899923931268) (lf 1076488969238724782) (lf 126455917625396))) (node (node (node (lf 106507) (lf 136354475982934) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 747672310840082440) (lf 95119232770189) (lf 95119232770189)) (lf 1513254010118275088) (lf 3227925)) (node (node (lf 10403094675) (lf 1103466580496564236) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8191048005539336503318) (lf 101716973625493) (lf 101716973625493)) (lf 14832803997) (lf 3178833)) (node (node (lf 8043492070650799079562) (lf 1103472078994309146) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 8781532989073698357310) (lf 105015911309487) (lf 105015911309487)) (lf 15504023753) (lf 100066027552796)) (node (node (lf 125905692565637) (lf 134701583630378) (lf 125905692565637) (lf 125905692565637)) (lf 48933703852101) (lf 2023603) (lf 1008926175512969270)))) (node (node (node (node (lf 155659) (lf 128655343566906) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 1130511271360757822) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 120410416455883) (lf 16577650871)) (node (node (lf 112711552966797) (lf 128658162139236) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 6789068428839538032652) (lf 7449468967) (lf 7449468967)) (lf 121510330671253) (lf 3326241)) (node (node (lf 12147990677) (lf 1103512759985618956) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841239) (lf 6494001601647080685604) (lf 105015642841239) (lf 105015642841239)) (lf 15101313244) (lf 3318163)) (node (node (lf 990895282651824268) (lf 138001460477984) (lf 990895282651824268) (lf 990895282651824268)) (lf 1663171) (lf 129207851638955) (lf 128653330300956))) (node (node (node (lf 873787397950750852) (lf 16644636744) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831877675) (lf 1130534361910591562) (lf 58827831877675) (lf 58827831877675)) (lf 1495237412451287052) (lf 3195139)) (node (node (lf 1695889) (lf 1130488177992351752) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 855760899175350284) (lf 132503030833297) (lf 132503030833297)) (lf 48934106603593) (lf 3375413)) (node (node (lf 14429642899) (lf 1103486372243030036) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 7010591501604692099110) (lf 136901614297269) (lf 136901614297269)) (lf 8634112179769926238370) (lf 3309935)) (node (node (lf 14966579351) (lf 1103489671851704356) (lf 14966579351) (lf 14966579351)) (lf 125907840311491) (lf 1957999) (lf 16107536428))) (node (node (node (lf 13221601413) (lf 1026943874570682452) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 693629115311538184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7449731147) (lf 3244301)) (node (node (lf 3288604689) (lf 1130514566271811592) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7231817312605183361044) (lf 12282388627) (lf 12282388627)) (lf 9224371956933029675162) (lf 3260741)) (node (node (lf 1269787) (lf 1130496975025029142) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 96762929479728) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1958119) (lf 136351925231674)) (node (node (lf 12013887651) (lf 1130514568285077542) (lf 12013887651) (lf 12013887651)) (lf 14430052547) (lf 132507124990128) (lf 7527109351664846848054))) (node (node (node (lf 1155211) (lf 1053965472737607770) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 7231916385199915925512) (lf 103915728511117) (lf 103915728511117)) (lf 6107619411) (lf 3227927)) (node (node (lf 12013723795) (lf 1103472078054785036) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 747682203089240090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1576312102422429726) (lf 3293521)) (node (node (lf 1286173) (lf 1130500273828397082) (lf 1286173) (lf 1286173)) (lf 105015844126878) (lf 16712081637) (lf 7822320292945868685340)) (node (node (lf 1026915284114751620) (lf 1130507971886301232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1646789) (lf 1859795) (lf 15033876534)))) (node (node (node (node (lf 548899) (lf 1117004871196311624) (lf 548899) (lf 548899)) (node (lf 3825606695) (lf 138001460691006) (lf 3825606695) (lf 3825606695)) (lf 129207314800843) (lf 2056379)) (node (node (lf 7527046286980976582794) (lf 128658296356966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 666609716033650700) (lf 12819243183) (lf 12819243183)) (lf 9003002017000365523092) (lf 3309863)) (node (node (lf 14295670933) (lf 1103466581033435156) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 8781415881189735350308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6913040483) (lf 3391845)) (node (node (lf 4228128799) (lf 16844980256) (lf 4228128799) (lf 4228128799)) (lf 15235375299) (lf 9224435015574619766954) (lf 100067101294636))) (node (node (node (lf 2483101701) (lf 1053965471798083660) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 138004682096720) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 130305886871693) (lf 3260675)) (node (node (lf 1433759) (lf 1130493675550572552) (lf 1433759) (lf 1433759)) (node (lf 131953275027600) (lf 6789149493632830849036) (lf 131953275027600) (lf 131953275027600)) (lf 1794139) (lf 3506485)) (node (node (lf 118209782145171) (lf 134700107169812) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 828753596807315494) (lf 1531963) (lf 1531963)) (lf 1603336999258325028) (lf 3391859)) (node (node (lf 1297054836638056464) (lf 137999715794980) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 125908377215173) (lf 132507192090855) (lf 109963242962996))) (node (node (node (lf 73735) (lf 1117018066141347924) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 6789140484234552836104) (lf 26941055131661) (lf 26941055131661)) (lf 16040714443) (lf 3162383)) (node (node (lf 11879456909) (lf 1103503963624030216) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112869924) (lf 828743699054985236) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15101305051) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 1130507970141470742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 855785090176237624) (lf 12685058221) (lf 12685058221)) (lf 16040911075) (lf 123159933182042)) (node (node (lf 3557138469) (lf 1130500274902138922) (lf 3557138469) (lf 3557138469)) (lf 15503909059) (lf 2023669) (lf 1008916279908171830))) (node (node (node (lf 1155085) (lf 1080992568059969626) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 7231952413996934955016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14698602707) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 1130496974353940492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 84667764310042) (lf 34638441930791) (lf 34638441930791)) (lf 123710025195727) (lf 3490133)) (node (node (lf 18143888187405) (lf 1130514567479771162) (lf 18143888187405) (lf 18143888187405)) (lf 4228325409) (lf 136355549855972) (lf 1008926173768138780)) (node (node (lf 1368103) (lf 1130525564072607792) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 2040053) (lf 128655075131446)))) (node (node (node (node (lf 1335429) (lf 119860189937736) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 1130514570298343492) (lf 3288637449) (lf 3288637449)) (lf 8634058124478226456714) (lf 2007277)) (node (node (lf 385035) (lf 16644915306) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 6125012663782550487052) (lf 16040452267) (lf 16040452267)) (lf 12618104422856315822162) (lf 3162411)) (node (node (lf 1237015) (lf 1103472078591655956) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 855774095059959844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15772459235) (lf 3539301)) (node (node (lf 6375596059) (lf 138004682096672) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 15906726093) (lf 119858310889516))) (node (node (node (lf 4630618117) (lf 126457528238156) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1130534363252768862) (lf 102815948431523) (lf 102815948431523)) (lf 1062970472097464460) (lf 3383707)) (node (node (lf 1187857) (lf 1130496974085505032) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 7231952416195958210572) (lf 3959857203) (lf 3959857203)) (lf 1558295504352788506) (lf 3359035)) (node (node (lf 12416376969) (lf 1103512760522489876) (lf 12416376969) (lf 12416376969)) (node (lf 103916399583387) (lf 882796791798988838) (lf 103916399583387) (lf 103916399583387)) (lf 15906676901) (lf 3187075)) (node (node (lf 2886000675) (lf 1103512761596231716) (lf 2886000675) (lf 2886000675)) (lf 125907840311429) (lf 1080995317913796814) (lf 119858847760436))) (node (node (node (lf 9740205138888510980100) (lf 16107864148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 6494001586253917896712) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12396576851988690042896) (lf 3293455)) (node (node (lf 1543675923) (lf 1103463281961631756) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 81369766297620) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101305045) (lf 3440973)) (node (node (lf 120409073885339) (lf 134700241453078) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 882806687940509752) (lf 4228341815) (lf 4228341815)) (lf 16040911015) (lf 2031755)) (node (node (lf 99517413499043) (lf 1103489672254357546) (lf 99517413499043) (lf 99517413499043)) (lf 126458200129730) (lf 2007219) (lf 112162400469046))) (node (node (node (lf 81000833945388945089052676) (lf 136354744500324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 74772696924168) (lf 3288719403) (lf 3288719403)) (lf 14698569875) (lf 3326235)) (node (node (lf 10182981046450943836164) (lf 1103489670241091596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 8191210137324945391642) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122610245099679) (lf 3211609)) (node (node (lf 103914386186389) (lf 1130534358689366042) (lf 103914386186389) (lf 103914386186389)) (lf 3825606689) (lf 136355549839560) (lf 131956428996636)) (node (node (lf 6912663591) (lf 1103492971728814136) (lf 6912663591) (lf 6912663591)) (lf 58829979623499) (lf 7986798679) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p25388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9cc115861b0c2a184c00f8029005a30345fd80ab017206440d880950122108c0c4842502de08b40d68c2c845b00a460681b90c3a1864150862d04e601ac1458c3d00b228343ce896f13ee27c407184510972160c204822d02ad3106396867c8f3b087c10e82550c6228040a088ce8c630a2c03586150c26113c2c1879d046a1a843188659014e033c4b284b9133928364d38969130626f44d980e3019e28324f6cc41118208844f64c41843e08744624c3d8c3a1864150862d04e6185c61d8373060a0c4c4aa8951043a252261dc029181a00b430a8613017206c40d6842312a225244a1895912c209542c184b90f3930b64a7898713ae25b44f489e1019e0a1403480e3141b114425c86d88c5b185c30981c904a108ae1158c3d187e28344e0862d185a088461d4c3f8c2e0c141b54c3d845627043168c2d13aa085461dc8dd186f010c60cc3f300c918e614e836e86db18e43388120845718b4115826704d627ac4fc806b04fe0db40c881b1035a06a451f896312fe267c5f68059019e029c61b8c1913a930e617a836a9833033c10c821711ba283460c8c14986f0db40c8862d0456099c4f5806b04d627e413f81b1147e2fb40d6896300b2267c06780a70cb618d433781a912fe038c05b81c1186b081c610c2f502410db61b6816f181e25fc316822b04d627e45fd89d50432085c46e8a0d183305044cf817112812fee30b8c189727066c090436d933e18b4115826b13f22fec0678c110542275402d836d05ea085c506830712c62e4c61b46918e7e1a42316c62d016230d2316c911045630bc4cf80c3052e019c31689eb184230d40d881ad035228fc4b1897f02e6038c02c8bed17f63054053828713aa081c17a8c378242304e609866a986b08ac5f98c2e984308ac617829718222444115899f005230344bf81730c5a27ac30e861904f207044ea828700b600b40618bfb00ce185430980b9036206b42118a3f12c628bc5f680e309723082619c7410cf118b6488822b185e267c0618bfb052e019c12986170c2a184c1318251138200a4016803d181a25fc0b9807d0c9618b433b836f017206c40d68423147e258c5178c3181c612e40ab4c2f8c3a186430b861304ee09ec039829d185130b630b8bd8985709ec614c1c304a1309e6118a2f184b111c51b4c238c2a184c5d44c2182ae307e0538c1b8cf2301e3a086588db3055c33c867d0c6218e432c86d9014e00342024bf38c2e2dc614b836e84572dc40fa89eb133e2fec60380ab036206b40d48a3f12c625fc5f68bf117e608aa116c67d0e5a1b62115c05900d6185c3098c15014e08ac116880e980f301c1b68c1b06262754506821718220a5c4fc4c1d8276062260dcc0706da185c2f685e1063a3066150836e981f185c30a8c0980e205a25f8cbf102e601bc4884c078c2e302460389f906de02ac1584c0783ea27ac5b882551382095c488804d00de3024603899f181e237460c816f01222fa4182821913a9306602b80cf17f609fc0358c11036228fc5f68c17814e305632b8c138c5a1a1c0db4c118c2e0dba607c04d00de187430d80d503d602440148141031230360d48bd0981302b405981f513d62dc414b89f904aa270412b8911009a024415089d5016e301c02681eb00522f44604821902822372605c6710e5a1a52604c61d0c360622603c32d06d930163448c038e8219925e9c7450e6907d630b861300e607d25c9c0dd01c62f4a34bc075172518ee31d8696980312e45f54bff8d2e029c31d865e97ef185c30a8bf683eb0a7412641ed83da007c0fa4bfd8c2e0c1c1b54bfb8322185c30a8193032a25fc4b18bf980e22fde076816c97eb1cfc32b4bf381a228da5f8c16f02e205cc4a0891117df012c0484bed8c2a184c2268beb975228ba5f4c61717cf02ac5f2c0ad06e52f8e1508be18382081a5b8c61716e20daa5efc2a117bb07041044bdb8c2e01945ecc0ab015a0dba5ebc04900c92dc63d885e10bb22dc25eac021005a07aa5e9c97f17a3185c30a8bcf80e205b25e6c4590a152f2e22c850c86db185c1b5c36d016e0daa5e4c6170c260a942e38bc781720dba1d9c5fb076613942484bc58bf618425e1c1cb039a17d25e0c13506391ac63a186b0977f17f416182ec977b071c0174bbb86aa043c5dc46bb8e8a1aea5dcc5f7058a0ccc1764bb78bf611c4273811109251ce62fd82c5022e0bb2382c7390ba91bd639e86f48c7f18fc38284ba8de71bcc37dc7450e09127e24f86f30e8a1bea5dac61706960d34168824a8d031a04359c73d0d652ece0e8829f04952ec614e8248975f12bc5d6c46b090d2eae25384a101ed2dfe1c78b7e975301d4229838f08450d3e30b8353069d2e9e30b834e8a0711640d784a70a052e961ee860b07b52e8e396867097430f745cfc54b0aa617d25cec351058a0baa5cdc0b5005d071e0e281c70be92e66305845307b92e5e22983da972b01d430988d9172711542114b9188ba02f25c7c4e1087d2e362f185ef09591c2e39f870a971713842214b898c26185c4074b8781b201925c2c3f500c92e0e39f86e6970304140ef802e96ff01d4229841a96fb186c28a4505919e12e446c45018a0a02e42804b7b83d2078c0174b7989d20d6c3154b7789d218aa38bc7430e2d2dd6270862a96e70ffc25f4b71866218425b7c0f502cd2db60ff83290449) (q (ReplayFast.packedGroup 6 0x33c630d85110fdd1b0e39686c29307261c664898299df0324066899683f332c40d481f905fa086410a89ef135a315e66489dd017202ac05b80b10c36185430c8613056e32b42e58a1b0b0628443fac41f18ae108a0fcc1a904aa07e41fec21919cd07e612a87f511ca00cc0d5896119de06a44ab828d128a03240c88057016e33c405386590e8218bc32b873f0c9632c405580b10c2a185c0fc83fd02d605bc03e8cf384a60ac21fec255128a02e405886150c2600ac06e80e70846006448a895907fa05dc03f47f584aa321c10a89490fea313a678c06b00ce253c66e88e499df1854309844d19db2ea44ac4ceb889a029a674c44d1921339e4f782fd12a11fd612a87f51291339614381bf00d6184c32e8695014e08042a285b10b8e2fb451f4ce381c6066c035833905fa05546618a0d0cf51a9e38786a69853172c2e049a78c26185c4d389d700e630a2664c1c319911b3639d86cc99c309f406b8cdd13860a2c4ea8cdf8b960ada66ec06f0c26185c132824c99b70a6466cc5cb0b85335e62480a699ab013413381c303d5334e32c80a698370ce40538c1b02a92e0e0538b8308bd3346053846517072e0c32b4ccf81922612638c6150c2e31c4090807101ba05aa666c9d7067227ba665c073194d3326309861700e6098c1274cc780ae030403e805f198b317c3274cc381c60482660c339046532fe30b81a916e132f6035823282d301c430e861b0c2a185c14a82b10156035c0b48cbb97a2039c0c74cb985260942653c6130c2e329a360c7430d8132de39686a4996b186c30a8caa99671bc436286548ca71a9c38786529963186c3098515110932be4b48cad81ae09ac1584cab8a2a1402627c06f189d32a630e861b0312184c3ad878d1232313e06b826b189d18f631e86f0994f072414d8250994b25ac10c896e99470a541034ca18d6a1a6e399869a97130074021818f02d50cee64b833a8fef0a545f047f58c3a186c05b80ab0fea0ac219dc33b17111fd6135818e8d7f1554106433b8c26185c1b587f513f61fdc160833b0d7e1d143578ca106661f2416b81db111e15bc44e4ca18c26227a3fac5d90bc2184c19183290c221fd232fc65f014d327e4ba825512ad327615f82d899370afc19d4c9984a2277264bcb8906be1fde30987f6992b18642e74c93857e0b5a648cc231421323e508844f1435322e03886130c2e322a646c1a906e5322e127824d005202dc5e84255834e0952643c0710c2a185c6434c8980e2185430b8033006a23f44988c8781ce05f40b546658cca1d043214c8592da160c4bb4c83808e3062282c505115d32062268c5c98ff0c1c1b94c7d843e268263dc0d5183931e62a885c697df02ac0588bee923331e448c88e102e223a248cc17702e6246263cc91d12ca05d44764c778c2e0cc41b54c758a9e171a639c2a51821314e629894303262512638c12101c6037c48c4c6f819e265a636c235180f029c60386a08d3f1cfc34f4c6b8c2a184c5d489e098d31cec3494c678242253a632c211043222da631c211130531863458c5f8e76191262ecba9139d316e02c80a7188604a262cc0d3014d315e1c4844298ab033c06588b298a706540cd896498a31d043264bd38baa2f4c38a4c4f809a0242606cc0d183931363a086a08ec311643b04c498cae1cfc3254c1d80de010c0484c0d8c3a186c60e4bf78c3a186c0218045031918f6053863d0cc1282632d80a68ec318543b04973805209423b0c4a70a1518c630a8613089e2ea44f8425580e22fda116c22d185e07d411582550c6223da1b6c05906d918d606e80e3181a25b2318c9d7018a019c14282a10c2e261c1b5836f062606440d881a9129e27a4624896c84ab08ac1168255185e0a8430b806b05161d841b5836f05ea0c4c0c881b103523134504845112e6031412b863106fe2512318c059051601ac053865b0c6a19bc02c86150c26048400980e30c622ea44bb4c4d91da239448688e9019e0164625c451188d1d86115822d0ec223e2623c0e306d930ee337812091e301640904761851601ac150861713120dac1b780c3062606440d881a912a227dc624896e84ab30bc0fa82a10c3a186c30b86150c260c141b98207016202e40c881b1035200b40dc81c10316108c61d8255131225bc47c89a713ae27dc4f88173097209643b0425580b218b46238c4b0c62095412b88f098970a144c9890312ee28b40678c4982e611446164c478c3a186c0c5861511ee26944b6898713c227a412d817309721d8261dc1ad016207d461d894e845b08b41508c3c988b310c053436d86da029a506c73b0cdd28264ce837f141125ce1428955131a25cc02c80e3019e04845068c438cde1cec32d4c3d838227b62aa820886db0db432e4921924225f40d189429243066c0cf89608f3b160c4ac462d80d201ac4b6422d8542185c116836e87a31cfc335422d845a187430c82a100de18b4139822b0c3602ac0c881b1035a06a43ce806b051624841038209060a27b402180650122062408183d1005d24864d3894912d2260c4de80cf08a230b4037816f02e202440258920985b016460b4bf5814e2fd43204c219752264a506c9551412016422880a68f3b06a40d681b10322185c4eb896d129e27a44c3828500d2038c02c8451019e029c32d86350cde30841b5422d8c3a1864150806f0c5a) (ReplayFast.packedGroup 6 0x253410c89511896258c10a89491992253c30a86131841312e05c80b70c263362610c58319d91fd605b80b10c26185c0dc81bf04a2253a1fec6150c26113c61042a9855207dc3fa874307fa25923a1c1b1131d0ff603487f507fa0aa40c880ab016e015c30b899d043208543a1836b1312260c17a82b719de0a1c6258cf08e87064405580b700ae31544f789ad05620adc6648cad0b96315c12989dd11fa286c14380c108a231b239bc7430e6e17523fac3fd055207dc4b2806905fa0a340c880ab016e015c66186710e5a1a9410c82151312260c15881bf067216c6129823287fb0aa44c241f98c2a185c0fc835f10090d8607180690b610aa608f861705520bd41b5836105fa1fd461d8c5d006600dc47e89ad189e0ff262ec1f712ea038c08f81b30192064402b861b0c2a017c320873f0cd6048c24d8caa98ab02dc05886130c2e06e40df8c989877284c1f68a168feb07dc30b82f506d60bf44ba80e30192064402b816f036e1a2c39d86450cde1fd4091849b14260f9405c83e9141e26861c383da8feb187430d81f7031605bc30b82f506d60bf44ba811f036613ac064805700be00dc10c8c5519cd0d8630b82a905ea0dac4e5835f06c116c60aa86790e821a240db43618c36185c28a88068553032408f81f7032202ac05b805706c216c44b58069198619ac338873f0e5a192c32e8631014e0aa44d08037043e27141588ce104a6322447a42a983ee25ac03480c9015602dc15489c5189e0ac447a82530c9b00cc64446318c2a17b42f086131902274c0d88321139607e464b840118b916c60fb80b9015602dc058861b0c2a1864309864d043216c44b78cb1042a25a466482b70b9625fc3fa8c848b63064410c80c900ae01a466186710e5a197434a85b1042a18c22d8c0570322330c338872d0cd61cfc325864d1876032405580b700ae085415882b704a632bc2d8828f0b9631e2657c069016e02c430986170372001c12888f7191305cc03e45b18cba01a40c880a70d2a02e405b86150c26185c10085450b8e31e42d88879101e054c3c74c7993d633244e04c3b80ae064466186710e5a1a9434a865d00d2032405c80ab016e184c0df8287014e08042a282b10b8e094c11a823319ca16c419c81b1143519360648191015602dc02b8c3b00d2330c338872d0cba1a543528219042a18c466e82b1056e32b412989a5037e0a1c2e58235014e08042d889c08c63064405c80b70c26269c0df8287014e080431885450b8e27e21b0c1f70c3a186c0c58361187601a430e861b03ee062c02b81911876330c10a82190cde1cec33d80e302de02dc326815702aa12e462a89a713ee08a40d88ccc98ab02dc66e8cad137a26940d88ce3135930ee0fb80b704320854657896e8c9b187430d81f7031602dc10c8215184626cc65689f086c307dc0b780c9023e064402b86150c2625ac03480e3198619c4337872d0e76197433d815502ae317403481910bda178425c89d303620c844e58c9706c2100405341f7817202dc05886150c26185c0d481f719fa33fc3268ccf139626144928d091386322c1288253005200b40b5842302de273c0368379138a33d466e872d11ea194403e464d817202dc3098ccb1a2230ec683864c987701ac0368c6a8c9b332c67f8cfd0352064402b864d13ba261c0648c79014e196c62a873b000a30ea63ccccb017202dc309829118f227aa62accfd1996261c06481a913ba33fc0c880ab016e02c402b86150c2e195c32d873f0e76192c337812101ba0de40b589d702de0ac468a825300f919366778cff19fa06a40c880570c9a0014644812105123112326ccef19fe33f40d48191016e02c402b86150c2e19340b5802901ba0484338872d0cba029c144828b0412157c50d464d80ba344c62a81a91a26345c0b7819100ae029c32b8d150e7e19343438257036e262268bc28904fe27ba689c16f0352064405c80b700ae184c6898cef1a2a029c144828b18f2286a68accff19fa064402b86570cb61cfc39d86870cde048406f81b711da321c48e4d1382de193412981688c9b030467f8cfd0352064405c805700fa331c327864d07ca1cec3a0866f0cb2049c053849b05120a2c50d855f07c134466658cff19fa06ac0d48191015602dc05880570c2a185c50c899d13d2032403582891a22029c32b865b0e7e1cec325866f02420de406e800501be27dc0b5893d056205bc643825300fa2432688c1ab0c2a184c687cd0b1a1b2ea45164d0b817202dc309844f18f228fa67fccff03560bd40fb89d3199627a465880b9016e02c430a8613040e00b467d8423147e160c5164cff83ee06a40c880b9016e02c402b86150c26185c67f8ccf139632044928d091386322c1288253005200b40e1816b084626840b789cf00da342c3a0864d00fa23d466e821f1389342e32c8363014d34260fb8cb1017202dc3098c23139e160c63a89d4924b00cc01a88f5190e2492640c6150c263202683c45118f22fb2682c29113d5340e30a8613175226ca680cba914212f8605b8be099ff0bd405b86be99fb07dc6588255129a332c4a78c2312b2160c4b18cfb817202dc67cc61318f131560648c55131133de2288bec99e3172c4cf41f98c2a1fa20fbc1ab03f209540d485ed0bc207dc1908cf099eb1a3433881910162015c30a8617024203740b5816f036d))) (q (ReplayFast.packedGroup 6 0x190411b822d02e6252467a849b1872333c5008903189e08844d94c398172015c1c1800907b60f9402f4c2d82de0aa4665898713b6309e0b988f7189e08844d24bf18cba1cb438686590e821b5435086790c5a064430a861317e205640ab80150d460ce450d8ba9199e2842351c65d0e5a1c343514bf1832202ac05886150c2605bc351880f17de263c5d4817102e6284449888fd0b06012c204842501252fbe30a8617127b0ce4402480f933e286c5f8833904a6056c00982328d4713bc4f446618cc2029a322c3390c26185c407436192c212e44ac42378552064405c80b70c2a184c49e81b1035e08dc3ce86a317de2ea467c8c8f0672309c1b08644984f258c227895897df332c67c89148f3b1e74144828b19f2286a3cecccb13ba33e464446a3846e24f40d781f70552332c3168191017202dc02b86150c26029c32c87410cf21a845d48cf90c661a8c0aa801301c608e43ce89628d4724f411b86330cae1cfc34381b103220ce40db898e8c67196c39d866f03620aa466589dd1922261a11bc93d035e08dc65786330c8b0ff44cf46338552332c48a80a502a2054c0b7822d03ee18b40c880b900ae05c40b98c27089e308c4ac89351206313c5f789b304a600dc0de82330d461cec31986450cde006402f8cf507060f9424d83da922b31ac22789ea846f24f40d882a9199632bc11b85b1991230e211bc93d035e32bc0a9816f03ee0aa4665862d032202ac05880570c2a184c05386570cb2196c39f87410e76190433c86a10daa19bc4e08ba90b62267c3a1899317c2160c2038237084a01ec129809711d916c60a9816f035e06c411681f70552332c316819100ae05c40b985b119860bd448a8c2d0b060df45084c2d83ee0aa4665862d00ae08e464b80071876017a48ac37d143516c648a88e5189e16c24e0c1f70552332c316819100ae029c32d873b0cde02dc4a78cc30d7f0bd435f493d83ee0aa4665862d0322015c30b8cfd1a0e34140d98caf04560a2c053865b0e7619bc49e895512c124f649e82a9199633f40fb8d05036632bc115828b1a0e18b40c886150c2612e45d48993185a256249ec1f70552332c3168d070322015c67e8d05036632bc115828b014e19643a086a10c2a184c0b78153127a054c0b781f70552332c316822d1a0e064402b8cfd1a0a06cc657822b0516029c32c87410d42185430984b91752264c0b88173126a240c6278bef04a62702683c0b9016e18543098cf919ee343a682c2a9199633f40d68d04927b26745d4817102e628b449e890d0b062fbc12982369a0b33fc681c3390c36185c287880697d718543098bea99ff18543098a19175212e45084cfd98d612e44f44c3993ba0a2c50d49559872330a4a4c95511ca313c1108948938307dc1548ccb0c5a08cc11b81bd1382160c6814cfb930e05c449445b1929e23944a48bef037a16c267ac057024533c605c80ab01621854309841f0126240c25c890c99db02ac05b82b099c70aa466581f719c332c4642897e999f160c2054c9183ee0aa4665896d0322015c0d7894f19860d7c1b047798c2a12e43bc4c898512341262bc74313390dee62f86ea845b0aa405c80b706f6315c4f78cf90459315e1548ccb06f6275c0fb896f067202e405b86150c26185c5d489f119f227e4407c583101d2f861448339002a005c0ad840304710dee1548cfb03ee0aa45f0822d06f6332c30a86130e8625d450d89dd1432315c6484be18552332c05c8613016e333c2e1822d18ba0de450d8be1089e32425f0c37f06f207dc4ba82a9199618b40c88057014e087c32d89ad19121cec5f089570cde0bd46614ccf8c32173c657ccfb055132ae32b80a6991326b44fd830917c1317668b828313b930865d4844714593006625896e855302e430980b718ea0aa2326c33910010aa615481ad0c9a2fb65f6828f0522272a5f6c9d5051a286a326ccef055206b461080b70162184c30b864d13aa267c50d8a3f17da27ac12881c3042a27025f6c1f712fe01a40c8805717da029c32c87410d4219e405586150c260ce40df823304a62fc460081588c9b33bc15481ad184207dc30a86130c9a274c50c897d18ba27a419c8c89089e3432644cc5d13d206fc0fb897d00d2064402b86150c26029c32c87410d4208e42c18d0c98bb02dc05886130c2e09444d3c1c3042a26f2326c2a9035a193462e89a7130a272c1bc89c4934f02dc10c8215134d317632681f718ba3292326c1f70c2a184c3268cb112d632245d48c84991307dc4c1ccc9042a25a2326cc5d0c9a261410a89828c9b1144677819100ae01a40538c5d19121974396870d0cae1cfc32580b70162184c30b8cab097227841268cdd04a619344814cab832213ba64cc1730ef1322605c80b701621854309861707ee108c016825118d5317615481ad0c2a184c5d486150c2631741be8c571421317630a86130c2e31744c748038b06200a62ec9930672160c25c880285530aa405b80b10c26185c4a68c5d129e09440e182151291320625683e298bb0aa44a68c5d12c60864625895098bb0aa4610896103ee250c30a86131846256462bc4b918ab160c43c4c21855206bc4a6821912a2312c0fb89430362255c10a89491992253c19c87f500d20a344a280c90322015c61089630c2a184c11c86a10e822ea432c8959089e029a610c1af0552) (q (ReplayFast.packedGroup 6 0x8b415481f709de30b44018c731431200e665879d82a207dc63986150c26185c4f48a3f17520ce44018a2c89df01a402b822d05520a543ce80a70cba1cb4386815109dd08b6154829503ee185c1b7822c98230aa40fb829518212dc630a8617100908b61168459136d08b61548ccb08b6054430a861316e2277450d8ba904592dc61548ccb08b616c40348057014e1974396870d02a2185430b84ef127a11644f449b7833a067c50c42a983ee185c5b882a9136e284a51dc1730ef126de15481510c2a185c4e88805067227946648215136d26b6373846489e71d0436a42a9855207dc30d861509e630ea4aac073052602f231ac075083d13ce22c82a982a201a402b86150c260aa431a84f31432272c0cf8ba91422336c5f68a1b014e19643a086790daa26b461c46358c2a184c2248c2089e70aa466d8bed0c2618545d48069033a015c05381510c2e18d41f684f3127a28ea279c3e500d2067402b80a70cba1cb4386815107060f6c24d84f28c6b19643a086790cae1cfc320819d02a201a402b89551a260ce431a815a9a27184c30a8ba914771974396870d0cb21d0436a819d02a201a451d4d118c26185c039824d18ab0abc05e42a982a201a402b86150c2602d405d8445055228640cf8ba908b628445f68a1b014e195c32c873f0e82192c36a8c390012344462a89dc9a23184c30b83fb049a23f41298429010130e6667840513ba10a41fd88fc935b184c30a8ba914220544034861b0c320e0c00a838502ae283c10a816f135a0fbc2a08055189e10fc1e342a9888a054403480570c2a184c30b819d08b62fb405386590cba1d0439686d50e1a2ea4154893d147713bc51689e9080a0fec214890c8553015c0a8845b088a01a40ce8bed014e19643a086790cba1cb43868c3905520fb41f2865b0e761a4c1c18015002e056c51d849b07be15141af82009477067422284f389e628ea61cc19d088a13bc4e942a98c2618545d4865d0e5a1c3432c87410daa0674222815112aa30e42778445017602d40a88069055130e632c87410daa19e40ce8445015e02d40a8806917d630e42028339084a109c2148159144a24440b7804f01250aa61548a2d199e27a24aac6570e7e19044aa4833885220ca687c9d1043227ca686c0a71886048a684c21913dd336e3098cda9a0f053c30b819318a6263c682c31306e533d630a861319c701d42114cdd85fa330e2c187d2995f0a5405e4ca787d2117a648c0750c2a184c2118389083e186414a80bd01ae2e2a647cc2d145e112c514462f833a01a43174c79815e02ec158495580ae255263ac45d146d05460a881f718e7186c623c615187f116461dc5150a0d30e64f58073194e275410a8c78985b0a8c67c4c27938608644eb492185060a344e249158c260a7c63a480f8c2a11745be85068c5f038c17e8c5a82a318543098ba9122a05440668a3287f70a4c66e4151901e245451f8a2d089e01a40a781f700ae185c0a88a190c5e27a414583fb13a60a841b982f506262484623836087f724541fd8bf383ee2fca317c1f70c2e18e20a8c80f122a28fc0a88ccb0c8a27a20a8c80f122a28fc2278069033a015c14880a70cb21d0435089d302a227a42c18339037e08e20a8c91513a6203c51f844f00d2067402b8291014e05441fdc21913ed054603986590e8218bc32b873f0c96245403480570c26185c1498cdd049a09444868253037200cc4ed807d07f6054400c4bf18712035c2214a1b8456286a48ac6130c2a2ea448a49db8066020248ac4b9122a2fc450882a1052e269a48ac4b903ee185c4ed891497e312e44edc37d1325203e4ed880f05320a8c4fb821913a52f863098c748553184c30b8ca70551276e40782a3053212e430a86131752269a4e0c6e708c1269e4f889498432273a48ac36f1421203e309845b18e918d6002805e8c6707dc63942a984a2269c4e942378a8a116c2e341f799de0aa405c80b70c2a184c0fb8ba919f2338a116cc55142107de11b81f70552332c3168191017202dc02b86150c26185c11681b1035e1e746578635175218cc40786790e8219644a480a6901f055c0ac80e30672255a319c0b701720aa40d8879d03ee332c316819100ae245431980a68c6b32bc11681b1046e185430986170c6a203c5d48949927a323a407c635195e02dc05c82a9045a06c43ce81af046e07dc665862d032202ac02b86150c26029c32b86590e7e1d0432086790d421b544078ba91292038c0ad8339142230ec66789558012017a4a4c95712b22f846674635995e02dc05c82a9045a06c43ce81af199624544e0422d846e07dc1548ccb0c5a064405c80b700ae185c65789490f3a06b4115828b129e18d411681570cf61cec3378954845b0aa46658949195e02dc05c879d04560a2c4c3822d187e276c0b78c26929332bc1548d07046e07dc665862d0322015c30a8613014e19643a086790daa2fc461f81ad045625240ab801501c6253c5d48c38929307dc1548ccb0c5a064402b80a70cb21d0436a8237045a18543098c2d1752252400a80e31873333c4ac49498c2618545d4822d185a07dc1548ccb0c5a064402b80a70cb61cec33786590e821b5432b873f0c8208dc4a489451326333c091849b187125263098615175205bc0fb82a9199618b40c88057014e196c39d866f0cb21d0436a86570e7e) (ReplayFast.packedGroup 6 0x1e4129816f01222442494c64513a9249606586130c2e22ec4558cdd11b91d5e4b98ce10bda1784116832113ba270c4a782fd18e61d5a437cb8508711d5e30a8cfd0fd108b6116897319c21d843ab8a1119fe203e50d85830f2f186c30a86130a2221ba3abc7611a063382326c61b0a221932334c6691a062842334c61b0a2219a450c86a38c8a28fa334c6150c2612e43268a1b0b0621ba326c6150c2e1932331ca2901a2264a277ca1301a2263a211c0cb11660344469422d93c208b44f5844f1386016c4b6822b0c5a261c211876113d6113c4f484b90d45108e05380d113c908b614c80cb117e03644b689e10c36185422d880f017a14444f484b90ead08ae1158289050e272a115c93d13b907de4e782f71401054639686688197308c065815103ee2fea0a8ccb102a2032c116829d054a20141158c270b062522116c61703ee0dbc065415197e6032e30a8613084634040a88423193e25d430a861700e207dc0b680dd005208b40658cb100da13bc4e58ccb13ba107c2c18a1b05461e5c33181a314321174616466380ae198c0534797888a30b2331c0570cb61cec3378c3489df08b468484238c2a184c5d48cb10cc6108c66584ef04aa28dc3318423199613bc30a861700e207dc0b680e701ba00ac014822d0196095464480570f2e256449a89e1006a01ac49280a7088a323a492c0570cae196c39f873b0c8219bc02f812302420f9424d82f512491e5e3318423199613bc30a861700e207dc0b680e701ba00ac014822d01960954644805700da1e5c4be80a68f2f32c4665891500ae195c32d873f0e76190433787970b0624a4633803505ea017c09183e509362496103880381760f6a3cbc65b0e7619bc32b873f0c82015c4a0803500be048c1f2849b0aaa0f7a211c22d084609543cb822d134e198c5f6822d084601c412a80cb0c2a185c0fb816d005203744018983124a25f62278c24924b322c129806d0c2a185c03881f702da0374607816f0196095402b80a70cae196c39f873b0c9619bc4be8219124a01f447a826718f925f602b895112fa27124c1c6150c2e01c40fb816d01ce03740158c0f02de09546108a248c6706843198761128524565168962900b27c44eb858313f1200e309861701760944402466388b630b4116842304aa198c3cbc1a1032e2512331c22d08b6108c038825503ee032c30a861702da2f8414f80dd1242015c331850b0936200c4e1894d139e01ac09186710e5a19743cb80a69007116c30a81f70cc6142c24d822d084601c412a80cb0c2e05b406e8921043227c4673895100da316c22389f28f2f08b42238d0e8cc708b422d842300e209540fb86150c2e05b4015854f0bc217ac640442382a23292065c0c90196262220fcd1718ba275a116ccb10c2a184c4b9822d1436107c2c18d00883f08b4401829313b908b64b981f70c36185430c8613045a198c6658295122a13bc03a841f08462fc465746638c2a184c5d4897317da08b465881f700ae18542f685e10c2e260c0388255181e05b448a832102de00ac06e80e705261e5c285849b144a28f42c189cf12b224d40df82fd006a28ac092866b0ce21cfc39686630d2a03fc10084850a8a2fac50f4a3d84aa27844a781a11841289602b8963128227ac4ea81a105fa00d40df8c11147a19ac338873f0e5a198c34a80ff040212142a28a2517d70fbc1ee47978526185c12a8151196218cc5f58c2118d6273c4ac82fd0faa08bc3cb82ad0ff1308630a861700e207dc0b680dd04aa32c402b806d089e160c4e1894f05fa0484338872d0cba029c064898697d7054431986150c2e01c40fb816d01ba095402b89eb147e30440358cf70ce21cb432e8beb014d260e0a8896b130613ba5f5c0c9133d245630e861b0c2a185c48a44ef82a23382116ccb10c2a184c5f58c21199613bc11689e4984305445f58c210c6602ec05a897303ee1854309861717da25e412a816d005203741288ba919de2012610c0bb016a054465881f70c2a184c30b8c7508aa25e4514816d0b0600a412889e497d702ec05a897302a207dc30a861708b218cc6108ccb19122fac0b6802913d930860a884590c6625cc5f680cd017602d40fb86150c26185c5f5825502da00a406e8251175220162228cb100ae201403580a70cb61cec3378c110b06273c4be89589823015c4b1897d13a9201622280bb016a015c40289c3129e01b417e80a71886319a5f5c0cd088a02ec05a81511962015c30a86130c2e25fc5d48c8512ee33241fd824d00da25a44748253014e00dc2148c49010128de0d0896312b228b62c1894e92fb0bf409049738c260a6422d8cd8927b0a344e1491580e2303c0b680e7017a035c0c7480382a207dc30a86130c2e25d44ee8071100520160a881f70c2a184c30b897713c2200e4b9816c8c6706840d2896104aa25f20a8ccef02a108b62c1822c8553116c05e422d975228a20a8c151055208b430c85cf0c2a21ea154c63305521e7622d8c2c85530aa43ce821913951e760a886150c2e24f4154845b122a1e72154c22d02a2185430b845b122a0aa23cec21913850aa66668804845b07dc1548ccb052a08b4222880319f233dc3ce8a1b089e28b23ceccf70f3928b630a8a33145232442834803888a112c2238c2d17d513be22d8a36845b0aa414a81f7045a0674683422d9822)))) (q (q (ReplayFast.packedGroup 6 0x332c4f0819d0b620a5431687431452198c22580a70cd21d5a0d9c059036625623abc0d9052a19643a086a119e63302334cccb13c2032c46781b9037a08244d9804711f9191600c837d0cd219123a6c02107b919a614a866913d91d0e06c8295056d191666580cb11ba191445f463787fa265c06388ec87fb0344061890682b3006466581591422277450c84b90f3a203a0acc0191996056468189e082b326dc00c8295199618b41be886f01b20adc6658159008e070447e820882b318dc1fe899d01a2111c0ac4637946619344f241598c36144464486130c2e05641fe8a3f13d20ce42c181bd0e9a18be603823887fb186c2888615070312e4438437d8f3a00620acc6150c2e26944de83390e8500660ac801912ea25bc1bc8964836706bc3b0415982b200640d942a9853e171a0fbc04700c906ce4c7838113dd056600c88f702b202dc05880190366184c30b81f7035e0aa4126876304ce0df44c28c6313110aa62f685e10642184c30b82a906f226144c3899f128a0bf431b42a9900a325a0fbc019019607dc3ea88c082b3006447b80190366186c30a81590eae07dc1548379130a30ec03986130c2e02ec126826718c50aa649086150ec602ec285849b06f226144cf83fd11da03143178761128907de0fb82a90ef3035461b41f786f2187430d818b0f32267425c877903ee050448c4799819622cc41988d88eaf032c30d861511821d5c61f89f68ec701cc30e86190c26185c615824c8eaf17b42f087d282b3186c62381588553032c3b14159803223e43cc87711242056432689d2836706cc30b829f0c2601cc12881c300320aa44e789f1042226ca154c0190c2606cc039829f0c2e09440e1801f055202ac05c85c70b861d5c47e89028eaf007c06588fd11810aa630c861d0c2601cc14f8617049a09440e1827b01960aa422e80bd01aa240c46042a98eae240c06a82a89207032c63288ba8eaf186c30a89f70972144443841b3803223dc30981b3017202dc2e185c7015600643ab89030ee11d5e2f685e1036602ac05c8613016e171c2e1890d035e1d5a486c0190ee21e64481c04311fb15ac03248f980321a8a0d9c019036623de4f88379132523d632e80a68fab17b42f089f70fa712e40fb81f90f9f04fc19047998c3a186c30c827703161a8c19c87cf0f3212e43e8c37913391e6630a86170f320de412b88ec8f9f185430b898911f227dc0b984b90ed51dc606588c10ec70de445941b38366006433cc9c506f22612119c44718b107de2f685e1063207e20d9c01903ee248430d86150ec606cc0acc0d500b6067403486a3067206fc3e786590e8219e4350823304a630743b8816f02b2055407183608f9f1e5c4f989971466033c6754797888e029c06980d113111dc606a8c0c8ec7187400c861b0c2a186421f818b03661d8a3abc3210ead1d8e30d86150c2e144435183390fa21d0e25c88008d47275c1bc898683ef032c45f83390c3618543cb81b388ba30ea00cc6130c2e006405880b7032206cc4ba897712d601b402d828d03ee33844bf8cc907f60934227896911d2094c01e840300f2030c4b24403885225e20fbc2a7180106ce00c80b70162032c309861703ee23240d987d313b906ce00c81f714221f3c50d8583080606cc3a180cb119202ac61b86339426284430e861b0c32184c47e843f031610a40b98770880706bc201422d808602ac058861b0c321d8a0fbc019016e02c406585ed0bc2184c30b822d119e273c0fb832112b20bf431987d313c118ce30b83390fa907de11680cb119e006430e861b0262264c319833913c20fec481818b027e05cc0fb87668c67032c46786170faa04fc0fb422d8c2e006405b8613016218cc128824d04a60fec66487cf00d206441164633803217b42f086a306421f3c31980ab186e1d5a116c669045921be065861d0c36141446c88b317de22fc1fd818b106728ec45246a3803206bc3e780b70162184c30b88330d461f4e33482508d471f4c351864d89721932419c61b0a22032c30a850510e11f3e62580188ec721bc04947578c3a186c30c8617087e062c3b183390eae20cc17e89d1130a1f3c47a48338c2e25144ae87cf11c91d8e4f28987138623dc4a7842902e60bf43b147d38c36144430a8cfd10e11f4630b890d133a28cc3e7c17308521da23cbc61b0a22032c30a86170a0a20023abc6150c26185c3e987d107fe1f3a3a5c61b0a2218544f288f719fa20ca3a4c141031118de19c8cc28c67032c45f83391249006606586130c2e0064039829304a218cc33488ae8c67185c00c861300e60a4c12880cb0c6619a4464463380d218cc30b80190c2601cc1498251049a094c1fd8cc9033a18dc334c0d9003e306231bc0cb119e08b606588dd089e22ec02d822c8c67006422d8613052634442e1422d819622ec46988b7114a0a3401e8429018e01e666b80808033006403c863312e901e60ce819b136e1d844ab40198c5a186c30a822d12e633843ab80191422286c2c180791876100e67f879680f3116433440198bda17841908617067200644e7895905fa1f5200cc5ed0bc20c841158339124a036400c892905fa19144b140198672185430986170e921d2c3e887d3080212e448a85830806038c4ea8a3f08b206fc285849b0c5e04a4338866f0e5a1cec31b86a50cf6006411981550062) (q (ReplayFast.packedGroup 6 0x5c30b801906d5020e36286dc8033185c00b82970bc217b400c831d035a0dba00cc2f5002e0a5c036861d0c36184c30b8bfd06de314c0d880190106029c66483fb03ea062c129815918ee050448c878c814f0bd40418617002e0a5c1b780ab01622ff430e861b0bda17a430c85eb014e05b40218cad00ca05040e9818901ee00bc04983a9087105b630b8017052e0dbc05582b10c3a186413c8c77028232a2053c2f50106005c30b829706de06c406586150c26141443c40838032005c30b829706de06c40588bfd18a60e04036835d0c3a186c0538cc907f607d417d818b04a6007c0ac8233028231c448c866b0cde1cfc39d864b0cf6020c4b28c3118ad020e129806d02da23a4201808282db01b4071815719e20ffc041c0c30105056606588af1166141445b88a501c600f40b980c300fa055c32581218e7e19da053c0170c2e0a5c1b781b101622ff46298121014e0564143823112d6274c25c8b7082b3005c30b829706de06c430d861912da05b421f874a814f185c00b829706de2ff462980b1024200640d8806d06ba05640b68637014e259462b899711da0504071844d097210a448c86d882db185c00b829706de187430d87490459029e05c8c530702187430d818b07fa050463886710e5a19746728631014d056630e861b0c2a25b44f484b90282143c0c48cfb0eed048606588bb117e0a1c2c1815911b9006600b8617052e0dbc0d880b917fa314c1c086150c2625344a189450fea25841b0844d0242006443c4121802e2ff430b829706de06c44a18361128a187430d861507f6062c64c88e4803301b4309894f122a0a1c2e3895d0a8a03445ff8200802f005c0908019142227c41ba8a008033005c0908019131e27ec1bf89ee8033006400b81210802053c2f685e104aa0c6c19d823702da2f440d5822b05f213bc4c6416d84aa05b2200c019024209542d882338c36186421f416d81ce051a090c0170032053c06581211996107c0b68c9f119228444c789ef00b206540a0806d019e24c406f8a17046606ac50c862d0bb108ce00c814f193e263c00b89ef1422065402c8ccb083e08cc607416d802e23dc00b81211996107c00c8771028208ac02c81a102da06ac31684ef123a266c4ce80df093a1002277c5e104aa17ac256861b0a1e0de4277462d889a342a277c9f513ee1274434416d8032005c30e8ccb083e1dc411581a100b201c430d86150c2e303c0b6818f01ba035431684ef0c66100620081228c67266c24d849d196a2672316c445017a0a8c4be44ef845606841bc801900b2005c665841f029e24ac3ce880506760bd40b484018ce21cb432e84ee8457005c11580188243005c00c8255029e032c1c08121193e232450889cb131e27bc0ca814100da033c140893101be285c2008c0f0356286467485d9893a3432200c98f13960a040ca8381046705bc50981f9819e01b460a82328243005c47b801904aa17b42f08321002e07e4490814f06760e0403684010456068409080ab017e176405341218032005c12a85ed0bc20c840fc814f067610043b881410c660ffc03283e504aa0e04490822b034213bc32b873f0dce048406f892b1272117c067891c8bb309541c080710c2a185c0b680dd024113be0368797014e31bc4f941218342196c39d866f02420bf433c422b84aa25141bc895082d3037c09040178456332c00c82550c3a17b42f08619002e28440b4814f193e032c464863301b2050449880df00ca0f944c781951996277450984ef088e176419d85830f3a286a2ecc05905ea0484335873f135905a618d81690fee18b200bc01701b2193400c444180560f2a00bc22b0032032c467879d11ba032c66588bf0b06113c144825511560164459819700da0a544698423014e19643a086a10daa05a41298235002e06f420388b7085232b445242fb8c26185c65c4237888207e2115c019046e284406588c91396053c64f82550bda178419080710c3a186c2ec86150c26185c11583fb052609440148bd102d606ac0c7814113f6184428782fb0fd908ae06588c90c66036403283e500da263c0a78c9f032a09541c0822b142613bc22380a70cae1cfc373844708c908de00c82550bda1784190823701b2193660c8633808a18ca322c3f3170d18ce038861d0c36185430b8b888c5b09e42d8cc87028d11061ff87de87eb0a6466f438180b2016c4a64237829e0cec12a80710196185445d88cf116622ac02d828d00da065c17e815911ba113c2c188bf191633241fd8253116e2294061803d00f20ffc3f4415980da016c06586130c2e0a644698423088e029c32d873b0d26056410081b9037e094445f41598532184c11b40198032332c0ac879d19c106ce14a86130aa230a20acc1b31422006466589dd02b20e0450d8583131e27bc06588c90c3a186c30a86190c26185c2e7880d10ee0dfc0a989fb0e921e2a1c0c61b0c2a30b422e8511070228620d9c159036623da1bec1c103dd06ce00c81590ee2332c351833903660df460c861b0c2a02ac0578c3a86fb1a8c32687d113ed06ce30d86150c32184c30b804500862fdc024891908821dac3b683ff0ed105660ac8a110032332c4ee837d1436160c06588c901b2263c30d86190c26284c319804300ca0fd428a8439141e109c41b415982b219140d980cb119e036400c837d145e) (ReplayFast.packedGroup 6 0x17d40e88ba693df01ac13f865e93d70e1c5f549e981c626924f2c41d19c6136c4b749e180da113436349dd884e10b456249db81ae099404a49d796be0fa45b149d588b60f824e9c29304c6070c12449d188f212941c985f4925711dc49549cf8a3214e24e5c429084e2a4a354c033085201fa337c66f0d5127162af820e8e53010439449c380e60a7405e49bd97522dfc2cf85928ccb0fac242866500bd26de1a1836a9367037c0718a82935b0a5c1b846658cca03fa4d3c0f3179d269602c8d0c933f0154017499d8a4e266e30685f4932f150c2d485ab0131264e05d80af0412007c032498f834e03b409c498d88b20f821e6c453079926260ca8c45024d0cbe161835905d90ae6304832f0b610ace15c80ad0565261e274808f031d261619982ec9307137c28a497f8a2e14d24bcc6710e29143e271850e92ef043c176497589be18aa4b9c4df092125be23b84ce92db039c0b2496b853a0dc24b4c473092125962cd862a879b0e3c1ee43c3878600841e649638d720b5a4b0c5f10a85257627a850c8e0f0ccc2d8467d8e0e19f4217495989b211cc2494957858a2e9a4a8c60f0635253e1db894d88e212524a4c4710925251616182ee9287183c09a831a9283090c1a7493d8a3e164249cc4db082a133249ac4dd125524c63078135095924ae0af84ce9253148c290802e924b11cc2664921855a315248ec3530c552466088849282f703f40bd49158486164a488c243069124360e1824a920f14642c344bf88da12fa481c29d068a32320f5c01d03d523f626d84d291f3013c049436586720d9247bc63519c60e245c548ed85ce01440f848e991da066c47448ed91da2b940d18afe91db06840ce81a515cd23a60cf819d15d9239601d8059018623740b483d10c9523760bb807c91b317f42fc81f091a714942c848cf8086024a464c4fd08ee1332462c1a701da0592460c4c90a091d2e03e874b036d22fe07982c502c922ee06c88b780922e12459c1a105fa23c2457c47709ae13d426648ab870e129c116438d850e06fc1c648a5818e00fc21680808e8316743a0487982ca302407a84cc845714b4115455d805603a407583e30aaf155c2ae85f490ef14bc2fa486f87260e442fa483780d60a2460d483386b20baa317c06b05120ce4317480f89c210e2406c46d0975201616182ea8feb11641f147df88921b1a3eac29705611f4e2cf85968fa3129c284479d835a0a5c63f477186de0dc41aa87708f33011460c479787e60f723c6c2990b960ad20aac339033a05523c5c3710ee30b2c5d3476d83621d123b5c47107651da62dc80bc8ec7039409c47618a8a0f723abc1b700fe1d2e62886888e9311743924745854a2e423a1c459094e0f823a0c51f0b2d1cfe333864e8e7b166c2cb473b885a01fa39cc4e509251cd61f783da8e67048c60582008e6302b405583708e5f00b41e3472d8bee18aa394c48501fd1c9615285c48e0b094c382472189ca18aa38dc45b0e330e1c1ee4713893615141f145d58baa1aba13ac5a104e509c613a862704e11c461c383ef07911c3e1c383c88e1b168413b438d80fa194c11a438b871a0e2c2fa47098d761aba382c16f01210c7e5068636862f0c5c2f3831e80f3019c03c4703973212b2380c11317011bde0358cc08de3033465346e388921192370c06d199d1b760338cc682d306540b446d980ce276a36ac6151729017e02b805e82ab01a40aa408180ce020211ac06b0469055e034815682b701a40ad407d80ce01f2203c06d080d080602d820082530164094412380b2048a092c0590249049e02c8126880b01b4202440980da102203fc06700fd08e60358238881701b420546d38e7a1c12368c73d0e311b2e39d87008ccf1cec33346c78e7e32aa362c73f0da51ae636386b88d5b1b1c356469d8d8e1a72342c6c70d091a8e38987088d431c4c37b46938e261b8a341c7130d051a3639987288cfb1ccc37046798e661c6a2eac7450ba919de3a287248ce31d14390466f8d8a1cc2335c6c50e2119a636287028cc71b14378465d8d8a1b4232dc70f0e5d1966396870c8caf1cb4346464d8e821b2a2eac7350ba918de0718059172518ce3038bc48c630d445dc462d86a21ce2308c073176517660398bb0883701d420d409980de026204ac06f01290bbe2fe82ee85e317f4178441d80ea1072210c0750841164e309859284a301cc128424980e60922125c07304950936039824c849f01cc127434b8c2e0d2a249c5fb0925133e30a84ce8b2f184c2cb44d18c2a1342269c61509a5133630a84cc812701bc049409180de024204bc06f012d150e2fc8542893317ec24c44958bf61252248c5fb0921125e2fd84968b2b184c2ca45998c2616622c8c6130b210bb62fe82ec85e717f417942eb8bfa0baa2d8c5f70c210d3630b834c8693185c1a4450580e22dba0b3c07102cd0596038816482d701c40b544d58c2a135200cc3f7003113be2fe8b9c883f0e3c5cb4403808e2e1a200c0cb11b90ff606588d287f7032c46743a9819623121c0c0cb11810d8606588be8677032c45d42fb819622da17cc0cb116508de06588aa8467032c4524231819622ba116c45907b508ae295802e830f167c3154185830e18a40c241f58b5a09ca0b6c5ad0871029e034815b014e08e20acc5070a1211dc26940a7996e19f200cc017197e))) (q (q (ReplayFast.packedGroup 6 0x1a4c56649078b5e173a372c04d01311b7e28688808d0b03f421786df0dca1bd4342848902f611a40a784ce8e4f312c1aa815f03151c2626785dd0c55097e0ee807b04bd14be2a18571078913160268092872f0d4c30b8ca518ea0e5c262872d098e0d345d382d105961c2429783708e1302ac05c841d0042024c13c856f03e113164308ca5113e31d426246b385fe1c2451d44c591161f3465c85f9098a174e07e8792898b211444983a103b62aa416ec71d0e3e1ae435084c505b914be05680bb055a107413b8021012513162e98488872f0e5c43085f7197221521cbcc7506a6185c65885f70e5a32e426284c70ade22143e187830ad203f41fb82291102241c39386b3047e0e5c2978c730fdd14be11f823b05962e5c1b48c86872f0e5c2974cb19962222a65cc4d7123932de23f8163099d32d60ed897e9963135c2864caf8c2e0b2c4ce4c59871e316263ac4dd02be31d2652c3530c2e136c652478b82ce1e2a655c2cb06d20d22654c2a50b9d247630b891c994f02e41b846d18e4e1b445664ca58c5617dc286888a993f13842864c9985260942346c68d120d325e01081f0992711e40174c918912323e350871c991b115c14f8251005a338a644c1a701da059a643c5f70c2e17d45c9860906e1321601782d3190311ec2fa4c7f88da12fc379848698fb034c5c149d793ae29ea63bc5d70c551d8e22b85ce8da71d8c0a545878da61c9c2c34baf873e2eba63ac4cf0bba185448e4c73864a28ea1dfc3bf18e3079c2a14c6f853e173a4c4c059131131ae0e4829b04a1319e073811c98cb06a405e46db889e1b6a3a5c0c30e9520de0ce88368c5f0674317410180820402615c0cd1855236630f88d898c703240db4c5d889213c21b2c28906c9157622d855c8e8b01bc3a24c158b4230525ffc03d17fd2ec610d8bb096df067c5b74ad98bf62b6239dc0c70e75237601d88dc8def0a2437b46e381a21b8a370c44f0dc11b7601986dc98af137462b430183960c0260ec447183930460d58c0c92ef0d644bb4c0181ae30425c4c03b180108f62d0823c938b06b45c4492b8546271236cc4dd125505a602c81688dab030436c40cb81961b52623c6150c2e05ac0158613181202e467181a9002d24f61628c468bc7167449e44c9835613222a6c54d0bc52abe1ab8aae865f043c1974aed80862bb2460c1ab118118462c58610945b185c5164c4b9896025400f8021049602ec20e4c5988a6107262bc15f09a1189e313862502be315626785f3174d314e312850c989702b4057824b005a1072624c45d053e02f2623c3510691311614a820c8d331c5c34c4101890a0402621c029003a07c2137c29501ae09ba180c301041530fe0e0820a987717cc18e4c39858a0d441a547638ec6053261bc45d186b06c42834af3837e2bca57cc05102392aa61d089ce941f2aa45078af89863183c30683de985b183c253831c979b12845e644c981ea13223a2c0d50e8930ae1f68464919f03544674c29838607ba613c1ab12d901e6063844b00f130962fa838b184314a40174c1d870a109c2024c1b8a9e2e2a5cec35717392fee15885a7056d1706271835b17f516fe2df80bb0b81305612182728bc7178c2ed85e90bde2f0c14a8208982309940278090892f139424b4c0f88da121a606c4cb02cd27be0ca80cf13491a9e65e86a713dd240e17a8902955305dc0b88aa8981725641e24c0789b610fa137c26f056130060bb80c300fd0c8630783208e7f00ec061873e97ff096c040463d8c7a118a5feca3d0a752fee2d3862a803300641fd46b18d620b7a526c4e512911cfe0bb873e94970bf4146898894930d541b749e9833627a2522c1db1925290e5218a4b148205cc5244a43948629140ba8a4c948705dc0b88a4297ef077429d473f80fe1cfc07f4bf3884a0f2a5f8c5170a652fbe2d5862a97db182419885b097d7084410a8a7297c30af40ed851712fe18045e94bd18c1216c24c3c35b130d2f161a8862a9773098c1584bb389ba18aa5d8c219042a2c625cec5ab03ca25864b082ea91b3188c46c4b998c1e21ba5cbc25104962e561658b9386a60d2a5c8cb9b07b92e2e22d83dc97130a846824b87815e02b42e34b85886a2e061c4841a899313245e74b779786081a36dc4070b66196c36d4b7186aa2dda5b7c4b902b52c26054838900a600ba57fc4cb16fd2bce1438200919303c42518138881f136c20788c895db03540324ae78bea115c2c4839708392b96104802501792b662388ad78c1e17d2566c5190a650cbe196832e8d271a4c38e423d8a3e08f42c94441803a1102565c1d905560982562c04f0131258e5938b330b062cea29ac5190a6a258c38f4aaf80de01cc2d581e504f12a9e2cb85990b361712551cad7159605cc5474a3f8a6a28f633c86b494770af416c4a3789be2522519c07500de10fa517c5190a6928b605980b100ea0dcc00b4a2b8be20bc2509c07500e213645094a2987fe161a509c47309a5236646c8278942307644bf49fb93f62bf215ac2b514222b640ba8aae8d831b0435e42b594262bca136c26d0569289603a8071143f11dc2694a198066017c66286d8942f05dc0b88aa694272b340bb8aa2942305c40b98a90941f05d455a4a018c0e16c24fdcabd02e62c224fcc29b039208224fbc29517b927d6027809493e7073c0e885f493e3) (ReplayFast.packedGroup 6 0x34326a0c3e90072017a69fc06913d134f60238bbc9a771c5c29d4d3981fa327269bc3570c5534d602983c4859304ec09c82c905d934ce09b8d319a0612b2697cce119f52c3606a809486eb0dd45a4837f161934b661986429a570c64098836e9a5311b42444d2783620dba661c5231a210576017815d1985335e3078cd69a4b09e413d82ad04a104260f481089a4707045da4d218586267268fc5bb1a2a173a12ec22f04b925be27a896e9a3b185c1aa88f69a3716dc2c94c818c163202688c5a31a2134661ac810f031d345e0d8834a95af11dc56b4cbb8c5632ec0c54d1585260a642c9478d970e1e3239dc03f0e75093e0e1824e9a270b141764bcf83522f3a0f5c02903d5344600f802d0a5d343e091800f0d8d343606f81229a17035c6794d098b0608d267accf5002d336e1ca841a909717e442585f919f6336a5a3ca7b168e086459b48478156211a084c3590211254609a8bb512a20a841044d0782fa0532682c2a50b8d340e22c83dc99fb33f43d84d0190260d7c3fd484b85862b5a3e4c46f0f92212a67fc88f111504265bd8cf702112e3e3068ce10be9042608482ec8db7160c36d4935971e24d2112c1d7044933f644f822f102533ee3078c8099f3165c2dd824899ef0b1c164802e99c30b346704cf3970e173a678c1af029533ae19a812d0289315627d8510971f31545c74ce1859e00ba662c2a304112f265e48016994b0cac3e04c55843e08445304c2186561f325e0c60f08f60b3c2fa4bbb89c6222a5dac60f17812ec608782f2961717cc18c4b0796ae2d1c1bc8b0a86eb0dd41bb8b06971f2cac5d88a6c964303a407585f496331684309862a90231fe41af88108c5f06fc317477186b6147c2d082430b262c640af84dd18aa0d3415281b10ee12c66652851f0b42090c5bf859694af16841ad861311ed1ece19583290f6523de271862a881b2e3c47b840d0d2d28963318460831b06345b949f1870e0f7a49aca571622086458c48178742205a045c08b111f138c28a4847815e142a40bc39f102d11be236846f108d21c627384928d1b0ffc34648698c1617d4293c52718411e96294802e8e5b01541e3802d03dd1b66331868e8117022c44546d188f22672353ccb308bd18fe368829c8b0b09fc35344bb8b4a1e3a19ec60310d1063667589ce82b3323c554408b99c222046708585177605640458885111221c43e1857503b60634273863e831b20e4444888510aa0f0c23683a107fe273c38a86fb097613ac19e83a107fe07b45904159977616140c6888517da056231fc63306461cb22eac63f0e2916161aa861709d21614444418d8116063227ec8f50cb213b20acc8710f4a14643f788690f86077415e846f0c061754639408b8db2057c27e84dd09fe185c0ac83550bee11dc0af8607126a13745128c5909ba057c1aa8411011632fa3cac1db0f291cb66588949073203e4447472799a613cc60e45858b4a1cb214ec5190b09063626e815f06aa06342f9829d174e007c3938bb50a1202bc04a818a926b185c4f8829c8e4f13740af872709a1063626e815f06aa24d42698bb519890436356871e81170434045818c8d331a64113454783fe151a566c489191e2b32677c1dd190d33ae37d871499d321bc1f14c0f8742303c673cc8f0a753386670888a99cb12b422c850699c315bc44446118c2e184266ec0af0a11336e23c8b7a99b3115431a4cd788f217d2625c2bd03ae312a4b5cba712d60d2a5e8c88b06622f444454ccf88aa1072666c1c319790c8609a8320999711b45b94cc9826a20824cdc5f90a3a266a663c3af0a852ed60588bb4998b11542844853997e0d22410c853104212bc4334cc386960d340398cbe998301c4039834c997f0b44169802e997b0a4c1254611869218442fa4cb981fe30140db4cb7866a050a16bc1d705ad32c623884909957116c1ed4bb5816e06c45da4ca58bf216a43c74c258c2e00bc1688c2488430e2421043b3809602421cbc5a712390cf65d48c59072e329423984d9099e17ec30b85a50c560cf465b80750766181424883bd18490ece1cb847307660f324b4c4d912d10eee1dd84908a53183429485f48dbf0b2c36f80e7174d0a765d3834b053a092a652c3971116137c2864c7f8be20d22629c38900a60f1a5b8c60b0be9223e63a89ce90c71a6411248438c52138c0b38ba685bb0e8416e47c988d6218a3d5c3a118fd1e3e30b8b708a1f143c3c9478b83aa01dc11482788dbf0b2c5d38cab02cd1a1630385f4872f0e5c5d4462782ce1e2c1a64397872e189c62988548c4f0e5c2d285a707ee189c36f878f0b4a18943e487ab111e1a14421488f8b46223a3d5c5a70f551b7e1cb85a70b4a189c6588ca519721b7c0ee83a105ba314c3c146df872e168c31286de99730e5c2d28c5310710b7607e82dd139d32961cb85a70c4a3292313c6250e4e189a658c39718a61f0a1cbc39718b2136c2868854990f0af416b4c75947a0b7a1cbcc5909b614341cb47098c1a0c721cbc3970ade222a1cbcc5909b60e5c384850d0f051c2630b835502be1c221cbcc59072e136c2868884872f0e5c62c8c7509b6321c07e8ca50a1a077419582df0d6a19e44e78a11073e220c2b58822994b14343d24c8789b61b7a63ac4db0a1a1f0a639c2bd18970c9416b442f885e1a4c29c4685874201ec3424b97885e)) (q (ReplayFast.packedGroup 6 0x17c36e864302de05dc6288af9114a24da4b8c0391302265465683e911d6110622088a48db70e1421586da928f17e431185fd055e169c49089550f7701bc6dc82788883352432741038bf217dc2fe8c4302061eec07280e712e20cd417a8ceb1372251c4b389810c6e19d45d186630c8e26d406485f90bf60fb46c6844108cd33ae3108a058a2a06ea4b8c7bb01ca040c46bc05d029523362fb85fd066a1ecc50247bb8206188428a87ba919703341f6846506f6017a3ddc05d0f7521fe0dd89a88f7717f42fc8c430bee06ec6528ceb1351040e00e8645020506ee0dd85f70bfa1f020ddc5f90bee076c43f412b8bee17f46528a0482072344288812d11520bd42fe85f9188622d406e85f71162040c1f2857b0b960654478854511b619cc31d855511720a3c0dd8200820722c428882f5055e037409580e501ce22a4456819b11e219d433181028a2317dc2fe83350f75040e081851101a2119a3ddc7b311851446015801d0bf217ec21283cb0126232c21688a2825722c406885fd0bf2310c45a82af003a00ac01185fb055a169c28885cb11b6112c09586e908c210941e588cb084e10b446688a308aa3684049412b91b6229c01580230bb6177c2ee8253189a314446e88a304ca164c45e828b037a08d42c188cd08aa1a5c05e84cb025603da288c8a711620344310851111ae1b8c37586ed141a195c2fb85fd194a06640db81710f7625c407681468f7717f42fc8c430bee0cd417a812d02d2251c3dd80fd0f8136fe4fc89f704f12366016802111b1368e0278da2878718842fc85fb0786015421f838907911b5622188ff18b21b542148a1c9b1b03346c68d41135d0d3e1a781a9069136f60d584c318111ffe07981648ffb1f8c1af87fc89831ffc1af87e4886710cc2608d84959f11c45b84a0f941e2b3a6ddc3b7196136e600d802503e136de144836c96f316b45bc4db580de01cc13b806f003601cc01285ab03e209c2519c5a914652aae0ba8aaa954f142426b84d2816b02d4059807500e62a9a6d9c173036d36c6039807106a60d324abc07300e20d444ab4daf879a10fa6bdc02d00560b5247ec02b08fa23f46bd84cc98cb0d4c132829718ca2e9a638c07300ea1d02460c5ab078231c2433c24306a62ffc392c2790a73035c049426189de292c02888c0821b098408685388d27115c392466981f219a40a685f70bfa0cd407c8669028a04d4310851510cd10c621886930a75219e2fb88669b5b032402f46698cd2188428a884f8bee17f465246698cd20fcc07c86210c462bb40c785150bee17f43e080fd0f0119a66ce87bb1b5a213c4d4813f128e037c686866d0cea300c3348daf15da23bc01d817701fd36be1f284b0909f17f42fc884e9b5b17e42fe8981109f07b402381f10386187e311861f07e6191457682768f7717e42fd85fd109e076c3dd4bd38a2e2f4c2994dab98a22e226d4c43507951e162fc85f70f09369e1f788ca9b4b03346a04441884a11026d1c5f90bf61c3a6d0c0bd035606226cfc5f71115367631085149183090c12381ee8a8f18042a3422599420892308c347118218426cdc1db064e0af429a4d99984e13326cbc23f069d1cbe00f872e9b2b0b1c1754b4d87d22d321ddc4e5077534be697802e98af105462b4d178356345a66dc47719b523b60e088ec9b2717ec30a84d90c5532e606f81951971364626b84e302cd363e312862904ed2c360218b0c9a2733d41c48016975b04f44a4493188e224c22eac46d0a320e8429983ff0ba92c2e51b84df15e3014c248449f975a11ac24f4adb8a4a344a550cadb154205d45784af581ce03ac2674adf8b6e234a0c4c6230c42062256dc17715412a7e0bb8171153d2b562fe82ed0c3a17d2569c5e516150bfe30081ff05fd2ac62728498954b2a940ba817115612a96552817715e92ab65568a88959f2a64569817315bd2b26567817315b52ab6564817315a92a8655681711541363601b805e9b17009c1e34d8981c6048a6c3c9f304912e0622a84cb170121e60d4834510f1361622a8b809b0707242a8c5510411360627680dd1aff12dc0b34c47988e08c26bec03300bd35e600e8d789af706ac0b24d7980560f1a6bbc02d00560b541c5465d8cba19526bac0d1036d0b2609f81390592310a6b9c1c90536081a6b8c453071e0f8a2a6c54d13ee150a6b7c389199d35b620a88fc9ad70a8c1064a3b81fa28ea6b4c44708c1359e67b802f020a0bb26b0c35105e1348e19682c31a4635826b2c1170929358e22a841a9a4317f469047638ec616e42c84d61865a25426afc4b915f51c1619583290f6905560aa87050ded357606984609ab72f0c1054d2d8aaa27aa185c03501c205c406481571a5a017a126c30107c633a4016830b04150746126824903a216426acc19918c5355e0768c108ccb00d43324d55890a0e8a6a9c64700bd3546292891499370d7c64d4d4f8b1a10724bcc9790a910bfe160835f05fd24461a989109a9b090c49e4d4b922a090c63f49158b4224526a4cc5f00bd351e2af8cc49a8b07c40f78d4386ae0b0c68dc32d05d90d960ce83649a27166c68d4bb186b22ec2646c4e10a2924662738918877f16b41df4c158b1a32323a2c1b10e892ffe1a98c14818b03145ff48dd818623724b7c4d712dd292e1a88d12887b016c525443b887a189421d4d0d832a) (ReplayFast.packedGroup 6 0xdd60238a8704222a341ba80d9150a016c0248a930042306c54e828f152e2a040ca8a9901a21f6c1f3844b152a107c22983cd0936182c69f8a830fda117c2128aff19b612b23f6c6eb0dce283468747db888e01b406883f3116e07dc0328a9313962a1c0108c1b153a1e64544805b051e084c547813f15322a041f3819517051e661f9855513260f723c2c0d901791de6542877900ae017405f8a99029a0c241838a8915220a340cb86c70006232a3c0c19705061b1a3bcc135152e111c2258a95153a153c6b846db8a9e33a234cc221042a2a3c1848a888cdf0e2c4cf4669815a02bc2e2463784fa09fc140828515162a246c18a9c8bbb112c54e4235851608d433785b28baf0e1445b8a928a23034c54b43cb88962a5a1e1c37915210e36542819303322a0c54d84a7131d0dd62018a87027e084c547434f87de306a164caa1154509ae405835f0fe506ee3f8835f1011062625084a5178505fe0bf862a82fb0d4c1a74169895617d20aac60f095904ae1ba8b068207040c571842b152d040e21684271529037e01681cd1a220f2a030c3c300c222c406f806112361e044cc40df80c218842eb85df0bee17f40a0813b0a2a262c3d9831d01be06ec4c040618786040c2fb85fb0bfa0abc03082f5066a1ecc288812b008a04ec032811d12a60f940b78195140603446ba868f0cc61b8c2328467140e11142258447084a251c50589ff18b22dfc1c785b709fe0f8a095c5fd0bee018417a87b3066a24b4129812b11f62374328865702ee0f0c28886210bf2188c501815512a6233428a866910fe35d424d81910591055646e86510cae05dc0ca8d74825717f42fb806105ea1ecc19a862104d628144d440df808e1b6a030c6210a2a037c0aa838d02d204ac0be80610db6213c43f417d8bee17ec66487ec8257188428a812a82d3037c0aa82af0f32051a0aac6990295037e1c683c3020617e431185f70bfa169c19a8309060a037c4548145118e23b445a81550aaa36fa0aac5fb0bfa094c13285db117a05f40de86371159037e0a0838d0bfa17dc19a830901be244c0ca8305125e24ec08185d70bba0abc2d389370ef2126c256812708b219b45068947189a30cc34581ab1aea245c0b980e311be09940218189124e06e40aa40df828217f42fb838d066a0c1418482530f02257c4738a15032a037c0b4826504d62bb4336867513ce26e41f28c4d0cc606f437b897b1462034437188d9120228e23c0c66909361de631085f70bf614541f988208c3f116c30f46db8bf217f40e081f08c3f351c2af802d07c50e361e18253071a22e430f8141027e248c4a588e50ef223ca30fc5f70bfa271c6ce8ca4871b187c1c68699878614440988947088a04d42fb85fb0bfa094c46a8d9d10420f9446880d1194a119446186e9027a314445388dd0376228c13588b4871b187c2fb85fd027604fc6ce838d194a24b21c6c61f0276367409f83c30bee17f41568ca50c42188c1538253037626a46568263031e23ec4ec80c302ee00ec1c687850d3228ba30fc61f00b60f0c31085f70bf61b6c45488a3032a019c06188d50a2a23442e588db051e112c4c4863d093610b46d388208db7187c36d814104a61884311818f0bee14543ed88eb11c6244c0bb878091d7188428a805b04a6065447588df0b9622ec322893f126600c4147842d00f123ae15782530376239464188ee91cf24244af88e512751f6e482893711ca256a36dc3c30c42175c2ef85f70bfa0abc2d38253063a1ecc28888fb12a62394496804500ca14541f88a03088627f421687da831301bc310804315da05041f8802f03120e3c21c88ce8c3f09ac13283c319d622d4021861e8c6f1b6c31b48d980d636da36ec44b11951b6e3368c4d0ded1b561d0846b15990f0e67583c28d3f065409345db80960472230c4270db6160c220c6e909e6101a1e1c2ad078603240608981195a23aa1e1c5f90bee169c220846107ca172c2bd83c304d6368c4d743c3878626d41f689b887870f9431085db04a6098c1e185931442110c4ef8a2305161b542aa8c590c96273450e869f037e3422230c4410bf217ec156825308c226d45108cad04c6015448288d917e62862230c441020617ec2fe825308c2239c485899111fe1b740b7817715f224ca485c0550bf217ec3884901888a06ac4a348e78bf617f44c089af11de1b740b78177123e20de029811c88c311042fc85fb04d626bc0278461071236a2230c44104d626bc0278265134601ac4c08057020618842fd85fd0bba26c422388e700be001401a891f023a05f40b7896709a620dc0c989ab0a2a118433f866102ae0a2c25c89bf186e26ea230c44708c1239e223864908c3198c61589b888830ab4129803912e2110413589b507d2017c62f86490dd6118436d89b088c309ac4da81030cc61b8c4dd846116fe10942334461896e132c4b381930bf617f402f830b0c8e247c32b804b023a05bc6ba444184a60ab44b880390732040c31086230bf617f42d384430882241447783e904c6236402f86490cc61b8c485846108ba1b6c480841b096e132c473818b03260c2c57c88de8db7109c6b444618bb6243c2c9844b199e118421389008883040c2fc85f704a611041f283e90af6172c4da8a350a8a098c4f18adb0516316436d8a26888300e44ca84411369265601c85fb0bfa))))) (q (q (q (ReplayFast.packedGroup 6 0xf945bf8675084a289207bc31f050209f401483f709520b3c26a8a910626083407b8a9d05162a2c2ec85a111a6082207bc02b0abe229c23d820f01ed1356167831f050200ac47088df05220a2454e8a8b0abe162c126ccfb114d083619b84a905ea0a0405080dd06262a041068a4111e219b4619824d08b6116454e8a9b05162dbc545834515050936140827d0056008c04f80bd09aa018c54e855f07b9083654b80a109520a041898a8105ea037418288f11746191c52583f7005208346a38a9c841b0c7c00e80290b5e0a2c2f18a8b048608340f9824c89530a0413e84418052081a18fc28104fa00a4103828108822a741458a8b18d60a445488345150600ac011801d197e0cdc06e809f05ea0c4c54080f708fe2f345d48a9b152a2dbc18f867a88830a0413e80290aa10a0613e80230052027c544828f05020a1c54e8a8d15161104254824b1242170a254ca89050e2a2c1468a9109fe0d140158023003a32fc220828f153a00a404f88e111be162c2768a9b0a5211ec64284a901ed14a6404847f0a1513b6544828715160a3c54e858d152a16041468a9109fe0d14541833705022a3404f802304fa11043c28a41150a029405080dd005612e45b7867b0cfe317c041866b081613b4004849b19560f946d644ff9512027c1468a91050e18e4545444195120a3c22d8a9c871b115c2c489e4834b06941c6830715210f4e1e68a41089220541f78a931a8209b432086490e16198c27686f1096e10945bf426d83322a120e6c0570892205445841c984da238446f81891536073454c8a9d03922a2c145806b08962054016801f07a60f7469683e507e62a4c5208057088226f423b8bc309562a040d188b08883112c54a81031166160c1c2844087a72a7454580af08a60f4c54a85990b06122c0328a4089170fb4415426d805a0f8c6b888a707be111454a8a9d04da2a240e48a8b0b060fcc1f78a411526272c1c284410de109b6222826c887f0664405426d87e60fbc5208a9313960e1437886e9042a13cc54384070386160c54541b9837200b400f88e111be151427f82f5059a14a410184a315121914147820114821a443208a97102a350410a8a93150e15041f7872f07920f6c20f848b017602bc21f85cd04d913fe54b8029003e027c47088df09fe2a0409c88c90c16071c5e18a871512191445c44ff8a8a13fc30f8025013e22dc035806d15162a5414981c308a62a1c3c288b9842a290245bc28f00b2112c40a81b9013e2824634820105fa26b4548461f832a2a12007c1a100b2205445c820d0c82317c1e8812711e2126c00788b70c3e2a72106c815041a017a45cc1a100b220540018005006e23c45438a0d13ee157c54e88b788960a4450448b580b62a2c03586410d8e1b76548819715090f0e1f283c30dc62a6a1e1ca9307e60f0c5208a9d00721b721e1c3e5102a116c15383f30a9e27ac52080db152635043248663116601d43b683c29167205454a81031ad11cce22d809f05321e1400d8644887b01b42248815150a027c24e843d152207e454680d90e6507e624e805b00da06642248815013e0a040fc866113d226940b7866b1b022a0a3a8c49b096e13b22dbc28b1a11119e233854b804219145468637150a033c1c78a9500da0e1c54983910056027c46f8a970876040c2238a9907ce117c3a886e90dce13cc3638781183a06540c98a91096e2a045418743094e04e46578bce88cf340c23384ff8aaa2a2226ac09f04fa0a1426a446788b20f6c2538a810942126c6818545013e238446f8a9708ce20542a5854f17422a741478d3f0ab22a0c548837500e20d0c0328b8f17c913563c28a8c88cf2a5c2258c1b1539027e2338a41013e0f9454b80ab15322f5c1f38a9288cf027c54b820d87da2a620c8cd411525027e1068a89152e027c2248a9b03622a440d78a81150a06ac4d98447152a0e3c2258a9d102a22cc33a88b70cc6119c2128c5916fe16dc27f88a6813f2a5c0c88a85013e2a440d681a903622a044d98a9b1532127409186750cc61b8a04fca97102a135404f820d1512016c0c8828d116a2a040d7880b153522de05580b706f20adc54648b5841a2a2402d8a97102a027c0c8828d141231a417e820100260db204fca97102a08345448069013e2a0c0d381a903562a045488a9b11521562458ca09115b317c6a0481581a22a1226ac545115a29041f98a85152e083454480b907ba0f841e683870722126c54a843b00da272c0998a81087a2a440d481b11506135454d84b9102922b6456820d03fa2a22456c545017222b44f58a92915b2a5c1068a8900b606446a0864103fe0f443638069001e2a0c47881a715011afe4f982508d33112454b424d806e2a1a106c20d0aaa02dc104802d0f31083605b8a410aaa2f741068a870d3208845408a8f060a2a1405b86bf1482032454880b9016e238446f88ad150e087c1108a8d151e22c454e82910aaa08244fc824d1516126c0c4806b153611444c448b1815602dc66f48ad816e30f2454c49d1531229e22d83e2914706b409c487f86ae2efa427c447070a101a399c2a51836116c01380bc8ab3068402c82fd0022282462d8c6900260802008c00f00221cca107c2a111c2237c01480f30ab217d467d860b041d156601482a10ab20822405c44919a120260d8858d154e142a3f6c525171d) (q (ReplayFast.packedGroup 6 0x44520826d039903de2a28011001e290207acbc3041101a603289930e99004654b80f71502004454e83f30a9e306c1e6802d0a962a546a38a9b151210f454c4011952e112c2d78129151a18dc40a8a8501ee2a040ca83f301ea05a4544812500d601b40348a8b152a2a0c20f83cd09361514008855912062a42092c3f3024a2a5c40a844b01ee2a0402c8129151a18dc54281950cc219ac2d780f502d22a241f9863d084a062454a841f0ea22dfa0c4c129151a2a5c07b8a81150a07e454c416987e62a5c47088df0aaa1e644c9830103920e4c1f08cd7041503d60948a8d01ea2a12094c0d907e601940108128824b119c54d40f7952e049407b8a8d07e619141c781298f320dd45444125952a2a1407b8a8d01b21f6a07bca85027e03d61bf8a8e81e307244f640a7801e116447088df151a029c1f1849b094e062454080f10c820f44105820905ea0a8409381a11521029e54c83ed102a00b41c18387071e2a4c54a844713f2331454584611539003e62289f7150e2a5c0078221151d003e17a8309060a2a040078a90806f00dc6d68a84814b147c2a140a1870e0d3a04ec19913c1026e0528a81013a026c54482fd1522028452082f5013e0dc414b82191519026e2aa809a81430fcc052802b003a119c03280af07b62e9423d84ac81372a5c0528a810c3e00ac05083e3014a029c520881509362a0406e812301362e8c2258647153a35041a78a92814f00ac0508796813700ac05083dd07ca0f8c24d80a51502026c06e8123134a2e8c0018d5281430294540809b01ba111422c845315362a5454b81a300da20544d280a5150211644548a9a813b027422c8a9b014a2a0422281a3152e205406e809b08a62a54036836c813b2a5c015809d07ba15141ed809b102a028454d8a9908ce290407a812507da2a343398ba3014e18ec3238a8900be001c10040f5805602741ed81251746191c07880f681432054015809d07ba15141ed847b09360294540809b01ba238446f81a30892316c034801115062a2407980a0813b03d45d1864702d2290404e8a89014e2a3454b80f18a2235046968a92814f00a4053829501e102760b48a4101ea2e8c323821902522a3404e80a682d303d433a866307e22a1454b8a9907862a3405387330bb904a61f78191152d03d60528a810c3e03d2092c0a51502037424d812481eb029454080dd11e1029e0528a8100b2026c06e802b01ea0a5414b829315122a4454581a100d6029c1258a0881eb0294540809b01ba00ac011809f11c2237c05e8785017e2904542819511e20db45d180690006191c541805f01e603d41f28ba081e30f2c2a88a9c814f283463481290e262bca052c09b01ba00ac47088df01da03bc0788a8300d202940ce8207153a0a64152829f05462a345488a8b1512144419c805b014e093454d8169152a2dbc2268c1e814f081c0538a9c840f03c407788e111be2e7c0528207151a0a54544805b033a03b45418069013608e4107824b19a508e60768a83014a081c546829715220a4c5458339052a2a240df819d0176026c06e802b189a30cc11c815b0b02160c25b8ce31529081e05280bb01e203bc015802911c2237c1038a8901420f8c09b820a840f0294056801d04323064520419d81da2a0c0c98a8481ef086454440a791be238407780f10aad0296011809f014e02f407b8a91014a2a2407880ef0056238446f8ba107e6290410d8a8f060e1cc2053c0a51512092c0ce8a8b037e111405780f71522016c0768a8300d2026c06e845908a6116c54d8a95153a067c25c85830cc2029c04183370dc2175c520821b04322a3c3ce8a8c833b03b4541819d033e081a0cec45301da2a0c034809b088a0294544805b11ea310422d80dd00522a540ce8251066e2dbc103419d952a1114034809b00b6198404185810bc6067425c820788b22a6a0cec445005600742058409070a109454983ef078d03de07b845b01ee03c407788e111be155c01580f7049a03dc12580ed15060294544802b01de03c4140819d18820d7406e802911c2237c54d82f7152a2dbc19c8a8b040e162c2fa84ab114d0bde54182f719c6107426d84ce85ef016c2c0858d0c5e2a2a140c8e111be093454d844d152a05a6453838d02d1093625388a6833b03dc12580ed150606740528a8900b601a407880ef0136238446f88f50d322a6c54b8447152a129c2ab8d7081ef03dc125c815152d03de54e80f7025e03b45418069013606740528a8900b6083c33080830056092c54d8d7107be2a541f78a9709723074549424b80561fd2107c0ef01da11442278a9b152a2eac6b840f7953a0294544805b01da151407b83cb0b02151454e8a83033a01a404d820d8cbe196c2da40f781da2a0c0ce835d014a2a2402d806901de026c06e802b0052081c54581bf067203dc10682f70dee08e454782530b0604fc54a8a41079623d4620821902b62a3425b8c7919c50836034809b01ba1a946268c4119a6056c22784b717522a52103c2511726092a07bcaf30d2a1b0c1b240a5825a1102050c55b0ac217d204dc31f0502238446f80f7152a028454e829101362a42050c02b005224ac2af8589059e093204dc27d050200a41038a9701ee2a54229831f05162a2c2c78281014a028404d80dd0056238446f82f5059e0c4c18a8cfb0bea2a041ed847f11e2) (ReplayFast.packedGroup 6 0xbfa2e6c60708e232c43198bad06720eb469845c98b92104444545c9882217162b488888b8718cc5d684ac8b7f11c424889310b770e1c68145b588e225242af83870921167620883570f85166600d8d8a8b17115c20d44f58a2e152223bc36f052e32a2229c629179505e60a98d390d0205e2156c2ad0b9d1046314851482530154094440f88e225ca140c62912ba0a04445428d81860202140c35b06a60a04303847712de13d414642818c520d4c1ab835b081e0a0442a87c30f06201c41c858f01fa222464e86b50ade15a433c8881069e220a140c477196225242c582810672114c1ea89ea881f0d4c1ad8629081e15a44ae8888881f18a42cc840f08220f722ccc62912ba15d4444458f86462802146c8c509590a261468289164d162e6dd84771962252431983b1050204f42b28d030e05162607788a286030c0426945618c061fea2afc107022a00ba22dc19308b50c2e0c9830a854f00e4153455b8bf62b3a208c41111f90bfe19482fe8ab3112c6ae45518b361d8a2a5c427109d151e2d2880e8a6b03046be452f89b22492294c59b15bd14462388b0a89ff069c5fc415d86aa0572276c59b19f113562d38d24899f168c29744c389ae210a254c61515ad125e2cd8d1e891707b40f881c31b1d119e0288bbc88b7030c6d94451833636220c0c04f071210d41e341258356039c0c08124889f132c34b429f853e163448644418bca30ea21ec6030a2e07fc2a4441d8b5a1e3a205c4e719610ee608a83b90929074e10181d287eb16b448e43d38a2e151a1e5c5fb12e905e607e817887870cb46b38113177d0eee2728490871b01ac636438389ea144a1bfc51d16e10df66bd886e81eb0c6c18e82a101e90dd61998a0086db0bac1b2c5e70b610d3e28b81f8867311c44a484910663014c1c383c6863f0b0c42540a58b3a029218acbbf100a044c1be4311807e0e8c32e807e86130cc4500430584561cf20afc305054a06c4184836f02be145461b430d832a06da184ca4903150c1626e84e3186d0c0e2e4862a860305940b581ab09990bf643783da85ef10b42158b68854f0fac6ac8c611b590a6e6ba8c050e5103ae0758c9285270aa46828348850f0b0c69087a48503366450f426d81ce059a126c04b0125092e2cb827908ae2e1211cc1db03720b7a11aca6d168a0fa45a1420f805200740f7420d8b42090c1a98278840f16945ba42058b362dfc56f42018c2625920fec5bb0ed107ee1ab8cf705e107e61d08532839b0ef424b41c985860cb408982ee837f0b0c1968942837328f429b4149826a068c1018205034a0f5c0a441a585860cb44a1880509de0dbc3148c5482930cb40d28051008e05220d2c02f020a35120d1c2c3065a2ed20cec1db0a6906462fc8bee831311c41dd40f78bfa34da053c66701fd027e2d082430b2d027620a87d2810710d421040098892031c21484b902ae19fc62080830ca21014004807e813703443ef40118b7e171422b8596801f003c0088144806f0b146b04031870e1cd2007c09f026a03dc04f8011148200c4544800f0c1600da018c0a7150a027c2538a9b03322a5c2248a99002229041f68513006202fc02b809b03120f543eb8755013906263f58759013b07ec363409b814e2a1454b809f094e2a6c018849b017e004452080570a8a0f4c54a81fd013900de053809f015a238446f84a316ed00c654c809f014e004452080f700622a24007860b0c822a5c05f80a90136238446f83ed006e35045438a930fee0704188866e80631bf432080a7150a2a5c04f849b017e00445208215150e2a641f68dad1a8212c40188a93090204a62a08710813f2a5c04d809f0272029c057801111c2237c0948a9d029a0c3418186da825304a407bc0f7151904a60088a4115320fb404d809f0272029c05f80af0152238446f814d061a0c0c3bc8ce910de19040dc802f0062017a07bc011014e0a9c06d40a781ee029c544801104322902092c4c302cd03c62d185ce814f029c54b80f105362a2c1518a9d017603dc2888011148234b42aa8a93079a04a454a40a781e209f414d8a8b152e01ac0088a410aaa04940538a9a81e32a5c2aa80f10aaa027c22d8ae481ef00445208a8d01ee2a242aa800e81ef2a5c546809f033a03dc2258447153a2a5414c8075017903de54680f707ea2a7207bca8d01ee06245458287152e20540088a4100ae068c0358a0918d22bcc17a86610cd6067404d809f03222a5403a80bd052e2a4417e8a810272126c2538c5d1535064654680f703122a2c1438a97102a004452080570322068e0ce8189151606fc54680f7013e028c36e8297017a0fd41588075153a094c54a8583046906760c48a8b050e0044520821b151e2a5c40a8a8d01ee015c222845908a6116c54d8a95153a06440d281a3150106462c1806b041906260088a41042a2a1c546816985262ee2081cd730fee09e207bca9701ee2a240088a4102060a4c1588263042a2a1a081c81507ea2a742a28103079a2a540088a411516160c0948a9313d602ec5fd859509162a62094c44f07d20e14230410387ca03dc54483f5153a0a3c1f78a97152604a404f8955151600445208039152e205407b8a890896040c03a80bd052e22d402f4103952e112c40a801114822a5408183850b06101c45686d6825311642298a9b152a01b4092c3ef1526))) (q (ReplayFast.packedGroup 6 0x200668b812512d51f9e48687d386920dc43a7c34903522e9a3a3c3cd0e3616420e8c3cd03a213b601684ec895712ac0a5445388a60f82071ccf10da500264748aeb15fa038c00446858176329a23cc4790d090d7e403835f0fdd13b629584ec8e4b1c9413947418e82215c1cd839f10751d061ce839f106108be3a3822f0e9d061e309818688e7185423946bf902a29f20e8c3dd17160f3405d81d089db166c2768590816b02d42ec441388261f4a138c27104f6168435f4635881e0e1c38845dd8c36185430c8613002e344c31a42f388261d0212ac2c91486086c179421784aa200410b821914f20f9c53b425584aa17741f583ed1695177653883e714dd09563f38a728463064c0ca823104aa08da03eca4f14fa29fc5238a6914ba29442ee817300f920565b583e916c91b86309852519021b84017480f879a2e2c2f1455b8c2614942ad480b80560f22262c421002e30bc5f484c49013107c4ea85e29003200453283eb167d20061f683e714c5004600885928fd7107c2a785e28b2b164c2ca8075045519ce3398beb14ba086458e4673965a19cc58a47e7969a2d3a3f0cb470fc2085c10d8a728fc3299c1118b2c8c6b110c31a47df84c6333217ec86f17360bf23edc2230442086c58747958c2a1e523ebc92919c22b623c7c99d0a4e2e3a0fdc35703f62abc0f28b9d05d6044c3c747cf80e601bc05480b3056e09da3ddc5d109111eb6039806f04f107ee0f285ad05e207ec2f88cc683f7079455782f103f617c41df43bb88e20eea3d5cc8d11151e962d380730f751e761cb879986d6005a3cbc4d91b751e562d585f917650b4657688bb04f508fe1a982d1047e2e9c0be826c8f1f0ebc67b478583b6321a3c0ccf705d51dfe13c8c9904f51df66228d6b0b9d1dee30a84d70cf51de610c8b408eef034465c47498bfa1d22085c5f30215134e28e84d28baf034c2eb44f1889213c206fc1c101bd09660d48258814b0d4c052461189f6144a2c4c30f0b11063e30e861b008601140c74345868a1842125c24b0b25118622384608eeb185c64242878bfa0a1a146c28505191da60378c64819f033c3c0409b8332026a278c19909e1037e00f80de8ecb168443341199982214a084c109023112362d383ca871717d41c5848d1a6918de059863682170b1c08581cd19ed1d8e08b8a3686b3052c451814d01ca052a004cb5516a62d6457e800915790bce5568a9f15562bba08cc35910660bcc08c8cf68eb30144017412f825e134a315c62b04e50c061808958899316b426445df8abe25222e0c3530b4e185c0be827304ee177c2e084c48eab0d6c0c8475184060c6239ac47b0e691d3616181171a350f8e05d83e28e930d6447b473d8bf2184c28f8bc08e6f27e466285928e6b183c699462b898a09da269c521097d022e30b808a86ab185c1aa447389ae18aa0f7c02d004207ba0e8c1d10b290c0623984d90602039c26944cd8bde1332399c0ab19b91c862fd85f50c36124a1b4c7cf06310d9e1b383690179042e08d810a8cef09cc33b82768e272bc424947118a220f1c207410b821600ba386c4d70a291c0e42385128e030d5c1618d43065a1c0417546f786a6352a370c47910d1062e04784e9031503de27080f68dbb09dc0e38677809a07c214ec7150cee0a7236dc6db0dba10a42138abe8dbb2d6c2168ac08db72b0c5b0842b16b91b5e15b82708d87035c15b46c181ae025a330ca3d0a6d0d562fe86608117138c1aa85c10402022a07bc5ad01ed097612e8aa88d7b025c06b85ce8d7717f41ac82008b3f0fdc2a3425d84ba1c7a0b1c3f70f55021e6b68163127210542cd8345060a16543b68087180d02961218c7f013d026604c8ac5009a029204ec09d068a35b204ec59f082a02742ca85250e91134649c8c570bde136c20a809d10f21342329c819102e20921d6c3ad077509661a28c0880fb00f412c81bd00fa194c37b46a58b42164a34cc4d70401055e07181568d2f12dc20d4157896e055a34ac10f14951a460cc81b68d07085c52a46818afe15e433fc6050b6119ee2d380f68ce7087c533466186a2081a32fc5f5068e361a32ec04500c918ee31d817502e62b7231dc00f02e22aca12ec6ad04b918de058895706dd18be15587ae8c470d4c1a445498ce2152230fc5730ae22282301c2ab0f590206223842908be32cc04045dd818e034455a45d999ae34ba24ac55f09290c6e161832d063511fe0158c1088fb11fc23e802e872b0e5469045d7889611922e6c5690b99172657c88370a85115e04f84571229170e1a982430e19167622b8d4e80d30fcc3cc8555005a01a405682088b1f01cc624434383520d0c3ff45378a2e076c29b44c98bf61c8225fcd0317190bfe0ec8794857f20bc257886a851b112c63e42819942089a0dac4c9184e36f4249417b865629120bcc41111160a04208835b0c3a188c314835306ae17242e1859d04a605e443688010eee21241958d390d5e1aec17f83090fcd05e630e86230c52170c40381790eea1df423682bf06121d9430082ff0d7a1cdc28b877b0ade1dfa0bcc15302f2214418487e10bae326a0bcc153093611b407e858f02f234e40da86af0d6e1bec34186a1097e12f40bd8489089a10ac01f828d09e21c2c32545c38612181c65885c31aee0fbc68145cd8aea15bc2e645c38c0e11c42e145d78d82) (q (ReplayFast.packedGroup 6 0x18542f685e90bc217ac21285ab04a613341da83af05a2311c17d833b00b6062c13d8233003200f460a80cb07fa10040cf80788317185c3098c6b067609941088380810717a41df861d0c2a184c30b81490b56094c1188279132e07d404188bb002e00641b083fb05f6108c0c5835d138a06cc0de897d143608dc2c1828b00b20e32118c5ab0c2a184c30d8541175210e20c5c23105f105262fc835b011e261c0c580e7083a2de41478149179e02e42ee40878ee2021a290cd150c55143635087ba899b17e42a186190be90c5e1f2831689330b143e9420f858a083a192cc5f0a690c5e2a1852118350bce2658d6282bf1d140af417d8c2e308c3cc41198c2e2bb403280af17ce1772043c51f077e17e41a980870486245404f82f3023232fc349894102fa13342828316844b07fc1928c4b05560892206c1c900c9100e6c2850c87c702bc05d85a30562173a1cac3530486189a0f3c5710ac60f320f0c1e703c200ba1c5c5710b460e2c2a188bb0b9d0e2e20185ce86ab17b430e82f08427084c49a431d80aa013c3bf42f785ee2774563431998f2154218ac4a117410c4e330817a85d3153c4ea42b7888e109c3784287976e293447c422f8072017c6d280c9160508ae05b80ab056d083e3e98297127907a600e880a826317f41c540f7826203da0f1c22f0eb506fe0588a13109103de1918765058603dc30781e3037e17ac2f48ad50346080c1eb87ea837f03dc3b282c30bfa078c3688323037e068c10187eb0455078e07b87651a46069408dc309111503d60f1860f058617f42388ad902362f0c07a41e3858617f417782ed03c607a430e80f50bb103de10786850ac603da115c069062503de07b820f0d0a15a4449420f841e08ac2b8868484c7168c127422b8eca0c8c1078bed1142168c115824f87c2275435e422b86ae0794402420f81ee2fb444942098c762bdc31d8a1715a103d62fc85ef0bd214843078ce101ea00ba0f7c5ab0a4607842a141d3838e125a0d4c3cf0abd037e2d1854d01be08220acc4df0b69004628f8010829313a42d48cba81ef03dc098cbed0ebd03de3b2853117a203dc0d281491a4503de3b2832f17a22fb42fe832301ee04c443f83570e0203e40828113022e201401681d5050e1f24342822b0352218444f8159108906a62708207081a313c2a78c94826303dc3068bd10eca0b0c5f68531064606a40f7820f1142074c18a83c30e120c640e1813103be0dbc261851483bf15ac40141d3914214c40e9832f0c520d44174824f0ad63234372872d093214c432987b10f26211403d8cfd1571074e1ca88a083531d9419180f7058617f440284ef128a072430e810503a61e3c1c8802e81ef1d945e88bed06461f6c1f1887f01f2045c0d486850ef61f2407b87690daa211207bc5a703be0d5c19782c30bfa138407b8355081a16f41318c4f06320c741528c94835314c40d488a087c71f6c5e88bed0a6207bc1f18576881b081c28685a50c2a10322bbc8a70a6215dc3f686250b9e135c38182b08fdb1fd4286431d858634ac18e47db8eca0c8c40286290a2a2f423b4c85d112a20ac42046d590c21b5443543138626050a3b2cbed18410e562b58394863b0b0c18e831a8d0714dc6478bae8427084c3ed868314a5084e10e82130442297a38bc71712fd05660ac84168e6f0b2c48844bf8a5612fa34cc84507422182342cbed1141125e4f9872483a71e3c29381d2872b107c29441a98ef61c0c0d443178c261fb2143c615050d09de039806f04ed098e66289f70b9d08ae30983950a5106a63bd85a706ae18e40ef887f020a044c19781a90456125c39b8685062e04c440c80bd04c61542342cd270a250c765ef831c88cf13dc23345bd8bc231da27bc02d192d057627b815c83530d440d4408d86a6090c5ff820d082601bc0468cbf02321a143b444f7848e046220ac6c51381021e20a809f014a17bc04344cd848635442de87d288af0b141218941109e05f401581668353292c13082c50e9d01865ff81a900c21a620d4c1a90eca17c4010884e8543210c3bf41a5837e069415081a2882f0e8424441a9841a1d944a0891117fe1da400e81a902ce364422b84f7082e13323c2c07b15951cd64c1888a8cbf200428945f7879a22ba23cc5f708f11706192878488eb00ac39a44138a56104a1d6c47507590d1630a86131752005c22c8b7d18690cfe19f834489a302ac2e044619916197a21fc0d1087d04be1c28460813b14740974087810e0274268476981ae1da2427c09f08ae106a425ca3d17ed04de1d0853a81eb04dc07a4081818e0202421c04b1085125623884948e8f15c43a347d781762f1a1e0c3c107621f5a424c4710c1e04d46724795826a134a147c35b0f2901e6147807890871c9412680ad04a118e6196880483a7080c0e9870915a604c431c46bd98f2173a04bc097170e1af223ec40f111508565948b17042a29aa125c24104950a1e23e82868daf01cc03780a901661b5a3f5c105022600ba14ec29d145d1d060e38876855b169c15646a38d462dca2b3c5670fd5082e1058c3f1b29194e3a08652801f2a94564800e90770904392483187420632415c51703f10e2e171838a81d700bc07580e5095920963b2804b041920660fe8592902f0e845e94815881e21823a7cba70e9e09b226ec4dd134d07e61d08c9103f1) (ReplayFast.packedGroup 6 0x3074599838f19ee25a42ed405d80022cc40d9800714c208bc32086c50062000c59a80ab01e6059c6088062807b000459881b3000e298411786410d8a00c45808003166a02ac0b9808315f62ccc0798167096e3072003c03100022c0400180ab01aa2adc003817302ee2bec57080f3117e059c02289690239001e0008b31166a035455b803100060014580805f0e76192c09080070b120d0c4238ae902ae2bea003c0d9000d00c60008b31160206cc59a816f006205bc0008b3100060014580805f036602fc530822f0c8e195c0db403181b203545958ab7085a1cec32a86630ab22cec0af818a800f2cac0c58b008003017453080d5156e03645958003000a2c0402f81b3166a02fc055803d02de05cc0418afb166600c43ff844701020cdc1a38001000e1614593403d80ba298403383870079019e59a8b010006001402f8d750d12314402e8a6101aa2adc06c8b2b017e1d2c03f806708520e24599405f832e0654597858915d100f606a8ab70006179c2f980a9138e272401e803b16222b840748d3c80bb017402f814a810705dc065405f80ba05340018005015603bc09c82c3059a0b2c2c48b2f16022cd45848b37166601b4223805f02de20dc180884680bf065c59a8d7501061a2c595805f01ae2ada033c003015a02a4129825b04ae2c4459381c500aa32fc1244063896e028a018c0030be2179c2f980ad138e094c12b8030800b000c59a849b000a2cc40338a611b4a1904323864907a2195c33184a715d2018c2288b2f15f6068407980891601028e60e8b328113318c15b816f18222cca033c0051662126c00181b3166a02fc05580d901aa2cac55b8b0100ce10b42538b3715d201640ca81bd051a2b8459d80450112193c3288a0d0d96195c22884b1061a2bec240816f117e319a044c0030bce2cd44e3873b114a05bc0b9825304ae2bec593833f184d001659a800508960842018c461164d001659b80050062000c0548049070e32fc6708be6806300140018a61011200c45744089966a018c33a86631855018e580849b00061a7c22882f5136e2bea018c30f0e6100165808b2f000a298406c800d86f22caa002c197000a2adc033849b000606cc05f8057006636b4320864707a21b1c32b828906c6116c631812715f605bc57483471189001606b8b2b06f22c02001cb35001a022455b819f166200c400189c71392112c2238b3b16661284252843515cd000e59b80a314c22cd446580031676067c0314003800a000c018849b01122adc58080d71656003414289ef094e2ba2041c057019e020a018c19f166202bc018419f814629840448ab716022cd406b8b2b001a06cc11786490cc6175c15b8b3b16660e3c1bc8b2f0e6230b42a787f481132c040518a61006600340d98b351b5a190c323864918a2195c331845b15f6067c59881c3084a10a404441c383662cd405f80ab171201fc22f8ae1088e08ca0cfc0a314c200cc0d98dad0c92198c3218c51166a0034055842d0e760adc5c482368197067c57040a3801a06cc59a80bf0156035455b8b0101962cc421680a302de05dc0b98ae115f6067c1368b33096e111c20a8c1c8147035455b8b3501962cc42168b01036602fc39d86510caa195c331845f014635d2065c00d015e271c4e4838707e20c541ed40c595f602265c08b3280bf06cc192400d9672003402f8b33071e026c55b80d501ae2cac142827f16762c9c2ce8089053e084a04dcb39166a112404d86550cc608c204dcb39001a017c599838f0152026c53080d916562c04142827f16762c9c2ce858d084a2ea40628b8909b62c445708af503861d6204dcb35089206cc05f809b0c92198c232409b836614d202fcb35089206cc02f86eb0dd2317c36684f318a2026c59580d701b2032c55b409b966a0a0c142827f165e2cec593809b156e018c60e873b096e12e40b7825915f5026e06a8a61167606cc59a80a1166200e421383850a960e9410f829c80bf06cc59a80bf08be10a42138ab71662035c59582850421003659a8b390892003455b80d5046229845808b35036602fc02b86eb0dce317c04d800300bd08c60d98b35017e1192006c00d160108460508b3a80c70284598400d80ce2cd459c8449036602b4108849b04621b1404d80570002003453080d91656018c59984290102101c129825b04ae1604588890d164d018e02b8a6100c6107a118c1b3166a02fc32086e708be10b42148b311666107c1f88d7d14c1084659c819900ce2cd422481b3017e08c436384fd0dce12dc22f842508520842118c1b300ae298403185130ea506ce59a80af138e27241f28b3707da0f9c5308b3101b203541c380a116562adc58083db1676126c1428265167206cc0cc8ba10462128c02c8ae884cb2cd459b83ed14c2036459583e71662028459d828508960f94057838707b6126c58080d5156e019c05f80ab11562ba402c81950c7a06f460b8429046f2b84119c19f166506ce59a8b3707ce2cc41f68a6100920e1c0548ce1197e144c0d9835f165d08c659a844900ce02fc31e84fd084a10a425b821196fe2cca0dec177182634320d9c0ab015a02a465f8ce106e5067e0b7817315f6039c606418b86f22cba065c53514c1020e3738c2a80f3218c508400993f6002202dc61b0b56020c02d854104ce110a02dc6170c26020c63581490c3a)))) (q (q (ReplayFast.packedGroup 6 0x10d459a8b31007e298406680710cc900fe0338005156e0134047803d15c22cdc21a8b31090a2cd41f38ab100762bec01f803d15c201c60b88b00809b00f45708005156e019c21a8b31166a109401d8afb01c20004026806b0121013601e8ae1166e121402083e7008601345308b111b4a190c3268c03074e076c0804067807a2b840338b3108aa00ec57d8005156e2cdc03880210086106c53084b707d60c2c580407180ce2cc40028ab70002024c035c16f160200f45708b3700762bec070819305362cd2033c005156e00044e389f5086635bc47c835b163100ee0028ab700ea00f4000803b1672115426581ab017a019c0b78c11181200a400e802b01e6292c0498091089e244421b823b06a61db414b823d0ced019e59a8b37000a2adc01d8b3908aa132c5c28b31007a2b84242804100ce2ba43bb8b0080cf00ec59c8005156e355c6838005156e00ec59c8d570306132c27f80ed08aa06ac0008075017a010c0338437071e113c122815d0eda1652033c03b15fe2ce201dcb35166e00ec580819901a206dc347866300d62cc403386e280d703440cc81b70d1e198c1f386e28077001455b8b35002a2cdc224803d15c205bc4678425086a2cc424283e70076117c37586cb096900ee59a80d11601001601e8ae1000a2c02019c03d15c200160bb8004802b2cdc01e8ae114c200d459a84491195001e1c48c0b16fd001659a80c7007a2b8401d8b37000a2cc41f384850e76001c3278015014d001659a80c7007a2b8401d8005166610a4223807f0caa198c2314005870e2cdc59a803d15c200ec03380331672112400288cb084a29845bf804907e2302a019c067166a00f4580803314c20fc4035814680cf0f940008bd700cd01ae253841e80c7109421483c5009e2ada02fc03d15c206bc0d58ae916022bec0b8830c809736941bd82b6807f0fcc3b7403d800200f40358089166200fc57480e5166a017c4c1813b14c2020c0408ab70892111c03783b30bb62ce459984a7071e1c04071403f966a012c530803f01ce2bec0448b31138e27240408da50896190459d83d10aba126c228404b807e0fcc000803d011201ac289845901ce03a4015801d004600a44e380631a060f6c55b86e112de09345d484e1009500fe0388afb03362c040448b3100d600f40008b3500be03440518ab7007e05cc3ab40a3991a0932038c0710a2600f2038c07100b20224598806b000211640d58c1104da02f459984b704fa01b45808195166a111c0688726807300e46d64089807a0224270848f070e0fbc69a409b96f60472041cb3707da14d432486630c8e195c060806b08be11242238b39166630440418afa8113145401e406381ca2ba40738afb0336037459b806302462834345808388b62c02040c06b00be36941bd86f080d7223c01e4033818214d401986471672195c3484067966a29841f68b368067034401985350c86191c628865700fe1aa422d8425018900f60338b3107de00f2033cb37166a00f41f2806b16721124580806715d204ec5308da5054e19240b7866300be1bc2033c449093a13c406886590cd61bb4347845f00ce0c32035c06b15d206bc22c87d080d700f403583f314c101ae08f88d680cf05bc02fc001084a10b41268ab680bb0b9457c403d807a2cc459b805f14c20fac417803d1662000402e8a01166a197428084b714c2369432086c5183a2ccc22a8cf10a11017659c8a01166e00f4598805d14c20fac411405d807a2cc409d8ae9166a12741f3881a80a735d459a403d80a600f44e389c90e1e0e1c1e2842500ba2bec033806b0052037407480e515d2020428e8c81164218144108b368103066c1c383cd07be0f74681871b101e2ccc24d80bb088a2ce422884b90cda30cc279815b08120cdc128896280d701ac029870f070e0f142d48001106e33dc5bd81fb05d60ecc3148daf0aca158c30182b3165501ae0298387078a1c3c0128073004631c45c88b27106e15940fd895703c5019e01e8053070e0f1438784e9146600f4029870f070e0f140008065029204a41c3810900ce2c4400082b1017627ac2b287a303ae1f02033ca611622087c595405d800200f4029870f070e0f142d4807101ce24a402e80670b9223145bd84ee80cf00f4029870f070e0f142d489c7139213a40bf405d97ae052a01ec05d007a052a031c49b093a0f6c22c8b38807b00f402fc0010cb9017659b8b3500ba0fb409d8a6080bb00f403181110276017c530805d083d018e45589690a05017e5998b390a5e20746448d5e80bb2cdc59a83ed0902126c2538b3909621bf4580870b09e100f659a803d07de2cc44b483f314c236943248663056e2ccc6b88b7f0a9e109459d844b0de100f63b583e5166a120400083f307de29845988969081600e46d28b7f049a190c59986db0c9a00f2025c43b02da31ea01ec385074500c66dc8466800b031c0024007885a0c42001c83309de0592000c007156e035453080d71656000459c8b01166a06cc0188b270006099c109403180ae01ac13f843e8007001c55b80d716562c0400180ad039e09241a0818a800f000404d40058d4e01fa000c003036602fc0028b0100be0004598800714c208bc3238657036e0014423803d156e2c0402e8afb02e22b84025800301d2000459880070366298411786410d8a00c459a80a9096e) (q (ReplayFast.packedGroup 6 0x15c42d1871b062d014e27c8c8d001e012c02785630b46173c2b7857109f6010c29e85410b8e0a8c66c8bc91a0a0aa42fc804d127a34044178c1b13a21afc1708216809f13e427d800f0b462484027856319e5013e2b784f909f624840bc8cff191a168c05e8c6f0c5500fe01f804b8ade1d7a01fcc8d0096013c2b7805300b2017c033803f00c5019e2b185a30efa0a5407a80de80c7012c646805909f213ec49085af009e15bc2b88cff0d82014c2d18563001e33642fc8bcd094e340c4f584d3005627444b986db0716150c0b3805d04aa1dca02fc04b0ae2016427c84fb1242168c2b184a71a0627ac2698bd50a85014e2d7804b009e158c2b88053131a260c2b885150c52017c06c81f7028228ac1c5405f8ac61d0c64685f909a6051408982e305ce274426740538b5e15bc19a898300b233fc02940598ade260c2b1889b0ae213ac646882f10c2004c43584af093e0e6c4224057852a037a029c5630ae2168c23a81350f2a17241c58144809f32340078cd90b46185c00b81b108ed013618f850a809716bc07840478c520d241a682d31b21010e5ea83dc807f03dc00640258c2e009201dc5630ae22632009c5ff10d5003e64680130ae2158c007851f0aa20f82009c013001e15c420f40138b96178a007c1e70bc631c4007861103f9003e20880ab0bf2168c0078d1d0a3e027c04c803b002615bc30983cb0402308419a803f0b9236441648792807f007401581eb099d00ee2fc85a3001e347428f8c710c260b2c30785f519ae12a4427820501320c6466d85970bc6091c4fc85cb016a0c841b380db0092011c2a1400f8ae215bc67f8563007e17dc39e816b0b4600ec207851f002617242a18b7f0b2e33544178793141e08241f3800e80830ad43c9403f8ae2004c2b186130bf2203c6bd89d10a2500ee28f85a30ac61d1a009c571002600ec0f285a30ac6074201ec77914e900ee28f85630b461d1c2a140138b46184c28f82c5004a0d4400984ef006e150c2b881310c1e197a009c5130b46184c3a485710a3e31c418f82c506a213ec4b580130bc6172c01284d70a82115c04c84df0ade00ec3d888610f2620bc1cd807b05562aea01dc56f108900e62fc837e806b0bfc3d381d70f8900ce28a888a804b17f45e2401581ee1fea009c47f05e5001e0128073003601d40f985a10b2d000e00383230256000c02286448007001c001801306ee2c1410d8a5080272cf410d8a7c800f0c8c1b5870500061cc4277800b0fc2003400383290ff1003619487fa80170d440b4820e800f28042ba8065003a01144518146800735cc191800b0f66001c49e800d0fee328c14a8013003e0094014802d039608843c0835704de33b4158800301b201f2006c00d1ae60c8c00587b3000e24f40348d0114f9004e6808b1e801b35cc191800b0f66001c49e82231a022d22005c32300260034111822100162c72009c67f18890036034832314e6087452e800b8cfe30fa003c36b17c613ba000c0011601001622e8d0480032cd40198ab700262cc40008007084a23e4027809506b600340028b3313920e1c03183c709ce0642003c033156e00340058057000d002e0058b3501a20014599844d033201b431e8033156e004c598800b166a03440028b33089a06640508b3b050a0a2c5958b27180205bc23186d9036d004e0068033156e2cd40028b330096001a006c00b166a03440028b33089a00f457083e507de2cc40208385084e117c37586cd1aaa2cda005c0051666002c2238b3480172ce401f801316760054597819716720014599806d007a2b84000800b14c200d40648dad0076191c144865700be163a005c013167600545978b39007a0004021800b001a0a24026858e80172cdc59c8005166600f4570805900162ba459a803916621214213806a809b06bc0a3400d9672004c59d845d002a2cbc01e8ae1000200cc55b806f009a05c457d81ab017a0a64006404d832e0014599806d0d8e1a1c029403b80ae00ea009cb39002600fe01f8b34802700545978291032e0014599806d007a2b840098a6100ae00d4064803b97ea36b2009c01316622ce401e803987e200ea009c015165e0a440cb8b37000a2ccc036803d15c2121401c8a61002601640058ae900ce2adc026806b084e2cd2035c00516660e1401e8ae100820e8c36486cf0d8a054420280ff096e05bc0b88c8915f5019e215873e80270014599806d166e00545978197052200e4530803d15c2004c0268ab7018610ac6d58cd2809b0f945764013966e005459780130087034459a4013800a2ccc0368197052200e45308385007a2b8424280411412334c33386cd189a0e8c212842b156e010c4678b0d02de094c1bc87291656004c4ed85b7164d00e602b83eb01922fd401c4015966e00f45708b35002a298401a88ca802b00cc55b8b3501a22ce401f800100de1db459d81b1000a2ccc22c8015017a270c13e8297164e2cac2eb86ef025e196c59885b3070e0fc43b0403f966e00f41f283e7166200ee4558146802b001400087450362270c4b1400795da2982002c03d000a2adc00a804300762cc421a83f1000d00ee0358005156e0054021803b15f62cdc01e8ae10002024c21a8b3516620f9c24284b5007a2b8407086ff180601c43944015807e005459c403f807a2b8401d8afb01c2001455b8b3700ce) (ReplayFast.packedGroup 6 0x1fe2001c00301ee1f62006c4ef012a24f2001c04d07ca03dc1918059001a28042d880470fca179c30287e3095e000c229898480b303dc19587b4809b03dc3f740478e0e045c2f285e7092618a44c2404390fa010c40f857510f5010e43e80430ad221ea021c04317da1fa2021c04d10e621d402c87bf00861c8c023405990ea07fc026887300b21e7c194807880b321d40ff82f506660d5c1948072808f10f40238864809b15bc43d404780b2213419486070e0e1efc02382bd106a29341dd80f90732013202cc87d10f601642b482b910ea1fa40ff832900f21e7c02dc357066601ca02cc7bf10fa15d440f839f00b21fa42b4830910ea1a0c43240598b821ad433c85690a6e21d2029c269185101261d0867d199500be0fb840c8023090c043801080330ccc208836c800f05e45db840f146e144400c81890762001c0838c710b56078441d802e800f137c00c8179000e06242078383084201640c840198706016c5d4805b00ea014c1d683830a2228dc207800702f211c42fd86130032182c292855b00922c843ba810b05a9006602d80190799016e003805302f2132402cc6170f31014e029801908fa123c629888b1142001c0bc85fb0f3a1232029ca37111501260e3852d00a500e636e8272804705e4264801903220ce200ec2871299006600c876b000e05e423885fb176e0ee41f7840f196225344b48d650c4a041c00e802304ee0f3c24a81ef047e00e413d805b049a181c3058d0b110d00e601c848b0062233c255402388e20ee43b58bb70a720fbc6588625000e05e408183d5079e25344b4801d16fe041c6b280190bf6008c30385730aea280401880a70f9e006c02d402398420cd444d86db0f7202643ee401d88e20fbc6b289690ed605e4011801d0ae21e9402c4023805a008a00ec01d07de32c4312847107722edc3b581790f9e0124392824100b30f3c24a404987de253408384711aca006400385fb00730cd430385730061008e2d0852d0482008a00ec6331141006e0178cbf1b2d00663b5800702f211c430986190bc217a42f686150c3628b43908cb10e260eac210801717d22edc2ef801b049a1c9413d8d730031006e3098615084201640e0801987e20062003c01d0072006c0bc89310e9a1164003804907ae017c30a8cf5186a3234388405f87ae183c23885fb038e36e4621866f0929012649884590bf616fc1ee861b1731001e4988459003a00e400d80070c1e11c42fd83d5079e1d0430a861b015233d200ec01d07de012200ec01d176e006c307817908e217ec4a68491022a189430d87ad0e4a21bc4f9855e8093007409a80390e5e35e42cc83870abe00bc0248144803b04d4238876b0b5a0eec39c83bd02f21eb401c801b08e205541c384591a060f1c00e861519ea323461a401d88e217ec00e878e80b7017c15040398036016c56c87950072006c02d8ad90a4611c4307894f076e25cc3cb813d19ca02c40d440398036016c56c852308e200e202dc61b1b7617a4460805b0c2a001c07b84710922108400b807f01420c1c1ec81550153145461a40a197b60ea203fc61b0b7d017e00f849680370c2423e82cd058617b40bc801b02b202a40598db517f60f2a00dc01b059a0b3c0df807e80370b3416580070042006c0bc84710e26189418e8494800f001c0bc85fb00be123c58c405f881e046a003c5a102f2364c02f80070be211c40e685a116fe1644050894c8047164c2c58596800f017c16682cf02f2168400387ad005e0e1c4a6400780be17c401180bf18e2001a05fc94d00be0b3416780230c260f040f8405f817e184c56c8135129a0fbc02f40bf8c1e008c3098ad9020e14ac28f852d0b42184c0bc84710bf600c43d6855e804705e43a6401d8052008c015855f003a183c07583ef08f60b3c0f48475068a266a01cc03912a102f62b0886a817735cc6228272816b212c67740a7827a049425640a388e225342dd84ac81230244049817903e9027e292854f16fe164204ec6010a91026e19d818f023102061938080813307fc1938000812f0e846738416812b274c13087de811f0d5c0f282ea81130aac3d0408383fe01e2008c51f0d4a0044334852081030af4359407f870e00ba03ec5170b82076c51f40798556076403c407384160002038c0fd00df076c16f82390a1a1ada036c1db1a7501ae27285cc80cf138c3aa406381361e0202fc525097d0176074805c80b318542624057854a0ab2029c5a10495013e0eb828105ad01360ed853b147a0b6a025c3331761011e1ce81db17fa1702021c1db0e2d010627083f4807f3454361400f8e1a003a01dc89f108a0ffc43e400f8a2600ec28a8629008600fc0078c8d0096013c2b180530f1a13ec27c85a30ade33fc04b8041080215c4023804d0a8625842f884d3027a0bc2026c4f90ac627aa023ccd90a8214f43ef804d135a083c680884505ee2d9a021c03f09f613e4025804f001e168c64685630ade33fc04b80530f1a01044c185710a2a010c314800f191a15bc3c68057198632f402c8047052e26b423a862680b333f410a40418ade33fc2b880d9071601943ea89550081014e64685a3001e012c02785630ade13e467f80970ae213ec2e78cf30552341402981f717ae01942a180418f2a027402285f10a2a059c2618d010081014e2d185cf0ac615bc2b88053105e))) (q (q (ReplayFast.packedGroup 6 0x27c01c806118b232c42d6818104f102460bc80b7015608ac04880ce8073027c0308038811303b4073857880c7260c0738047006a018c238860719da31e415985cd0c66018409e809f0959018e03181411401018e02380e703da03bc02380e703da03b404c86730172018c52a8a59066201ac044409985f611c430380e5017e026405080b307ae157a077c0ed01ce296c5928b1b019208645918b13091e17342aa857881db15d41f7840f1111039e2b284710ae6181c0738cb112920ec469880eb827a2802074ca0f148602e410440e78ade137c44440e597da01fc5f680e3800e224a009c89b1026038c07380e508da145c31481f9000e03e4009881705760b04176832d0ff5039e44584e11089039644584df10c1038e02c888a8117222c04588a081bb037444540d388d61222066c00f1125032e2e987cc80af015c449402f87d200ba064c3eb005d02e61f6802e816312dc285409f896e141a021c1610085025e20c804280ef131c021406189b2010a02cc4d70085013e30a8042807b000c0ce403b8006013a01cc509143e141a018cc43006100de001803c805b00146a6401f873a00ba003c8a1111600b42988007113e016402187ab108a00ec00f863510c1007e01b801f139e1c7428c842f0d421c5437d888b101a34a401c84eb02ea143a02cc3831115001e01b888b0706001a01bc88b005a00bc1cc839f1029001e00f803710c214ec445871f0d5a323444580070f62184c2cd83cb0a22137c207802d0a62211420187111af21664276830506a202c411487cd04be1e4a01bc01f111600b4298853b0e2a1bec2bd80430a520fdc40684eb193e2dfa00fc88b005a00dc30988a10b3607643d88179019a032404f801e806f22840ea81d90f6200dc02bc1db0f9900de2d3888b02f20334021800710c211b4016802f073e227c56680f906aa0bc401b80c9058e211401d84d500ee2e5a016c88b00ae2284065886100c20e0c02180b9191a211401683e5093601641d08bf10e3e1a7438a86fb181e11b400185d5101a12f444f83f90c26166c3a4879301f605d425984310d96232c375822701a61192016c86108da025c2b58c9f113613ac4bf87150e3a1bec350880d005a34a204bc861012e2112065c7630173228403087cd0172030e2b5889b12fe308463a40b981f228dc43080fd012b223c3c94061914202e444585a703aa15ac44d81db0f9a018438a8671012a173c2d783d3034a1fea04ac5a702f21eb428984fb09f22482030c73510c2228403083d511362fc41cc888b108a138404a80cb02f202e60ec87b0812b151c1c18ba880c30d3c02bc3d5113500e62368830800b222c2d380610172173c2b5803904860014289403980c202542d380b106a602a402b800f019a09cc01c874f0986310c6a1849880730d4c30b80388173018404a83530b4e02c430b848d019a010400786530172173c06180398be6179c16280388187185c5d38505018615ea05cc0610b4e003c44982290486227c483863e812b01842d38353001e185c24680410172134411482430682227c44985cf0b5e0a4c31f856b0ca5018603081b10a2501862d38353019a02c402b800f06e202542d383530162010400788930c2e123403080e30f9902561a98639065a350c04a86de81c7076c07140618b4e0d4c06680b10082003c1ca8c4300c1038e44f879310c20b74422403f8b4209cc01f827881c336e436b40df873600ba06ec4e30152228206dc4af005d0366020888a81af077416f405b80b6295a01cc05b0071035602d81d281a3016c1be403180b600c2067c05b04e1033602d84728197016c0c3408b80b6022a064c05b040d031e02d8200818b016c18140c380b6155a060c05b16f102fe02d8d5a8177016c69e40b180b63472054c05b072d029e02d8c248143016c5e1409980b62dda047c05b13e5021e02d886e8107159c404407f802a228203cc05b097501a61cf802e8083016c020406387ce00ba02dc6210a2a367a02ac359187100be02a802f1051015641780550ade20b202ac82700aa000c00b8545105e1f6404181ff00b61e6a02ac7b7104e20bc03e8bed0fb100be4178569105900b61cc859e8053076444940278aea005e15c8017105d007e2bd800f0af9005e00b8387186200a400f8027065a0c6c31b87eb0285009e00f801700520e1c61882c30bfa03dc1968135025a0ea417e80550391007e00b8027003e0e1c61882c3065a04d44d089f10fae1d42014c01f070e30c4161802f00d22f641b44027870e009c00f838718621f5c18d402787ba0f6c10181a2803f255c1a8838707860e1c014801f12ae0d44196832f0c5a292c03183c8802f17f403f839300420b0c013802d071e021c00b85d900560e443c7886f0c120cb403c857b011e098a043c07f07260e44010802b004e00b416185fd01ee0cb4050886f0bb21e3c30483e10fae13bc03c857b011e14fc127407f865a01fc01780af07b601a40d1407f858617f407b83a900fe0ae40438b9f0aaa2b4c22081ad094608b40ef836f0c5a144c41089d6810f0ae460d82c30af60f7404783e280ff0ae407b82c30afe023c1598603046901e630485530af901d661f80ba80e702ac4bb869509ba346202fc36505dd0166275851280170dac398800a80070ca4001404d8ade0056007888a8007005407b80030aea) (ReplayFast.packedGroup 6 0xac004c0fd00110046448800b00322232005c0130016004402687908027006c00680110b56187c2a2835b00ea00540ff809b00ce004a00ac011001a01343fc40118022002c00a888f0f0d004600a888080170084015801b001a008c3fc80250b5605bc00580fd0a8a18040ff801d01021abc3ae881106a6004444e851b0139008e010801511210086012800b005603f400d8015009a00343f8860103fe007404086b703761a844408041004220f4694800701bd006e006802b003600a43fc401b802a00ac02687a7044a1fc200ac027001a00ac00d80fd002a1d9c00a888f0fdd007e00687f8803700ac65a802b03b61c7c35c801a802b00ac28b81db00462f840ff81db0c02120c00f8014805700ac02687ca80571f143e5802500321f1c28b80070f7a01a429980190f8e00343da860103fe145c4bc4029844a1eba013c00b004b260c44480070025008e0dc8c728007000c05a401f80061ac200ec0031475006e00182de802f000c62586b50d360aac0eb82bd000200ec5b68899000a005c44880c9016900162b28004803315a4002401783da00d431782b31639004e00288890ade220400087c30026005c1cc801f107213945f6856909221fbc441846917c1005e0028013003600043e188890ade22045f685690fde220c036833d03fe005639184f48027001400087c3065622242b7888110aa01a400981db00e21e0c03c8839026e1c7c35c8c8717da1fba009c005111215bc440885500d200043e18807000a15bc44083130ad2220a007c56d0009002e002800d0fc600043de885f0ade15a40058858800300141998000801b2fb4002400b80fa216a004c00300d201ba003c575000900060028001001a000c0008889000a15d40058007001229d45aa80b916ad001e003836a801700140058001001b009c444400b801600041af400b800a001c2ba888900030014005800d001e0d7400985730b62179c000893d14960d4402880530cbe0092000c00500260034005856d187e15d4007826b000600040ff87f880270014007800d000e000c50084c10012011c2d887fd0c0a036c53d89f116be00bc5b1400f800a003450085b10c0a004c003800906d6000c007401387e600140098575001a002c2d88605187e28040018001006e08ac36940138a2a0014006836b0c620d442d885e70cbd003e53a8b57019227c45a8400d85720012005c019000900260048333000900260028aed0012012c08781f700e60612004c005001207dc032804500bd00260028a01015e02ac00487330162016428a400981562bb400b800706d6144c005813b12da0d7c20f80030011002e05780ab002e051c09c802b07b5001e0028017000e0ccc0074007800a0d4416289570c2e005c1998985020a0bac00381e516f614f423c800d01061f9a003c005066616c40028351058a261419982eb002e00343e9811300a6002c0038680801f0dd4525813b131e0152006c0ad03ee052a005c2c506a20bac00b800b0019001e2e780050c0e0ba2002c88b1306228400980070f9a222c4308015001e308437c88930d720074409800501161ec406580d6803b222c007817b11250056445801d10d600b404a401399fe218400387cd0046222c007889300d2224c02b80c2800f0054002888b10c21eac42288130026227c003804f00b219ea003c7ab108a0d5c01983ff1116003c44983a1003a21ac23585a70c36138c3c98153000e06343c580488027222c0078893003a0d5c00280c70062016c00987930ad614a40a982bf02c500563d580150f621e4c422807b10c20aac445800f112600a434c8785021a1aac2e88517003a21ac37a8487113615ac06d40159776022c42287b110c2204c1558015112600a435d825d113d00c602c80c6805b03f4069400591420014445802180b202a2002c02d029e008444f88a1000a01fc44983530c2e00c449e822901b22114003c5191452222c003872b091a11bc3514031805a053c03f88930042227c45080dd0062008c06c801d08de218442284170de62dca018c8a106a6185c01c402d914200141a9834d04520d2c15d8b9500fe224c010889f0a32185c445800701b2123405e846f108a0ffc2c34021914200146d8807f01ba0d4c30b802d04861cdc05286f712220d342dc85f30bce0b4c01f80210062069c021805d082602ec65b405d89ee1a5a018c6f70b7236c40fe89210062170a010c5b904860d4c30b8275011a083415780c5004201da01fc8a1000a1cdc48880dd06a6185c01f808d104900fe02e8039891a222a010c09300421a5a018c2430c460b4c1a9834d014a02ac0428d7f012e32fa011c0cb10c1007600380cd1115006e00d80e3009a228400dc01b129a0fbc00d894d00461c64073801b0c66008c30380a302662524030847110e229344a68d791afe04fc51b80af003a03a43c14023803628dc2e2401b81ca018c00d84df02fa008a00dc06302f20454238891901f2011c073860701ca006c2d385cd00d618cc3d2861b00c2123c06a832300621254392808701a208a412182bb0f860b64440888510721a3435a401b81ce011c031808901c2041c08a84711232181c1eb80eb095a006c09281b5014e32c200dc4710c0e03ac25680e7008e018c04480e107ae157c1ec8107022a149c0bc891901da039400d836b19ea00c4047803f0122)) (q (ReplayFast.packedGroup 2 0x2a001c0010016000c02680051131000e001801911220024015800d1112016c3d78017003d003644e8d9b003d000e0058015001200ac005800d111a1fcc03482bd0b82076c01e86b50006225c33c87a90c2604dc060883e801300ac0088027002600240058788802b009442d40138022004c00c87908027) (ReplayFast.packedGroup 0 0xc00780011132001c00140018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25388 : (runProg 6 (evenMask 217) (s25388,get4 s25388 0) p25388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h20 h32 h64 h76 h80 h84 h96 h99 h104 h108 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s25388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5559 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,Z6548,Z943,Z943⟩,Z1885,(R u57 Z3033 57)⟩,⟨⟨Z270,(R (R (R Z5842 u48 48) u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1135 7),Z6884,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,Z3454⟩,⟨⟨(R Z464 u12 12),Z6078,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1369,(R Z7413 u80 80),Z1369,Z1369⟩,(R Z2448 u127 127),Z3727⟩,⟨⟨Z685,(R Z6294 u80 80),Z685,Z685⟩,(R u64 (R u32 Z1626 32) 64),Z2719,(R (R Z5040 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5691 u48 48) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z984 20),(R Z6610 u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,Z1922,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z6922,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u99 Z2226 99),Z3519⟩,⟨⟨(R Z514 u12 12),Z6116,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z7540,Z1393,Z1393⟩,(R u121 Z2541 121),Z3784⟩,⟨⟨(R u7 Z722 7),Z6352,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1729,(R u126 Z2807 126),(R (R Z5295 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5748 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,Z6713,Z1056,Z1056⟩,Z1975,Z3351⟩,⟨⟨(R u7 Z335 7),Z5988,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z6995,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2323,Z3591⟩,⟨⟨(R u76 Z586 76),Z6168,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1484,Z7688,Z1484,Z1484⟩,(R u116 Z2602 116),Z3868⟩,⟨⟨(R u65 Z840 65),Z6400,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1758,(R Z2873 u127 127),(R (R Z5401 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6808,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2053 u56 56),Z3390⟩,⟨⟨(R u1 Z392 1),Z6032,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z7097,Z1316,Z1316⟩,(R u126 Z2388 126),Z3675⟩,⟨⟨Z641,Z6224,Z641,Z641⟩,⟨(R u32 Z1555 32),(R Z7754 u104 104),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u99 Z2659 99),Z4929⟩,⟨⟨Z897,Z6472,Z897,Z897⟩,(R u99 (R Z1816 u67 67) 99),(R u121 Z2954 121),(R Z5466 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5576 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6560,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1895,(R u121 Z3048 121)⟩,⟨⟨Z289,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1143 7),Z6888,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2161 u46 46) u58 58),Z3470⟩,⟨⟨Z472,(R Z6086 u108 108),Z472,Z472⟩,⟨Z1375,(R Z7444 u80 80),Z1375,Z1375⟩,(R Z2452 u127 127),Z3739⟩,⟨⟨(R Z701 u80 80),(R Z6308 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u65 Z1692 65),Z2757,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5701 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z6656 u104 104),Z1023,Z1023⟩,Z1928,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z318 71),Z5962,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z6928 u108 108),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,Z2234,Z3525⟩,⟨⟨Z519,Z6124,Z519,Z519⟩,⟨(R u32 (R u20 Z1399 20) 32),Z7577,(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,(R u121 Z2548 121),Z3806⟩,⟨⟨(R u71 Z745 71),Z6362,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1739,(R u126 Z2815 126),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5761 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z6732,Z1070,Z1070⟩,(R u7 Z1986 7),Z3359⟩,⟨⟨(R u7 Z339 7),Z5996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z7055,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2334,Z3632⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z6180,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1495,(R Z7701 u108 108),Z1495,Z1495⟩,(R (R Z2637 u35 35) u52 52),Z4313⟩,⟨⟨(R u65 Z849 65),Z6412,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1762,Z2908,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z6825 u108 108),Z1109,Z1109⟩,Z2083,Z3417⟩,⟨⟨(R u65 Z421 65),Z6040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z7217,Z1331,Z1331⟩,(R u126 Z2394 126),Z3690⟩,⟨⟨Z649,Z6240,Z649,Z649⟩,⟨Z1591,(R Z7782 u104 104),Z1591,Z1591⟩,(R u116 Z2697 116),Z4968⟩,⟨⟨Z910,Z6484,Z910,Z910⟩,Z1831,(R u121 Z2958 121),(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5585 u56 56) u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),Z6580,(R u20 Z971 20),(R u20 Z971 20)⟩,Z1902,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z294,(R (R (R Z5861 u56 56) u63 63) u127 127),Z294,Z294⟩,⟨(R u7 Z1149 7),Z6892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2183 u108 108),Z3498⟩,⟨⟨(R u76 Z479 76),Z6100,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1381,Z7491,Z1381,Z1381⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3757⟩,⟨⟨Z705,(R Z6318 u80 80),Z705,Z705⟩,(R u99 (R u65 Z1700 65) 99),Z2766,(R (R (R Z5055 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5715 u60 60),Z35,Z35⟩,⟨Z1038,(R (R Z6674 u104 104) u108 108),Z1038,Z1038⟩,(R (R Z1950 u46 46) u54 54),Z3320⟩,⟨⟨(R u71 Z324 71),(R Z5970 u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6938 u80 80),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2264 u12 12) u48 48),Z3564⟩,⟨⟨(R u76 Z525 76),Z6136,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),Z7589,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2560,Z3825⟩,⟨⟨(R u71 Z751 71),Z6378,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1746,Z2837,(R (R (R Z5312 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5769 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z6789 u80 80) u108 108),Z1075,Z1075⟩,(R u7 Z1997 7),Z3376⟩,⟨⟨(R u7 Z343 7),(R Z6010 u104 104),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z7063 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2345,Z3641⟩,⟨⟨Z606,Z6192,Z606,Z606⟩,⟨(R u126 Z1533 126),Z7733,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u116 Z2646 116),Z4469⟩,⟨⟨(R u65 Z856 65),(R Z6432 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u99 Z1794 99),(R u57 Z2945 57),Z5423⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5822 u48 48) u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z6834 u104 104),Z1123,Z1123⟩,(R u121 Z2112 121),Z3427⟩,⟨⟨(R u65 Z428 65),Z6048,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z7297 u80 80),Z1339,Z1339⟩,(R (R Z2426 u48 48) u63 63),Z3696⟩,⟨⟨Z653,Z6254,Z653,Z653⟩,(R (R Z1604 u96 96) u127 127),(R u116 Z2704 116),Z5008⟩,⟨⟨(R Z914 u84 84),Z6512,(R Z914 u84 84),(R Z914 u84 84)⟩,(R u99 Z1848 99),(R u121 Z2962 121),(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5670 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z6592,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1914,(R u126 Z3197 126)⟩,⟨⟨Z298,(R (R (R Z5867 u56 56) u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z6897 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2188 u108 108),Z3509⟩,⟨⟨Z483,Z6108,Z483,Z483⟩,⟨Z1389,Z7512,Z1389,Z1389⟩,(R u57 Z2512 57),Z3778⟩,⟨⟨(R u7 Z714 7),(R (R Z6334 u80 80) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,Z2771,Z5227⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z6690 u108 108),Z1049,Z1049⟩,(R Z1971 u104 104),Z3324⟩,⟨⟨(R u71 Z331 71),Z5978,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6974,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2310,Z3570⟩,⟨⟨(R Z545 u67 67),(R Z6152 u104 104),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1461,Z7594,Z1461,Z1461⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩,⟨⟨Z811,(R Z6386 u108 108),Z811,Z811⟩,Z1753,Z2854,(R Z5371 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5778 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z6798,Z1082,Z1082⟩,(R u99 (R u71 Z2021 71) 99),Z3384⟩,⟨⟨(R u71 Z366 71),Z6020,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7073 u80 80),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u126 Z2380 126),Z3666⟩,⟨⟨Z623,Z6212,Z623,Z623⟩,⟨(R u126 Z1545 126),Z7738,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2652,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u20 Z877 20),Z6454,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u99 Z1808 99),(R u121 Z2950 121),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨Z259,(R (R Z5834 u63 63) u127 127),Z259,Z259⟩,⟨Z1127,(R Z6843 u104 104),Z1127,Z1127⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨Z440,Z6060,Z440,Z440⟩,⟨Z1347,(R (R Z7303 u80 80) u108 108),Z1347,Z1347⟩,Z2432,Z3715⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6276 u104 104),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u32 Z1614 32),(R u116 (R Z2715 u84 84) 116),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u20 Z919 20),Z6532,(R u20 Z919 20),(R u20 Z919 20)⟩,Z1873,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5507 u56 56) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z6550 u104 104),Z958,Z958⟩,Z1888,(R u57 Z3034 57)⟩,⟨⟨Z271,(R (R (R Z5846 u48 48) u63 63) u127 127),Z271,Z271⟩,⟨(R u7 Z1137 7),Z6885,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2145,Z3456⟩,⟨⟨(R u76 Z467 76),Z6080,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1370,(R (R Z7418 u80 80) u104 104),Z1370,Z1370⟩,Z2449,Z3732⟩,⟨⟨Z686,(R Z6296 u80 80),Z686,Z686⟩,Z1659,Z2735,(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z987 20),Z6626,(R u20 Z987 20),(R u20 Z987 20)⟩,Z1923,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z315 7),Z5954,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z6923,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u99 Z2230 99),Z3521⟩,⟨⟨(R Z515 u12 12),Z6118,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1394,(R Z7541 u104 104),Z1394,Z1394⟩,(R u121 Z2542 121),Z3786⟩,⟨⟨(R u7 Z723 7),Z6354,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1734,(R u126 Z2809 126),(R (R Z5296 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5749 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z6715,Z1058,Z1058⟩,(R Z1976 u104 104),Z3352⟩,⟨⟨(R u7 Z336 7),Z5990,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z6996 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2325,Z3610⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6172,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1485,Z7689,Z1485,Z1485⟩,Z2611,Z3875⟩,⟨⟨(R u65 Z843 65),Z6404,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1759,(R Z2875 u127 127),(R (R (R Z5402 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5794 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1103,Z6810,Z1103,Z1103⟩,(R (R Z2054 u48 48) u56 56),Z3412⟩,⟨⟨(R u1 Z398 1),Z6034,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z7158 u104 104),Z1317,Z1317⟩,(R u126 Z2390 126),Z3677⟩,⟨⟨Z644,Z6232,Z644,Z644⟩,⟨(R u32 Z1558 32),(R (R Z7759 u104 104) u108 108),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u116 Z2693 116),Z4955⟩,⟨⟨Z899,(R Z6474 u104 104),Z899,Z899⟩,(R u99 (R Z1817 u67 67) 99),(R u121 Z2955 121),(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5580 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z6566,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1897,(R u121 Z3058 121)⟩,⟨⟨Z291,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z291,Z291⟩,⟨(R u7 Z1145 7),Z6889,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2167,Z3471⟩,⟨⟨Z476,Z6090,Z476,Z476⟩,⟨Z1376,(R (R Z7449 u80 80) u108 108),Z1376,Z1376⟩,(R Z2453 u127 127),Z3750⟩,⟨⟨(R Z702 u80 80),(R Z6310 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u65 Z1694 65),Z2758,(R Z5051 u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5704 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z6660 u108 108),Z1025,Z1025⟩,Z1931,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u71 Z320 71),Z5964,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z6933 u80 80),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,(R u99 Z2235 99),Z3530⟩,⟨⟨(R u76 Z520 76),Z6128,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u32 (R u20 Z1405 20) 32),Z7578,(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,(R u121 Z2550 121),Z3808⟩,⟨⟨(R u71 Z746 71),Z6366,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1740,(R u126 Z2816 126),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5766 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z6733 u80 80),Z1072,Z1072⟩,(R u7 Z1987 7),Z3372⟩,⟨⟨(R u7 Z340 7),Z5998,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z7058,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2336,Z3633⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z6182,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1496,(R Z7707 u104 104),Z1496,Z1496⟩,(R u116 (R u99 Z2642 99) 116),Z4316⟩,⟨⟨(R u65 Z851 65),Z6416,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1763,(R u116 Z2911 116),(R (R (R Z5416 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5816 u60 60) u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z6828,Z1114,Z1114⟩,(R u57 Z2086 57),Z3422⟩,⟨⟨(R u65 Z422 65),(R Z6042 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z7248,Z1336,Z1336⟩,Z2401,Z3691⟩,⟨⟨Z650,Z6244,Z650,Z650⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z7787 u104 104) u108 108),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u116 Z2698 116),Z4971⟩,⟨⟨(R Z911 u84 84),Z6492,(R Z911 u84 84),(R Z911 u84 84)⟩,Z1833,(R u121 Z2959 121),(R Z5489 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5586 u60 60) u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z972 20),(R Z6584 u104 104),(R u20 Z972 20),(R u20 Z972 20)⟩,Z1903,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z295,(R (R (R Z5862 u60 60) u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1158 71),Z6893,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2185 u108 108),Z3501⟩,⟨⟨(R u76 Z480 76),Z6102,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1384,(R Z7496 u104 104),Z1384,Z1384⟩,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z3763⟩,⟨⟨(R u7 Z707 7),(R Z6328 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u99 (R u65 Z1701 65) 99),Z2767,(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5725 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z6680 u104 104),Z1044,Z1044⟩,Z1955,Z3321⟩,⟨⟨(R u71 Z325 71),(R Z5972 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z6941 u80 80) u104 104),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R (R (R Z2267 u12 12) u48 48) u60 60),Z3566⟩,⟨⟨(R u76 Z526 76),Z6138,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1436 76),Z7591,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3830⟩,⟨⟨(R Z754 u80 80),Z6380,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1749,(R Z2848 u56 56),(R Z5325 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5772 u48 48) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z6793,Z1076,Z1076⟩,(R u99 (R u71 Z2016 71) 99),Z3378⟩,⟨⟨(R u7 Z344 7),(R Z6012 u104 104),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z7064 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2346,Z3661⟩,⟨⟨Z609,Z6194,Z609,Z609⟩,⟨(R u126 Z1535 126),Z7735,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u116 (R u99 Z2647 99) 116),(R Z4485 u48 48)⟩,⟨⟨Z859,Z6440,Z859,Z859⟩,(R u99 Z1796 99),(R u57 Z2947 57),Z5427⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5827 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z6835 u108 108),Z1124,Z1124⟩,(R u121 Z2115 121),Z3428⟩,⟨⟨(R u65 Z430 65),Z6050,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z7298 u80 80),Z1340,Z1340⟩,(R Z2427 u63 63),Z3707⟩,⟨⟨Z654,Z6256,Z654,Z654⟩,(R Z1605 u127 127),(R u116 Z2706 116),(R Z5010 u60 60)⟩,⟨⟨Z915,(R Z6516 u104 104),Z915,Z915⟩,(R u116 (R u99 Z1854 99) 116),(R u121 Z2963 121),(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5679 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z978 20),Z6600,(R u20 Z978 20),(R u20 Z978 20)⟩,Z1919,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5868 u60 60) u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z6898,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2189,Z3512⟩,⟨⟨Z486,(R Z6110 u80 80),Z486,Z486⟩,⟨Z1390,(R Z7517 u104 104),Z1390,Z1390⟩,(R u57 Z2518 57),Z3780⟩,⟨⟨(R u7 Z716 7),(R (R Z6336 u80 80) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1723,(R u126 Z2800 126),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5741 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z6692 u108 108),Z1051,Z1051⟩,(R Z1972 u104 104),Z3326⟩,⟨⟨(R u71 Z332 71),Z5980,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z6984,Z1235,Z1235⟩,(R (R Z2316 u46 46) u61 61),Z3572⟩,⟨⟨(R u76 Z574 76),(R Z6154 u108 108),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7596,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3854⟩,⟨⟨(R u1 Z814 1),Z6390,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1755,Z2855,(R Z5375 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5782 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z6801 u104 104),Z1088,Z1088⟩,(R u99 (R u71 Z2022 71) 99),Z3385⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z6026,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1312 u58 58),(R Z7074 u80 80),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u126 Z2382 126),Z3668⟩,⟨⟨Z625,(R Z6214 u104 104),Z625,Z625⟩,⟨(R u126 Z1546 126),Z7742,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u99 Z2655 99),(R Z4716 u60 60)⟩,⟨⟨(R u20 Z879 20),Z6456,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u99 (R Z1813 u67 67) 99),(R u121 Z2951 121),(R Z5457 u48 48)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5836 u56 56) u63 63) u127 127),Z267,Z267⟩,⟨Z1128,(R Z6844 u108 108),Z1128,Z1128⟩,(R u121 Z2125 121),Z3445⟩,⟨⟨Z458,Z6062,Z458,Z458⟩,⟨Z1349,Z7322,Z1349,Z1349⟩,Z2434,Z3716⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6278 u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u64 (R u32 Z1615 32) 64),(R u116 (R Z2716 u84 84) 116),(R Z5036 u48 48)⟩,⟨⟨(R u20 Z922 20),Z6536,(R u20 Z922 20),(R u20 Z922 20)⟩,Z1876,(R u126 (R u121 Z2997 121) 126),(R (R (R Z5508 u60 60) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5565 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z6554 u108 108),Z961,Z961⟩,Z1893,(R u121 Z3046 121)⟩,⟨⟨Z285,(R (R (R Z5849 u48 48) u63 63) u127 127),Z285,Z285⟩,⟨(R u7 Z1139 7),(R Z6886 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2151,Z3458⟩,⟨⟨(R u76 Z469 76),(R Z6082 u104 104),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1372,(R (R Z7419 u80 80) u108 108),Z1372,Z1372⟩,(R Z2450 u127 127),Z3733⟩,⟨⟨(R Z699 u80 80),(R Z6300 u80 80),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u1 Z1666 1),(R (R Z2741 u54 54) u61 61),(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5696 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u52 52),Z6628,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,Z1924,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z316 7),Z5956,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z6924,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u99 Z2232 99),Z3522⟩,⟨⟨(R Z517 u12 12),Z6120,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 Z1395 32),(R (R Z7557 u104 104) u108 108),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u121 Z2544 121),Z3801⟩,⟨⟨(R u7 Z725 7),Z6356,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1735,(R u126 Z2812 126),(R (R (R Z5297 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5752 u60 60) u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R Z6716 u80 80),Z1064,Z1064⟩,Z1977,Z3353⟩,⟨⟨(R u7 Z337 7),Z5992,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z7003,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2326,Z3613⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z6176 u80 80),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1487,(R Z7692 u104 104),Z1487,Z1487⟩,Z2613,Z3881⟩,⟨⟨(R u65 Z845 65),Z6408,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1760,(R Z2876 u127 127),(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5795 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1105,(R Z6813 u104 104),Z1105,Z1105⟩,(R (R Z2055 u48 48) u56 56),Z3413⟩,⟨⟨(R u65 Z415 65),Z6036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z7179,Z1322,Z1322⟩,(R u126 Z2391 126),Z3679⟩,⟨⟨Z646,(R Z6236 u80 80),Z646,Z646⟩,⟨(R Z1579 u63 63),(R Z7772 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u116 Z2694 116),(R Z4959 u48 48)⟩,⟨⟨Z908,(R Z6476 u104 104),Z908,Z908⟩,Z1818,(R u121 Z2956 121),(R (R Z5480 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5581 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z6568,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1898,(R u121 Z3059 121)⟩,⟨⟨Z292,(R (R Z5856 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1146 7),Z6890,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2171,Z3472⟩,⟨⟨(R u76 Z477 76),Z6092,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1377,(R (R Z7457 u80 80) u108 108),Z1377,Z1377⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3754⟩,⟨⟨Z703,(R Z6312 u80 80),Z703,Z703⟩,(R u65 Z1695 65),Z2761,(R Z5052 u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5706 u56 56) u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,Z6664,Z1027,Z1027⟩,Z1937,Z3318⟩,⟨⟨(R u71 Z321 71),Z5966,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z6936 u80 80),Z1212,Z1212⟩,(R Z2238 u108 108),Z3534⟩,⟨⟨(R u76 Z522 76),Z6130,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1423 76),(R Z7584 u108 108),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u121 Z2551 121),Z3823⟩,⟨⟨(R u71 Z748 71),Z6368,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1743,(R u126 Z2818 126),(R (R Z5310 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5767 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R Z6764 u80 80),Z1073,Z1073⟩,(R u7 Z1992 7),Z3373⟩,⟨⟨(R u7 Z341 7),Z6006,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z7059,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2342,Z3635⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z6184,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1497,(R Z7708 u108 108),Z1497,Z1497⟩,(R u116 Z2643 116),Z4405⟩,⟨⟨(R u65 Z853 65),Z6418,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1764,(R u116 Z2917 116),(R (R (R Z5417 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5818 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z6829,Z1115,Z1115⟩,(R u57 Z2089 57),Z3424⟩,⟨⟨(R u65 Z424 65),(R Z6044 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z7262,Z1337,Z1337⟩,(R Z2423 u48 48),Z3692⟩,⟨⟨Z651,Z6248,Z651,Z651⟩,(R (R Z1602 u96 96) u127 127),(R u116 Z2700 116),Z4975⟩,⟨⟨(R Z912 u84 84),Z6496,(R Z912 u84 84),(R Z912 u84 84)⟩,Z1836,(R u121 Z2960 121),(R (R Z5492 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5655,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z6586 u108 108),(R u20 Z973 20),(R u20 Z973 20)⟩,Z1905,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z296,(R Z5864 u60 60),Z296,Z296⟩,⟨(R u71 Z1161 71),Z6895,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2186 u108 108),Z3503⟩,⟨⟨(R u76 Z481 76),Z6104,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1385,(R Z7497 u108 108),Z1385,Z1385⟩,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z3775⟩,⟨⟨(R u7 Z710 7),(R (R Z6330 u80 80) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1703 65),Z2769,(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5731 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z6686 u104 104),Z1046,Z1046⟩,Z1957,Z3322⟩,⟨⟨(R u71 Z326 71),Z5974,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),(R (R Z6942 u80 80) u108 108),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R (R Z2268 u12 12) u48 48) u60 60),Z3568⟩,⟨⟨(R u76 Z529 76),Z6148,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z7592 u104 104),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨(R u32 Z761 32),(R Z6382 u104 104),(R u32 Z761 32),(R u32 Z761 32)⟩,Z1750,(R Z2851 u63 63),(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z6795,Z1077,Z1077⟩,(R u71 Z2018 71),Z3380⟩,⟨⟨(R u71 Z361 71),(R Z6014 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1282,(R Z7069 u80 80),Z1282,Z1282⟩,Z2347,Z3663⟩,⟨⟨Z620,Z6196,Z620,Z620⟩,⟨(R u126 Z1536 126),(R Z7736 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u116 (R u99 Z2649 99) 116),(R Z4487 u48 48)⟩,⟨⟨Z864,Z6448,Z864,Z864⟩,(R u99 Z1799 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5831 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,Z6839,Z1125,Z1125⟩,(R u121 Z2117 121),Z3430⟩,⟨⟨(R u65 Z431 65),Z6052,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z7299 u80 80),Z1341,Z1341⟩,Z2428,Z3710⟩,⟨⟨Z657,Z6260,Z657,Z657⟩,(R u32 Z1611 32),(R u116 Z2709 116),(R Z5014 u48 48)⟩,⟨⟨(R Z916 u84 84),(R Z6520 u108 108),(R Z916 u84 84),(R Z916 u84 84)⟩,(R u116 Z1860 116),(R u121 Z2964 121),(R Z5504 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5680 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z981 20),Z6606,(R u20 Z981 20),(R u20 Z981 20)⟩,Z1920,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5870 u56 56) u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z6900,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2196,Z3515⟩,⟨⟨Z491,(R Z6112 u80 80),Z491,Z491⟩,⟨Z1391,(R Z7518 u108 108),Z1391,Z1391⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R u7 Z719 7),(R Z6340 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1724,(R u126 Z2803 126),Z5288⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5742 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R Z6700 u108 108),Z1053,Z1053⟩,(R Z1973 u104 104),Z3328⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5982,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1239 57),Z6992,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2318 u46 46) u61 61),Z3574⟩,⟨⟨(R u76 Z575 76),Z6160,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1479,(R Z7601 u108 108),Z1479,Z1479⟩,(R u116 Z2590 116),Z3861⟩,⟨⟨(R u1 Z817 1),Z6392,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1756,Z2864,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5784 u60 60),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6802 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u71 Z2023 71),Z3386⟩,⟨⟨Z387,Z6028,Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z7077 u80 80) u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2384 126),Z3670⟩,⟨⟨Z631,(R Z6216 u104 104),Z631,Z631⟩,⟨Z1553,(R Z7743 u104 104),Z1553,Z1553⟩,(R u99 Z2656 99),(R (R (R Z4728 u56 56) u63 63) u127 127)⟩,⟨⟨Z882,Z6460,Z882,Z882⟩,(R u99 (R Z1814 u67 67) 99),(R u121 Z2952 121),(R Z5462 u60 60)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5837 u60 60) u63 63) u127 127),Z268,Z268⟩,⟨Z1129,(R Z6852 u108 108),Z1129,Z1129⟩,(R u121 Z2126 121),Z3446⟩,⟨⟨Z459,Z6068,Z459,Z459⟩,⟨Z1358,Z7353,Z1358,Z1358⟩,Z2438,Z3725⟩,⟨⟨Z683,Z6284,Z683,Z683⟩,(R u64 (R u32 Z1616 32) 64),(R u116 (R Z2717 u84 84) 116),(R Z5037 u48 48)⟩,⟨⟨(R u20 Z924 20),Z6538,(R u20 Z924 20),(R u20 Z924 20)⟩,Z1877,(R u126 (R u121 Z2998 121) 126),(R (R Z5550 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z6558,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1894,(R u121 Z3047 121)⟩,⟨⟨Z286,(R (R (R Z5850 u48 48) u56 56) u60 60),Z286,Z286⟩,⟨(R u7 Z1141 7),Z6887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2157 u46 46) u58 58),Z3469⟩,⟨⟨(R u76 Z470 76),(R Z6084 u104 104),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1373,(R (R Z7440 u80 80) u108 108),Z1373,Z1373⟩,(R Z2451 u127 127),Z3738⟩,⟨⟨(R Z700 u80 80),(R Z6304 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u99 (R u65 Z1689 65) 99),(R (R Z2744 u54 54) u61 61),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5697 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z6654 u104 104),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,Z1925,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z317 7),Z5958,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z6927 u104 104),Z1182,Z1182⟩,(R u99 Z2233 99),Z3524⟩,⟨⟨(R Z518 u12 12),Z6122,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u20 Z1396 20),Z7568,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨(R u71 Z742 71),Z6360,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1738,(R u126 Z2813 126),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5759 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R Z6727 u108 108),Z1067,Z1067⟩,(R u7 Z1981 7),Z3355⟩,⟨⟨(R u7 Z338 7),Z5994,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z7004 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2330,Z3620⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z6178,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1490,(R Z7693 u108 108),Z1490,Z1490⟩,(R Z2635 u52 52),(R Z4248 u60 60)⟩,⟨⟨(R u65 Z847 65),Z6410,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1761,(R Z2877 u127 127),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5800 u48 48) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z6814 u108 108),Z1108,Z1108⟩,(R (R Z2056 u48 48) u56 56),Z3415⟩,⟨⟨(R u65 Z418 65),Z6038,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z7185,Z1328,Z1328⟩,(R u126 Z2393 126),Z3689⟩,⟨⟨Z647,Z6238,Z647,Z647⟩,⟨Z1590,Z7775,Z1590,Z1590⟩,(R u116 Z2695 116),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z909,(R Z6478 u108 108),Z909,Z909⟩,Z1829,(R u121 Z2957 121),(R Z5481 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5583 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u67 67),Z6572,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1899,(R u121 Z3060 121)⟩,⟨⟨Z293,(R (R Z5859 u63 63) u127 127),Z293,Z293⟩,⟨(R u7 Z1148 7),Z6891,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2180,Z3475⟩,⟨⟨(R u76 Z478 76),Z6098,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1379,Z7490,Z1379,Z1379⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3756⟩,⟨⟨(R Z704 u80 80),(R Z6316 u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u99 (R u65 Z1698 65) 99),Z2764,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5707 u60 60) u63 63) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,Z6672,Z1032,Z1032⟩,(R (R Z1949 u46 46) u54 54),Z3319⟩,⟨⟨(R u71 Z322 71),Z5968,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z6937 u80 80),Z1224,Z1224⟩,Z2244,Z3563⟩,⟨⟨(R u76 Z523 76),Z6134,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1424,Z7588,Z1424,Z1424⟩,Z2556,Z3824⟩,⟨⟨(R u71 Z749 71),Z6370,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1744,Z2825,(R (R (R Z5311 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5768 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R Z6775 u108 108),Z1074,Z1074⟩,(R u7 Z1993 7),Z3375⟩,⟨⟨(R u7 Z342 7),Z6008,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z7060,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2344,Z3637⟩,⟨⟨Z599,Z6188,Z599,Z599⟩,⟨Z1498,(R (R Z7723 u104 104) u108 108),Z1498,Z1498⟩,(R u116 (R u99 Z2645 99) 116),(R Z4416 u60 60)⟩,⟨⟨(R u65 Z854 65),Z6428,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u99 Z1793 99),(R (R Z2928 u104 104) u128 128),Z5420⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5819 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z6831,Z1116,Z1116⟩,(R u57 Z2095 57),Z3425⟩,⟨⟨(R u65 Z427 65),Z6046,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z7294 u80 80),Z1338,Z1338⟩,(R (R Z2425 u48 48) u63 63),Z3694⟩,⟨⟨Z652,Z6252,Z652,Z652⟩,(R (R Z1603 u96 96) u127 127),(R u116 Z2703 116),Z4992⟩,⟨⟨(R Z913 u84 84),Z6500,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u116 (R u99 Z1847 99) 116),(R u121 Z2961 121),(R (R (R Z5493 u48 48) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5661 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z975 20),(R Z6588 u108 108),(R u20 Z975 20),(R u20 Z975 20)⟩,Z1911,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z297,(R (R Z5865 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z6896 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2187,Z3505⟩,⟨⟨(R u76 Z482 76),Z6106,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1388,Z7511,Z1388,Z1388⟩,(R u57 Z2509 57),Z3776⟩,⟨⟨(R u7 Z713 7),(R (R Z6332 u80 80) u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1704 65),Z2770,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5734 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R Z6688 u104 104),Z1047,Z1047⟩,Z1960,Z3323⟩,⟨⟨(R u71 Z330 71),Z5976,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6961,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2295,Z3569⟩,⟨⟨Z535,(R Z6150 u104 104),Z535,Z535⟩,⟨Z1447,(R Z7593 u108 108),Z1447,Z1447⟩,(R (R Z2584 u52 52) u58 58),Z3835⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z6384 u104 104),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1752,Z2852,(R (R Z5362 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5777 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z6796,Z1079,Z1079⟩,(R u71 Z2019 71),Z3382⟩,⟨⟨(R u71 Z363 71),Z6018,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7072 u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 Z2377 126),Z3665⟩,⟨⟨Z621,Z6200,Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z7737 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u99 Z2651 99),(R Z4624 u48 48)⟩,⟨⟨(R u20 Z875 20),Z6452,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u99 Z1805 99),(R u121 Z2949 121),(R Z5447 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z5832 u56 56),Z247,Z247⟩,⟨Z1126,Z6840,Z1126,Z1126⟩,(R u121 Z2121 121),Z3441⟩,⟨⟨Z436,Z6056,Z436,Z436⟩,⟨Z1346,(R (R Z7302 u80 80) u104 104),Z1346,Z1346⟩,Z2429,Z3713⟩,⟨⟨Z663,Z6272,Z663,Z663⟩,(R u32 Z1612 32),(R u116 (R Z2714 u84 84) 116),(R Z5029 u48 48)⟩,⟨⟨Z917,Z6524,Z917,Z917⟩,Z1871,(R u126 (R u121 Z2992 121) 126),(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5686 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),Z6608,(R u20 Z982 20),(R u20 Z982 20)⟩,Z1921,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5871 u60 60) u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z6919,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2210 u35 35),Z3517⟩,⟨⟨Z493,Z6114,Z493,Z493⟩,⟨Z1392,(R Z7535 u108 108),Z1392,Z1392⟩,(R u121 Z2538 121),Z3783⟩,⟨⟨(R u7 Z720 7),(R Z6348 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,(R u126 Z2806 126),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5746 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z6708,Z1054,Z1054⟩,(R Z1974 u104 104),Z3341⟩,⟨⟨Z334,Z5984,Z334,Z334⟩,⟨(R u57 Z1242 57),Z6993,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2320 u46 46) u61 61),Z3589⟩,⟨⟨(R u76 Z580 76),Z6166,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1481,(R Z7607 u104 104),Z1481,Z1481⟩,(R u116 Z2599 116),Z3866⟩,⟨⟨(R u1 Z823 1),Z6398,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1757,(R Z2872 u127 127),(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5787 u56 56) u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6807,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2052 u48 48),Z3388⟩,⟨⟨(R u1 Z389 1),Z6030,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z7078 u80 80) u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 Z2386 126),Z3674⟩,⟨⟨Z635,(R Z6218 u108 108),Z635,Z635⟩,⟨(R u32 Z1554 32),(R Z7744 u108 108),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u99 Z2658 99),(R (R (R Z4732 u60 60) u63 63) u127 127)⟩,⟨⟨Z895,Z6462,Z895,Z895⟩,(R u99 (R Z1815 u67 67) 99),(R u121 Z2953 121),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5841 u48 48) u60 60),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z6874 u104 104) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2128 121),Z3449⟩,⟨⟨(R Z462 u12 12),Z6070,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1363,Z7367,Z1363,Z1363⟩,Z2440,Z3726⟩,⟨⟨Z684,Z6292,Z684,Z684⟩,(R u32 Z1623 32),(R u116 (R Z2718 u84 84) 116),(R (R Z5039 u48 48) u56 56)⟩,⟨⟨(R u20 Z926 20),Z6546,(R u20 Z926 20),(R u20 Z926 20)⟩,Z1879,(R u57 Z3032 57),(R (R Z5558 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25388 ok25388)
