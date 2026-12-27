import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s35217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 909809595080851478) (lf 90117)) (node (lf 3825524773) (lf 1080976068271767576) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 7969903241739952013320) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 1080958477897957420) (lf 7453313356075991760928) (lf 221195)) (node (lf 7449485359) (lf 8633977032190565351452) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 1026930672914874440) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 738667311682322444) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1080973871060746312) (lf 882796793409601574) (lf 12013723795)) (node (lf 105015777091751) (lf 8855355984270085161004) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1117019159478976598) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 891797393312530452) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 774704900767711256) (lf 7453367415764194721854) (lf 88521223397517)) (node (lf 12819325103) (lf 1026920777310191670) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727093284) (lf 6125012661583527231496) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342663) (lf 6125012669280108625942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 105562444922904) (lf 7453205266386399789082) (lf 1138823)) (node (lf 7046832137) (lf 126450683035672) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745223) (lf 954868679890862144) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 882782497342128140) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1053942377691824182) (lf 7969903254934091546656) (lf 112710479126669)) (node (lf 16040583343) (lf 1080949679992782876) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 954875277229064268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500640313) (lf 7010555458514021908492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517546408279848181766) (lf 1035944471588290644) (lf 7453313361573549899818) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 8855464070661142249516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 8855491123045232099428) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522845) (lf 87967909806100) (lf 3522845) (lf 3522845))) (node (node (lf 35736342700049) (lf 918828887084204056) (lf 8781560013969997512772) (lf 35736342700049)) (node (lf 106115624206496) (lf 8855491097756464660534) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 7969714098252183502870) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 136348502523928) (lf 7453277323980437848090) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 7379472334386467536924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 1116998268757950528) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 7674521151578461880332) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 1080966174479351866) (lf 7453250307880231714852) (lf 1187975)) (node (lf 1080969475564880044) (lf 7084369473998944649260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716465226405969936) (lf 8855491109851092566092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 991297) (lf 7453376395475658784780) (lf 991297) (lf 991297))) (node (node (lf 31338296188949) (lf 136348502523990) (lf 828759095439196208) (lf 31338296188949)) (node (lf 136352328261814) (lf 9150422830154240180278) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 7305541231908302716936) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 909823886718533652) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 864793387331960856) (lf 1071975465952804952) (lf 11476967587)) (node (lf 46734412128323) (lf 8855337977568157040698) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755045) (lf 6494019600652427411464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 747680008495218710) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 1080949681804935196) (lf 6272631663363885400096) (lf 1122439)) (node (lf 130304007577771) (lf 9150422815860589019164) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033081294923) (lf 8633995070778330677320) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507124760752) (lf 6272613637970259607564) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 1080969473014235200) (lf 6789167522324991524902) (lf 9731940489)) (node (lf 12416606373) (lf 8633941012189639344172) (lf 12416606373) (lf 12416606373)) (node (lf 14295916691) (lf 8634112170965712289876) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 792716001010696212) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1117018060974129252) (lf 7453340390867895566392) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 8633977046484216512566) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 5682272789415183171592) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 936857579513495572) (lf 3440955) (lf 3440955))) (node (node (lf 15369281669) (lf 1053947873035026456) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 1053944574500323386) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098345) (lf 828737105206640648) (lf 8121098345) (lf 8121098345)) (node (lf 3285391) (lf 7453313350578433622038) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 8781587010278994346006) (lf 155659)) (node (lf 3288653833) (lf 1026937269984591896) (lf 3288653833) (lf 3288653833)) (node (lf 1035937878814244998) (lf 8412616123096857378880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 936823496263729160) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 864791193073483830) (lf 7674701306558673305632) (lf 1269899)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 1117002666804461640) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 7010510422517748121612) (lf 7986798647) (lf 7986798647))) (node (node (lf 945853788618670227) (lf 112159514902604) (lf 7969903258232626429990) (lf 945853788618670227)) (node (lf 135802102669463) (lf 8412670155297269645356) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713690646) (lf 1035953265466703962) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3277079) (lf 84669374873620) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 900805692213133336) (lf 891817186803892286) (lf 990879889489084556)) (node (lf 35738356228145) (lf 1116992771199778870) (lf 35738356228145) (lf 35738356228145)) (node (lf 130307497435301) (lf 7305604282303086018568) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 7010456384819777716246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 112159514787864) (lf 6272631660065350516762) (lf 1204363)) (node (lf 1400875) (lf 1035953265466703896) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8634031095177303195712) (lf 57729796874309) (lf 57729796874309)) (node (lf 110620845065368920025317422) (lf 972854491231715340) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 936836690403262496) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1080949679992815644) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 16712122552) (lf 7674638245168773726220) (lf 16712122552) (lf 16712122552))) (node (node (lf 12215050374) (lf 1080980467862077524) (lf 7453367404769078444074) (lf 12215050374)) (node (lf 66524816023607) (lf 9150620983040286703660) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 9150639029324633423974) (lf 16711885001) (lf 16711885001)) (node (lf 3277089) (lf 792724797103849492) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808763408) (lf 1053936877918584856) (lf 1071964470836527172) (lf 10625612834976808763408)) (node (lf 4765294659) (lf 864793388808405050) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 7969732104954111623176) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473751) (lf 6493992586751244533782) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 837755301926486044) (lf 7453313352777456877594) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8412490002516081475612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125705) (lf 9150611986836148224064) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211025) (lf 6272586616372495335436) (lf 7584211025) (lf 7584211025))) (node (node (lf 95667176423558) (lf 900825487919087680) (lf 7010555471708161441828) (lf 95667176423558)) (node (lf 1080969475564863632) (lf 8633895976193365557292) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14027432081) (lf 1026937269984608340) (lf 14027432081) (lf 14027432081)) (node (lf 3195139) (lf 7674755338759085572108) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846101) (lf 126450683035659) (lf 7453367408067613327408) (lf 48932092846101)) (node (lf 32439015923739) (lf 864791189785149494) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810593) (lf 630578721601978376) (lf 1810593) (lf 1810593)) (node (lf 3440941) (lf 1071953475719790612) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 102260353220632) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 8486421110491804434490) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 7969759126551875895304) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359079) (lf 7453250300183650320406) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 837764098019508268) (lf 7305658338692754096160) (lf 1122313)) (node (lf 130304007577765) (lf 864776896402423836) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291179273090748661770) (lf 954873078205808712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 7231844329804901122060) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 918844284475113544) (lf 6789194543922755797030) (lf 10805715081)) (node (lf 1507492) (lf 7822320301741961707564) (lf 1507492) (lf 1507492)) (node (lf 1531272257522516036) (lf 9150639019429028773972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 891795194289242132) (lf 3244301) (lf 3244301))) (node (node (lf 102265051635850) (lf 1053968765970890854) (lf 7453367412465659838520) (lf 102265051635850)) (node (lf 35738356244527) (lf 918834385582129206) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 936859778536783892) (lf 3211583) (lf 3211583))) (node (node (lf 3691307043) (lf 954873077803057176) (lf 3691307043) (lf 3691307043)) (node (lf 125908377182341) (lf 1080966172667232314) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 855758702970912776) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 7305766419586253045782) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 136348770959367) (lf 6051252716781923729434) (lf 548883)) (node (lf 7046750217) (lf 1117009263874179096) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 693631310173995020) (lf 15906726117) (lf 15906726117))) (node (node (lf 42333143932933) (lf 954863185889493046) (lf 7674728328156437577760) (lf 42333143932933)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 9150611991234194735176) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 747674510937079820) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187332) (lf 1053954472319729740) (lf 972868785957175334) (lf 10182981046451145187332)) (node (lf 105015642742935) (lf 94564040491052) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1053968763756265562) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 792721498568917012) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 85767946993688) (lf 7969930293024530235454) (lf 2214846487)) (node (lf 35737953509409) (lf 1116992771199811638) (lf 35737953509409) (lf 35737953509409)) (node (lf 1062975421309026468) (lf 6493974564656153624584) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 6125039690877872898070) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 9328869400) (lf 6272640667264605274138) (lf 1597587)) (node (lf 58827831861283) (lf 1053968763756265496) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 1026926274868330560) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 5903633720499123699724) (lf 16175194347) (lf 16175194347))) (node (node (lf 253969) (lf 954865384912748602) (lf 1071944679627227168) (lf 253969)) (node (lf 106114751783085) (lf 8855464061865049227292) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 1117004865827684428) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 7453313345080875483148) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 9060434006) (lf 7674755355251759988778) (lf 48929945346069)) (node (lf 4362543129) (lf 7084387493895012302902) (lf 4362543129) (lf 4362543129)) (node (lf 190221619183642) (lf 5534653800828964536328) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260711) (lf 91266444738580) (lf 3260711) (lf 3260711))) (node (node (lf 12953329821) (lf 864791188308672536) (lf 7969930297422576746566) (lf 12953329821)) (node (lf 14161584323) (lf 9150449853951027707962) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 6789149491433807593480) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 6272640665065582018582) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 7969849208440028119066) (lf 11074117765)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 8855491103254022799424) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454063665) (lf 7231817308207136849932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 105562176667712) (lf 7453313358275015016484) (lf 3288473613)) (node (lf 1532083) (lf 837764094731173932) (lf 1532083) (lf 1532083)) (node (lf 132505178546321) (lf 1117009263874195540) (lf 132505178546321) (lf 132505178546321)) (node (lf 3350935) (lf 936825695286984716) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 136348502523994) (lf 891809490222497840) (lf 48932092846089)) (node (lf 11584834533905444192282) (lf 8855301946572114755638) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832836817) (lf 747672307484491784) (lf 14832836817) (lf 14832836817)) (node (lf 3326257) (lf 882809985133166612) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 954865381355978810) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274569) (lf 7453277314084833198088) (lf 7047274569) (lf 7047274569)) (node (lf 3178857) (lf 7305703369191469744150) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760533807327459983364) (lf 918828891312324652) (lf 7453250305681208459296) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 8855301932278463594524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128656485138570) (lf 8855392028460266979400) (lf 128656485138570) (lf 128656485138570)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 109960491614280) (lf 7453313359374526644262) (lf 14027071633)) (node (lf 31339772698647) (lf 8486403088396713525292) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237843) (lf 128649974726742) (lf 121510599237843) (lf 121510599237843)) (node (lf 3162383) (lf 82470351585300) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 7674737348549831868472) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 954863182332723254) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442819) (lf 7305586267904576503816) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 972891874627551252) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298467) (lf 1035937872303685656) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670170696942895236) (lf 8855464078357723643962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098538) (lf 7969876220142187741192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 855766399552307222) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 100064618266648) (lf 6789122479731647971354) (lf 1138821)) (node (lf 7046897701) (lf 128649974693912) (lf 7046897701) (lf 7046897701)) (node (lf 40136939708425) (lf 8412634137495366893632) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 765688905285664780) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 1035927979182309430) (lf 7969885240535582031904) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 8855392004271011168284) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 8855491107652069310536) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 116557292945492) (lf 7453277332776530870314) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 1026915279752085548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1117021358502264922) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 891800691847462932) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1080949679992307736) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 106115691323553) (lf 9150611981338590085174) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 7674566185375712411656) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7010483406417541988374) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 126453166161944) (lf 6494019610548032061466) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1117021358502264856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 1116998268757917760) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943847) (lf 6493929530858903093260) (lf 16040943847) (lf 16040943847))) (node (node (lf 647199) (lf 1035930175722176523) (lf 7453232293481722200100) (lf 647199)) (node (lf 132504104607917) (lf 9150620974244193681436) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396576851988690042896) (lf 8855464088253328293964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023615) (lf 7453340366678639755276) (lf 2023615) (lf 2023615))) (node (node (lf 31337759301641) (lf 126450683002891) (lf 972870984980430890) (lf 31337759301641)) (node (lf 12953526455) (lf 837769592020877366) (lf 12953526455) (lf 12953526455)) (node (lf 1810645) (lf 6272523563778688778248) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 972870983906312212) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 1026920777309929496) (lf 936859780147445834) (lf 2617548835)) (node (lf 15235342531) (lf 900822186095870010) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 7674593206973476683784) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 7231871356900223533078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 85771235835932) (lf 7674755346455666966554) (lf 73735)) (node (lf 1351104630041640972) (lf 8855256896282189807644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972888033719779464) (lf 918844280918343752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057660081) (lf 7969687071156861091852) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 7674737337554715590692) (lf 5435957257)) (node (lf 12282388643) (lf 7379562415175108132908) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 1117009263874228308) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 693636807732150292) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1035953267949748324) (lf 8781560002974881234992) (lf 32437673631771)) (node (lf 102816351084699) (lf 900819986804178998) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960776274080) (lf 909801896485748744) (lf 120960776274080) (lf 120960776274080)) (node (lf 3473719) (lf 104460584468500) (lf 3473719) (lf 3473719))) (node (node (lf 15369281699) (lf 105558888153112) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 8855392020763685584954) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 7305739390291907379208) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 792716004769005590) (lf 3441003) (lf 3441003)))) (node (node (node (lf 109960357789828) (lf 1026915282369413164) (lf 7674638256163890004000) (lf 109960357789828)) (node (lf 1433647) (lf 900805693153017884) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1035937872303800392) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 6493992581253686394892) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1035937874518523976) (lf 7453340380972290916390) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 7822338316140471222316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960776315090) (lf 1080989262411497558) (lf 120960776315090) (lf 120960776315090)) (node (lf 3293455) (lf 765696601867108372) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 1117021359509012586) (lf 909828286778523704) (lf 1279039888305635348)) (node (lf 12953575611) (lf 8634031089679745056822) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 1071975465952673812) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981061849222) (lf 954875276826345496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 9150620990736868098106) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245291) (lf 7969885227341442498568) (lf 131407546245291) (lf 131407546245291)) (node (lf 3408249) (lf 7969885235038023893014) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 8781559988681230073878) (lf 155653)) (node (lf 2617548809) (lf 1117004865827602456) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768226848774) (lf 7822320312737077985344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 909801898499457032) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 1116987274648551468) (lf 7969822190140798730272) (lf 352267)) (node (lf 3154468903) (lf 8855337961075482624028) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 1035937872303833160) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 6272640659568023879692) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 1080992560946430038) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 909811792090447892) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682637) (lf 819740897712504856) (lf 882809987549134910) (lf 121506840682637)) (node (lf 12819292335) (lf 1035927976699150390) (lf 12819292335) (lf 12819292335)) (node (lf 130307497681093) (lf 6272586614173472079880) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408201) (lf 6272586621870053474326) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204359) (lf 109960223064088) (lf 7674566195271317061658) (lf 1204359)) (node (lf 7046897673) (lf 128649974726680) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964745) (lf 954868680159297600) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855504637150434525356) (lf 891789696731086860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 1080963975187660854) (lf 909815092638990368) (lf 112711552868493)) (node (lf 1450033) (lf 1116978477548617756) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 8412670172889455689804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13872496543862660726840) (lf 7231916387398939181068) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 828755796904312874) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 9150611975841031946284) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9150639028225121796196) (lf 14564368585) (lf 14564368585)) (node (lf 3178785) (lf 909817289648668692) (lf 3178785) (lf 3178785))) (node (node (lf 87045020344130017658339344) (lf 954857684640038936) (lf 7969930296323065118788) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 9150639002936354357302) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214782563847118798918) (lf 6493992579054663139336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 720658410730946582) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 136348770959384) (lf 792718203792261146) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 8486529200181396406336) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211049) (lf 675616916899020812) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433745) (lf 1116994971229945914) (lf 7969759141945038684196) (lf 1433745)) (node (lf 1080961229026328720) (lf 7379517379178834346028) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432137) (lf 9150639015030982262860) (lf 14027432137) (lf 14027432137)) (node (lf 925761) (lf 7674737324360576057356) (lf 925761) (lf 925761))) (node (node (lf 48930482233365) (lf 136348770959446) (lf 7305766433879904206896) (lf 48930482233365)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 936845484885409812) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 900822184887795736) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 9150485882748046737466) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 7010528434717234380808) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 8781397859094644441110) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 7453223284083444187168) (lf 1237127)) (node (lf 95119232770189) (lf 7379562406379015110684) (lf 95119232770189) (lf 95119232770189)) (node (lf 50032947060803) (lf 8855355999663247949896) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506990543024) (lf 6493974566855176880140) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10805715085) (lf 1116998269764829248) (lf 7010528451209908797478) (lf 10805715085)) (node (lf 12349489316) (lf 8855301941074556616748) (lf 12349489316) (lf 12349489316)) (node (lf 116562394103954) (lf 8855473099850629562452) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326217) (lf 828744798566531092) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 7969849224932702535736) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8855337975369133785142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 972886377069330452) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 1080969471201902616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1080966172667199546) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161865) (lf 7305766411889671651336) (lf 7584161865) (lf 7584161865)) (node (lf 3309935) (lf 7674674279463350894614) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 972859989864153110) (lf 286731)) (node (lf 7046832167) (lf 1035944469373550616) (lf 7046832167) (lf 7046832167)) (node (lf 1035937878814244998) (lf 8486403099391829803072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062978719843958954) (lf 972852293282758664) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 864791193341919286) (lf 7969849211738563002400) (lf 1400971)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 7305658327697637818380) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1026932874555457612) (lf 909818391173873702) (lf 46731190542357)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419007622332438) (lf 1053967664244621402) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 738678302235164692) (lf 3293463) (lf 3293463))) (node (node (lf 120956816408716) (lf 918820090991050776) (lf 7674755366246876266558) (lf 120956816408716)) (node (lf 35738356228129) (lf 1026920777310224438) (lf 35738356228129) (lf 35738356228129)) (node (lf 129757741859012) (lf 7453178234893030866952) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457357) (lf 7453178242589612261398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 116557292929048) (lf 6493992588950267789338) (lf 1335435)) (node (lf 25841543503907) (lf 1053967664244621336) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535120437257) (lf 8855392024062220468288) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143398363182) (lf 76972793430028) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046286980976582794) (lf 864793392365174842) (lf 8781587015776552484896) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 1116978477548650524) (lf 4362477585) (lf 4362477585)) (node (lf 7449747535) (lf 112156226535500) (lf 7449747535) (lf 7449747535)) (node (lf 136905708208312) (lf 7969786150348663422988) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143619768341) (lf 1080980468130512980) (lf 882798992432857130) (lf 18143619768341)) (node (lf 3825655833) (lf 8855491092258906521644) (lf 3825655833) (lf 3825655833)) (node (lf 136354006204616) (lf 9150666050922397696102) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293473) (lf 855775192826560532) (lf 3293473) (lf 3293473))) (node (node (lf 10625612834976674545680) (lf 1080958476085461016) (lf 7969903275824812474438) (lf 10625612834976674545680)) (node (lf 5033746499) (lf 8412580091001303466042) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 738665112659066888) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7453223278585886048278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 864776899422322716) (lf 7674674281662374150170) (lf 9463472261)) (node (lf 1417261) (lf 8486276978811053899804) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 8634112159970596012096) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856716849) (lf 6493947545257412608012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 918839886160166976) (lf 7453277329477995986980) (lf 1187857)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1035944469373567060) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 7969903243938975268876) (lf 3227907) (lf 3227907))) (node (node (lf 31338296188937) (lf 128652189450330) (lf 7969876242132420296752) (lf 31338296188937)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777873) (lf 675614712372822024) (lf 1777873) (lf 1777873)) (node (lf 3457325) (lf 909828284765110292) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 1026922976333217816) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 8633995063081749282874) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161895) (lf 6789194527430081380360) (lf 7584161895) (lf 7584161895)) (node (lf 3408231) (lf 7969759134248457289750) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1677860873) (lf 900814492534374444) (lf 7453232291282698944544) (lf 1677860873)) (node (lf 130304007577741) (lf 8412580074508629049372) (lf 130304007577741) (lf 130304007577741)) (node (lf 112163810721930) (lf 8412670170690432434248) (lf 112163810721930) (lf 112163810721930)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 954873081225707592) (lf 7453277330577507614758) (lf 11879456905)) (node (lf 1499191) (lf 900814489246040108) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 9150666041026793046100) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 909809593067159572) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 1080990363466727526) (lf 7674728341350577111096) (lf 837755303000948874)) (node (lf 35738356244511) (lf 8633995060882726027318) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 6789077433839769534472) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 972888576092618772) (lf 3244351) (lf 3244351))) (node (node (lf 3691372583) (lf 109956934729752) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 1116994970223067194) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 7305793433487435923464) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 7453340372176197894166) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 85770966892568) (lf 6125039693076896153626) (lf 548899)) (node (lf 3288637449) (lf 6040502296) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453701) (lf 7822338327135587500096) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 720652908340871180) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 100064886997046) (lf 7969876233336327274528) (lf 42334217805837)) (node (lf 12819243183) (lf 954848888681562140) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 8634112164368642523208) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023655) (lf 6494019602851450667020) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1080976070084001868) (lf 6789194546121779052586) (lf 1237015)) (node (lf 135802505322663) (lf 1026915279752052780) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 1080990361923141722) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 828750296124751892) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 936853183077679166) (lf 4228128799)) (node (lf 11806208975238511067168) (lf 8486529194683838267446) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 129757741613220) (lf 6789122469836043321352) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244369) (lf 6272613643467817746454) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 125353386082328) (lf 7010510430214329516058) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1080990361923141656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 1035933474257289280) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090799) (lf 6051207673089068548108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 102263910219834) (lf 6272640672762163413028) (lf 385041)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1026932871938129996) (lf 1712209) (lf 1712209)) (node (lf 1933532) (lf 7969822179145682452492) (lf 1933532) (lf 1933532))) (node (node (lf 18143619768329) (lf 9328869462) (lf 7969903260431649685546) (lf 18143619768329)) (node (lf 8120705081) (lf 7379535399074901999670) (lf 8120705081) (lf 8120705081)) (node (lf 190221619118106) (lf 5682227753418909384712) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309863) (lf 792726996127137812) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 900819985864507416) (lf 936857581124190278) (lf 12953329809)) (node (lf 15235326147) (lf 7527172404258653405242) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 7010510420318724866056) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473755) (lf 6494001593950499291158) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 918820095219302428) (lf 7305793443383040573466) (lf 13221601413)) (node (lf 26941055082509) (lf 7379517370382741323804) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819716) (lf 9150639008433912496192) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507192107217) (lf 7305604284502109274124) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957261) (lf 105562445135936) (lf 828752498369429540) (lf 5435957261)) (node (lf 1466531) (lf 8412553061706957799468) (lf 1466531) (lf 1466531)) (node (lf 16174948497) (lf 1026937269984641108) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 8781587004781436207116) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210772) (lf 136348770959450) (lf 7674755358550294872112) (lf 84628054252200188107210772)) (node (lf 105015911276715) (lf 9150449851752004452406) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832836769) (lf 792708304429285384) (lf 14832836769) (lf 14832836769)) (node (lf 3359031) (lf 909831583300042772) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 900825483422728216) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 8412670162993851039802) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 7969786148149640167432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309929) (lf 7453277321781414592534) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79174032212100) (lf 954857688331354156) (lf 7674611234566125731872) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 9150449837458353291292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 720652913172807692) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 109960491647048) (lf 7969822193439333613606) (lf 14027202705)) (node (lf 34638307581975) (lf 8633977040986658373676) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 131948912263254) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 1071939182068416532) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1117019159478976523) (lf 7969885253729721565240) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 954863182601158710) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 7453160220494521352200) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 114356189265940) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 1053952271081603096) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 9150611983537613340730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 882780300735184904) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539315) (lf 7453367393773962166294) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 100064886702104) (lf 7010483408616565243930) (lf 1204357)) (node (lf 7046733833) (lf 131948912230424) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852103) (lf 8633995066380284166208) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 792710503452540940) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136398098442) (lf 1053942375476805639) (lf 891800694129475616) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 9150639012831959007304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147497) (lf 7969759128750899150860) (lf 8121147497) (lf 8121147497))) (node (node (lf 84022336846697872777953286) (lf 116557292978260) (lf 7969786166841337839658) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 1053936877918961708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1117024657037197402) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 909815090625380372) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 1116978477548142616) (lf 891820485338775620) (lf 1318945)) (node (lf 106115288670369) (lf 8634112154473037873206) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7969714090555602108424) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 7305631311597431685142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 128652189450264) (lf 6789167515727921758234) (lf 1409359877)) (node (lf 129204361732267) (lf 1117024657037197336) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 1026926274868363328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943791) (lf 6789077436038792790028) (lf 16040943791) (lf 16040943791))) (node (node (lf 647215) (lf 1035930178205564986) (lf 747687705076613156) (lf 647215)) (node (lf 132503030833297) (lf 8855491083462813499420) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958079) (lf 7674701295563557027852) (lf 1958079) (lf 1958079))) (node (node (lf 48929945346057) (lf 126453166162006) (lf 7010591507102250238000) (lf 48929945346057)) (node (lf 16711622839) (lf 8486340043499488362550) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 6493884492663606050824) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 855780690384781332) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 1053942375476805656) (lf 972888577166475338) (lf 2885984291)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 7969741112153366380552) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 7453232285785140805654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 7969903251635556663322) (lf 188423)) (node (lf 1351106279510409228) (lf 9150404801462079504412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972891882211819656) (lf 918844281186779208) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507124990160) (lf 693631315408535564) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3288604689) (lf 1035933474257109003) (lf 909817291662245924) (lf 3288604689)) (node (lf 12282388627) (lf 7527136367765052981292) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 8634103163766457532500) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 720658405899026452) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1053967666459263076) (lf 7969930285327948841008) (lf 32437539397651)) (node (lf 104466155454634) (lf 900819987072614454) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 936823494652624904) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 909834881834975252) (lf 3522871) (lf 3522871))) (node (node (lf 11611185285) (lf 105559156588568) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 9150539925943575281722) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032805) (lf 7453313342881852227592) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 7010591492808599076886) (lf 3457387) (lf 3457387)))) (node (node (node (lf 109960827576454) (lf 1035922479140667403) (lf 7969786161343779700768) (lf 109960827576454)) (node (lf 3288719403) (lf 900805693421453340) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 1053952271081717832) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1035937874786959432) (lf 7969849215037097885734) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 918828888023990316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118761551708356) (lf 1117018059967332438) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326223) (lf 828746997589819412) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635340) (lf 1117021359777448042) (lf 936849884542795832) (lf 1279039888305635340)) (node (lf 12953575607) (lf 8855392018564662329398) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727339076) (lf 8781325793804024987656) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 130849266532372) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981531652230) (lf 112156226453528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834057990211) (lf 8855491099955487916090) (lf 47834057990211) (lf 47834057990211)) (node (lf 130307900137643) (lf 891787499989942280) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424633) (lf 891795196571336726) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7969930271034297679894) (lf 286725)) (node (lf 7046750245) (lf 116554004594712) (lf 7046750245) (lf 7046750245)) (node (lf 127007083520195) (lf 900825484362317888) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458690250) (lf 8781559980984648679432) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 1116987274916986924) (lf 828750299346173984) (lf 614411)) (node (lf 4228243499) (lf 9150485866255372320796) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 1053952271081750600) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147447) (lf 6494001588452941152268) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1117002668079775816) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 101717107859607) (lf 954857684774584364) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 1117021358502264918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 936833390257324052) (lf 3211543) (lf 3211543))) (node (node (lf 87971467575436) (lf 837755296490422296) (lf 7453376422963449479230) (lf 87971467575436)) (node (lf 864796144299327662) (lf 1053942375477067830) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 130307497681061) (lf 6789095448238279049224) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457353) (lf 6493947550754970746902) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335431) (lf 109960491499544) (lf 7969714100451206758426) (lf 1335431)) (node (lf 10920940896786848202788) (lf 131948912263192) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729259986953) (lf 8412670166292385923136) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 909804095509004300) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1080963975456096310) (lf 8781559994178788212768) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1026906483659063324) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 8634031101774372962380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905775325369) (lf 7305703363693911605260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100065692762246) (lf 1053958870097805396) (lf 7453340383171314171946) (lf 100065692762246)) (node (lf 4362543159) (lf 8634112148975479734316) (lf 4362543159) (lf 4362543159)) (node (lf 16711885013) (lf 9150666049822886068324) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 90166933094420) (lf 3211553) (lf 3211553))) (node (node (lf 10625473221738958618640) (lf 94563771711512) (lf 936856481612562500) (lf 10625473221738958618640)) (node (lf 106115221553312) (lf 9150666024534118629430) (lf 106115221553312) (lf 106115221553312)) (node (lf 108203214782563847118798886) (lf 6789140484234552836104) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408215) (lf 6125057705276382412822) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 7010591495007622332442) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 7822194192156302082076) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311039013063) (lf 8634103152771341254720) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856913489) (lf 6051225687487578062860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433739) (lf 1116994971498381370) (lf 765702103586127908) (lf 1433739)) (node (lf 8855301943827497320592) (lf 7822239236948668891180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178579145) (lf 9150666036628746534988) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162371) (lf 891789699013197836) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 125353654517850) (lf 7453340386469849055280) (lf 31337759285257)) (node (lf 34638576115739) (lf 7527136373262611120182) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810649) (lf 7674476113383164837896) (lf 1810649) (lf 1810649)) (node (lf 3375405) (lf 972874282441244692) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 918836583665713176) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 7305676339897124077576) (lf 7047274597) (lf 7047274597)) (node (lf 3506533) (lf 6494019608349008805910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 7969732118148251156512) (lf 1368199)) (node (lf 130303739125925) (lf 7527136358968959959068) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979623499) (lf 9150503904843137646664) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 6789122472035066576908) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116998270033264704) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 1507506) (lf 9150449846254446313516) (lf 1507506) (lf 1507506)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 855766396733407252) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1053968765702455398) (lf 855785091249979448) (lf 102814874558611)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 6124994647185017716744) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 108858631045140) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1116994970223034426) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032777) (lf 7453340364479616499720) (lf 8121032777) (lf 8121032777)) (node (lf 3342703) (lf 7969822184643240591382) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 105562444922887) (lf 8781623039076013375510) (lf 548875)) (node (lf 3825524745) (lf 1053958868151468056) (lf 3825524745) (lf 3825524745)) (node (lf 126457260597382) (lf 8633977051981774651456) (lf 126457260597382) (lf 126457260597382)) (node (lf 1071985919098699946) (lf 8781623031379431981064) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 900819990092513334) (lf 855771897110446112) (lf 1663115)) (node (lf 7449600047) (lf 8633995046589074866204) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301381) (lf 8634103157169387765832) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040055) (lf 7453232280287582666764) (lf 2040055) (lf 2040055))) (node (node (lf 10182728842672787832836) (lf 1035940073541779532) (lf 8781559997477323096102) (lf 10182728842672787832836)) (node (lf 105015642841239) (lf 8855392013067104190508) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1080989262411497562) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 747685501624123412) (lf 3326231) (lf 3326231))) (node (node (lf 120957017759884) (lf 954848888546885656) (lf 7969903271426765963326) (lf 120957017759884)) (node (lf 35738356162593) (lf 1053942375477100598) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757741858980) (lf 7674539163777948139528) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490125) (lf 7674539171474529533974) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 9060401176) (lf 7010501423015074758682) (lf 1597579)) (node (lf 58827831877675) (lf 1080989262411497496) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 9150539929242110165056) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503516619794991923246) (lf 1071933684510261260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 900822189384204346) (lf 972865487422292000) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 8486529180390187106332) (lf 7583834161) (lf 7583834161)) (node (lf 5302214727) (lf 1035940071327055948) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 792710507210866700) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 13745439023113) (lf 1117009264881107028) (lf 7453376411968333201450) (lf 13745439023113)) (node (lf 8120639543) (lf 9150638997438796218412) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 9150666053121420951658) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326241) (lf 891803990382395412) (lf 3326241) (lf 3326241))) (node (node (lf 106113677893777) (lf 1116987273641295896) (lf 909835983359918150) (lf 106113677893777)) (node (lf 13356277955) (lf 8633941019886220738618) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 6272640657369000624136) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 864776899690758172) (lf 7969822186842263846938) (lf 11074084997)) (node (lf 26941055131685) (lf 8855211860285916020764) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 8855473088855513284672) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161873) (lf 6789095450437302304780) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140957193) (lf 918839886428602432) (lf 7969786163542802956324) (lf 1140957193)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 1053958868151484500) (lf 16174948553) (lf 16174948553)) (node (lf 3293443) (lf 909804097522712588) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233353) (lf 131950455947354) (lf 7453376415266868084784) (lf 48930482233353)) (node (lf 1414164371814629402) (lf 8486367065097252634678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777825) (lf 693629111150739464) (lf 1777825) (lf 1777825)) (node (lf 3522861) (lf 936849882931986452) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 1053944574500093976) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 8855355991966666555450) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755017) (lf 7010555456314998652936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457383) (lf 765694407004733462) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899086345) (lf 900814492802809900) (lf 747685506053357600) (lf 4899086345)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 8486457146985404858440) (lf 128656552321162) (lf 128656552321162)) (node (lf 811059) (lf 7453205258689818394636) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 954873081494143048) (lf 7969786164642314584102) (lf 14026940553)) (node (lf 34638441930791) (lf 900814489514475564) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 125351037190230) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 936831191234035732) (lf 3293453) (lf 3293453))) (node (node (lf 102264984453258) (lf 1080990361923141643) (lf 882806689014251576) (lf 102264984453258)) (node (lf 96111964126363120197550110) (lf 8855355989767643299894) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 7010438362724686807048) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 111057654333460) (lf 3277119) (lf 3277119))) (node (node (lf 6912663591) (lf 109957203165208) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 8486529196882861523002) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 58830516477995) (lf 7453367386077380771848) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 7674701301061115166742) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235328024) (lf 6272613645666841002010) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 125351037157400) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964805) (lf 918839882871832640) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 738667307118788620) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 1026920779927552054) (lf 7453376406470775062560) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 954848888949997596) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 8855473093253559795784) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023607) (lf 6789167508031340363788) (lf 2023607) (lf 2023607))) (node (node (lf 17044108140563) (lf 1117004866834595916) (lf 7010555475006696325162) (lf 17044108140563)) (node (lf 135801968320663) (lf 1080958476085805100) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 1117019159478976602) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 855771894291628052) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1035913683047514136) (lf 972881980096708670) (lf 2080595991)) (node (lf 106115691389105) (lf 8634103147273783115830) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7305631303900850290696) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 6493974572352735019030) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517784) (lf 7305658335394219212826) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1117019159478976536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 1053947873035206720) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 6124994649384040972300) (lf 16175194343) (lf 16175194343))) (node (node (lf 647185) (lf 102263910252602) (lf 6494001601647080685604) (lf 647185)) (node (lf 132504104607919) (lf 8634112140179386712092) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523156041) (lf 1080976068271882316) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023663) (lf 828739304229896204) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188951) (lf 125353654517846) (lf 909820590197129258) (lf 31338296188951)) (node (lf 66524816023577) (lf 7527109351664846848054) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558295504352788506) (lf 5903588682303826657288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 891806189405683732) (lf 3408169) (lf 3408169))) (node (node (lf 105563922071696) (lf 954863182198259736) (lf 972886378143219782) (lf 105563922071696)) (node (lf 13624729795) (lf 7822320309438543102010) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 7305658325498614562824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 6789149499130388987926) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 882790196339834906) (lf 13221798021)) (node (lf 1351106279510458404) (lf 8412535038512355262492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7969930299079227113608) (lf 9150666030031676768320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192107185) (lf 7453178237092054122508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214731785) (lf 1026926277217255488) (lf 7453340379872779288612) (lf 2214731785)) (node (lf 1466515) (lf 8633913990591875072044) (lf 1466515) (lf 1466515)) (node (lf 1080978823225868432) (lf 1053958868151517268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3514795) (lf 972854492306014220) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252196339615170568) (lf 1035953267681312868) (lf 7969903263730184568880) (lf 84628054252196339615170568)) (node (lf 105015911276699) (lf 7527172402059630149686) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832771233) (lf 828737101985120264) (lf 14832771233) (lf 14832771233)) (node (lf 3408183) (lf 936853181466918932) (lf 3408183) (lf 3408183))) (node (node (lf 11611185315) (lf 918839882200645656) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 8486457139288823463994) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 792708308187611144) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 7674638250666331865110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 900799099506311300) (lf 94567328825388) (lf 7305703374689027883040) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 7527172387765978988572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 109957203279944) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 6125057699778824273932) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 1026930675263766600) (lf 828753597881057318) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 8855337969871575646252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237829) (lf 136347495645270) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244303) (lf 738675003700232212) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 891813888269008952) (lf 15944730714125)) (node (lf 106115691405495) (lf 8412670160794827784246) (lf 106115691405495) (lf 106115691405495)) (node (lf 8634112179769926238370) (lf 7674521149379438624776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 1071971067906097172) (lf 3547567) (lf 3547567))) (node (node (lf 819750800901554310) (lf 1080973869248479256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167501956) (lf 8634112156672061128762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 7453376393276635529224) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 102263909990424) (lf 7231844337501482516506) (lf 1335429)) (node (lf 3825606665) (lf 136347495612440) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874311) (lf 8855355995265201438784) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676941) (lf 828739301008375820) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136196747268) (lf 1053942377423388726) (lf 8781541979780278698016) (lf 81000834017453136196747268)) (node (lf 12819226791) (lf 85767947468828) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9150666034429723279432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121032793) (lf 765688909446594572) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517438318590189256710) (lf 116557561413716) (lf 792726999885283370) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 1116987273641672748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 8855473108646722584676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 936836688792256532) (lf 3375389) (lf 3375389))) (node (node (lf 18144022470681) (lf 864785690750451736) (lf 7674755369545411149892) (lf 18144022470681)) (node (lf 106115624272048) (lf 8855473083357955145782) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273252903) (lf 720650714149552136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 7453205264187376533526) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 131950455947288) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 129205167038635) (lf 6715389547731715719196) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 1053947873035239488) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911023) (lf 7231799293808627335180) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 1053944576715079738) (lf 6494019616045590200356) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 9150638988642703196188) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226540220432) (lf 8855473095452583051340) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16510730430) (lf 7969849200743446724620) (lf 16510730430) (lf 16510730430))) (node (node (lf 48932092846103) (lf 131950455947350) (lf 7453313364872084783152) (lf 48932092846103)) (node (lf 136902151184567) (lf 8633913996089433210934) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810589) (lf 7010393326728413020168) (lf 1810589) (lf 1810589)) (node (lf 3244331) (lf 882802288551657492) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 1080963973643681816) (lf 972891875701358672) (lf 2886000675)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 747672311913824264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 7674593214670058078230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 1053928084040663068) (lf 909811794104107034) (lf 319495)) (node (lf 97318390292645) (lf 8412553052910864777244) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211803272) (lf 8412634141893413404744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507124990128) (lf 6051252709085342334988) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436088337) (lf 1053947875249963072) (lf 972867686445547556) (lf 5436088337)) (node (lf 12550824099) (lf 864785692495446060) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 747680004065902612) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1080989263955099748) (lf 936845486496284720) (lf 50031738724379)) (node (lf 104466155454618) (lf 8412616117599299239990) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 972852292208459784) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 936856480001851412) (lf 3359035) (lf 3359035))) (node (node (lf 15369347237) (lf 1026926274868150296) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 102260621885498) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258185) (lf 7674674271766769500168) (lf 7047258185) (lf 7047258185)) (node (lf 3506539) (lf 7231952421693516349462) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 1053936880133685292) (lf 792721502327144480) (lf 1138699)) (node (lf 3288719399) (lf 8412616103305648078876) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 1080973869248593992) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135255098540210) (lf 7453223273088327909388) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812127763) (lf 1053952273296474184) (lf 7305793449980110340134) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 8412634126500250615852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960574963908) (lf 1053968763756265558) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178773) (lf 855768595756695572) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 1117024658043895920) (lf 972878681561825336) (lf 1279038238836817932)) (node (lf 12953575599) (lf 9150539923744552026166) (lf 12953575599) (lf 12953575599)) (node (lf 1603338648727339044) (lf 5903651732698609958920) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 5903651740395191353366) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 1026932871938015256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151012419) (lf 9150639005135377612858) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962059) (lf 8781541966586139164680) (lf 131407411962059) (lf 131407411962059)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 936831192845123606) (lf 548869)) (node (lf 3825606695) (lf 116554273030168) (lf 3825606695) (lf 3825606695)) (node (lf 109964519030918) (lf 900825484630753344) (lf 109964519030918) (lf 109964519030918)) (node (lf 1071986469458690218) (lf 7969930263337716285448) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 837769595577647158) (lf 7453340377673756033056) (lf 1155211)) (node (lf 7449468971) (lf 918820091930968092) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 1080973869248626760) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 6789149493632830849036) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 954875280248963148) (lf 7674755353052736733222) (lf 14161240211)) (node (lf 135802102669479) (lf 954857685043019820) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 1117024657037197398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 972862187813158932) (lf 3227927) (lf 3227927))) (node (node (lf 120957017759898) (lf 864776894657298456) (lf 7674737351848366751806) (lf 120957017759898)) (node (lf 1581121) (lf 1080963973643943990) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 6789095455934860443670) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 112159246352408) (lf 720660609754202138) (lf 1597575)) (node (lf 10920940896786848186376) (lf 136347495645208) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933703852101) (lf 8486457142587358347328) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 936825693675880460) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 7969930276531855818784) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 1035913683048022044) (lf 7583703085) (lf 7583703085)) (node (lf 5436465227) (lf 8855392030659290234956) (lf 5436465227) (lf 5436465227)) (node (lf 16712122584) (lf 7453277316283856453644) (lf 16712122584) (lf 16712122584))) (node (node (lf 10134634630) (lf 1053958870366240852) (lf 7969849217236121141290) (lf 10134634630)) (node (lf 35737953558553) (lf 8855473077860397006892) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762026697) (lf 8855491124144743727206) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 765703198936973332) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 1026915279751708696) (lf 972885278631592004) (lf 10625612834976808796176)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 7453223270889304653832) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424599) (lf 6272631657866327261206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 819740903416971292) (lf 7231952423892539605018) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 774704903586414620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 8855464081656258527296) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913457) (lf 6125012663782550487052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433735) (lf 900825487650652224) (lf 6789194542823244169252) (lf 1433735)) (node (lf 1080969475564880016) (lf 819749696221659180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16174948557) (lf 116554273046612) (lf 16174948557) (lf 16174948557)) (node (lf 3187075) (lf 8781541968785162420236) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 126452897726554) (lf 7969849220534656024624) (lf 48929945329673)) (node (lf 34638576050203) (lf 7822284278442500816950) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810641) (lf 7969624018563054534664) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 96764002959380) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 954865381221548056) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 8412634134196832010298) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539301) (lf 6789167513528898502678) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 819749699509993516) (lf 6494001599448057430048) (lf 1630343)) (node (lf 97318390243469) (lf 864776896133988380) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 954873077937373256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7010483400919983849484) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 918844284206678088) (lf 765703203097755686) (lf 14026940557)) (node (lf 1458340) (lf 7527172396562072010796) (lf 1458340) (lf 1458340)) (node (lf 48933972254741) (lf 8855491114249139077204) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 882787994900283412) (lf 3195149) (lf 3195149))) (node (node (lf 85772310036618) (lf 1053968763756265483) (lf 7305793459875714990136) (lf 85772310036618)) (node (lf 35738356244535) (lf 7822338321638029361206) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 6272568599774962565128) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 1071965570347876372) (lf 3522875) (lf 3522875))) (node (node (lf 3154436131) (lf 918844280247222296) (lf 3154436131) (lf 3154436131)) (node (lf 125907840311429) (lf 1026922976333479994) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807751488355205487820872) (lf 7674701293364533772296) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3482023) (lf 828744801788035094) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 1071939182069088278) (lf 286739)) (node (lf 7046897703) (lf 1080980466318344216) (lf 7046897703) (lf 7046897703)) (node (lf 126457193447558) (lf 8855337980866691924032) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177963) (lf 675616911396077580) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 918834388870463542) (lf 7453367399271520305184) (lf 1155085)) (node (lf 11879702699) (lf 8855355975473992138780) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 8855464086054305038408) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 7969741114352389636108) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 1035940071326973963) (lf 7969930279830390702118) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1117018059967332442) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 765699900402040852) (lf 3408153) (lf 3408153))) (node (node (lf 2214846491) (lf 85767678558232) (lf 909831585313407038) (lf 2214846491)) (node (lf 4362592289) (lf 1080963973643976758) (lf 4362592289) (lf 4362592289)) (node (lf 125909249589412) (lf 6125039683181291503624) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178833) (lf 693636812966674454) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 9328836632) (lf 7453223280784909303834) (lf 1335443)) (node (lf 58827831894059) (lf 1117018059967332376) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 105559156768832) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090855) (lf 5682272791614206427148) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139275) (lf 918836587893719098) (lf 8781623044573571514400) (lf 139275)) (node (lf 91882494649641645491191824) (lf 8634103132980131954716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449731147) (lf 1080976068271849548) (lf 7449731147) (lf 7449731147)) (node (lf 16711876792) (lf 8781442889593360089100) (lf 16711876792) (lf 16711876792))) (node (node (lf 31337759301653) (lf 1117009265149542484) (lf 891806191687614506) (lf 31337759301653)) (node (lf 66524279136281) (lf 9150666019036560490540) (lf 66524279136281) (lf 66524279136281)) (node (lf 190221619183690) (lf 630578715964833800) (lf 190221619183690) (lf 190221619183690)) (node (lf 3227943) (lf 909818389160312852) (lf 3227943) (lf 3227943))) (node (node (lf 10805813393) (lf 837769590141796376) (lf 8781560015069509140550) (lf 10805813393)) (node (lf 13624713411) (lf 8855301948771138011194) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 738672809240461334) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 900805696441352220) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 9150620994035402981440) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161841) (lf 7010456379322219577356) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731789) (lf 954868683179196480) (lf 792723701350400036) (lf 2214731789)) (node (lf 1499315) (lf 7822257251347178405932) (lf 1499315) (lf 1499315)) (node (lf 14027399313) (lf 1080980466318360660) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 8781559983183671934988) (lf 3318163) (lf 3318163))) (node (node (lf 48932092911641) (lf 131950724382810) (lf 7674737344151785357360) (lf 48932092911641)) (node (lf 1414162721943142426) (lf 8633941017687197483062) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1712289) (lf 720650709317615624) (lf 1712289) (lf 1712289)) (node (lf 3309873) (lf 972878680487821332) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 1080966172666970136) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 9150503897146556252218) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 7305703361494888349704) (lf 8121032807) (lf 8121032807)) (node (lf 3539303) (lf 6789194535126662774806) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4899151881) (lf 918828891043889196) (lf 6494019613846566944800) (lf 4899151881)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053954476615417994) (lf 8634031099575349706824) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1666396739890462770) (lf 7674566187574735667212) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 109960223178824) (lf 792724800862027814) (lf 11879587985)) (node (lf 34638441930775) (lf 8412616112101741101100) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 126450683035734) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 972859988789870612) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 1080990363735162982) (lf 7453376419664914595896) (lf 1286173)) (node (lf 11732417495893935505438) (lf 9150503894947532996662) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1071967769371164692) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 1026930672914726936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8634103149472806371386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098570) (lf 7674728314962298044424) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473779) (lf 7969849206241004863510) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1106053) (lf 94567328481304) (lf 6493974574551758274586) (lf 1106053)) (node (lf 3825508361) (lf 126450683002904) (lf 3825508361) (lf 3825508361)) (node (lf 57729259987013) (lf 918839883140268096) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177957) (lf 747674506507747340) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 1035927976698888203) (lf 7674737335355692335136) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 8412670146501176623132) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 7231889365801174908940) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 1117004867103031372) (lf 7305703380186586021930) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1116987273641639980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 1080992560946430042) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 882793492458504212) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 1053928081825431576) (lf 7674737355146901635140) (lf 4228112411)) (node (lf 106115691389089) (lf 8855464076158700388406) (lf 106115691389089) (lf 106115691389089)) (node (lf 65428391796839) (lf 7453205256490795139080) (lf 65428391796839) (lf 65428391796839)) (node (lf 3375445) (lf 6789122477532624715798) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 7453232287984164061210) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1080992560946429976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874249) (lf 1080969471202082880) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 6272568601973985820684) (lf 16175194287) (lf 16175194287))) (node (node (lf 385055) (lf 1026922978950807610) (lf 6789149506826970382372) (lf 385055)) (node (lf 106114751766673) (lf 8855473069064303984668) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1117004865827717196) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577847487) (lf 7231979437793722482700) (lf 16577847487) (lf 16577847487))) (node (node (lf 48930482233367) (lf 126452897726550) (lf 936842187961401386) (lf 48930482233367)) (node (lf 8120639513) (lf 7822257256844736544822) (lf 8120639513) (lf 8120639513)) (node (lf 1558295504352788506) (lf 6124949611188743929864) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 909820588183601172) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 100061329932312) (lf 1071965570348154950) (lf 1335331)) (node (lf 14161600707) (lf 900822185827434554) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 7453232278088559411208) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539291) (lf 7010510428015306260502) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 85771235803164) (lf 7453376403172240179226) (lf 1105927)) (node (lf 1351106279510458380) (lf 8633895967397272535068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936859236700815496) (lf 7822338331533634011208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507191877809) (lf 7674539165976971395084) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 1026926277485690944) (lf 7453367401470543560740) (lf 3288473609)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1080980466318393428) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 1071933684510949388) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 909823888732012592) (lf 1269787)) (node (lf 105015911211163) (lf 7822320307239519846454) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564335777) (lf 891787497707831304) (lf 14564335777) (lf 14564335777)) (node (lf 3424567) (lf 972881979022753812) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 954868679756480536) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 8634031091878768312378) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584161893) (lf 7231952413996934955016) (lf 7584161893) (lf 7584161893)) (node (lf 3391851) (lf 7969786155846221561878) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900799099506311300) (lf 94567328858156) (lf 7453277327278972731424) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 7822320292945868685340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921869) (lf 1026930672914841672) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 6272631652368769122316) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1026930675532202056) (lf 7305766428382346068006) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 9150485875051465343020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990910679573217476) (lf 1035953265466703958) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260687) (lf 747682203089190932) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 1080992562758418538) (lf 7674755362948341383224) (lf 18143888187405)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 118754235842580) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 1117002666804314136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 8855473085556978401338) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 7674737322161552801800) (lf 131407546245323) (lf 131407546245323)) (node (lf 3375481) (lf 882787997316579350) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 105562176487448) (lf 7305631313796454940698) (lf 1597573)) (node (lf 7046897713) (lf 125351037190168) (lf 7046897713) (lf 7046897713)) (node (lf 44535120453641) (lf 9150503900445091135552) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 855760899175251980) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 1053942375476805643) (lf 7674755349754201849888) (lf 95118293082253)) (node (lf 16040452263) (lf 1026906483659030556) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 954875276960628812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032761) (lf 6789194529629104635916) (lf 8121032761) (lf 8121032761))) (node (node (lf 84023517546404981246148614) (lf 1026937272333533268) (lf 7231952432688632627242) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8634103141776224976940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 9150621013826612281444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 972865486348091412) (lf 3440925) (lf 3440925))) (node (node (lf 35736342732825) (lf 900814488306286616) (lf 909834883848290372) (lf 35736342732825)) (node (lf 106115624272032) (lf 9150620988537844842550) (lf 106115624272032) (lf 106115624272032)) (node (lf 65428391780423) (lf 6125057697579801018376) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490133) (lf 7674566193072293806102) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 131950724382744) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 129204361715875) (lf 6862963500321660567580) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455614661) (lf 1080969471202115648) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913796782) (lf 7453160222693544607756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187979) (lf 1080966174210916410) (lf 7010528450110397169700) (lf 1187979)) (node (lf 864788446912544912) (lf 9150666010240467468316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396716465226540187664) (lf 9150621000632472748108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 991345) (lf 855760901994168332) (lf 991345) (lf 991345))) (node (node (lf 18143619751945) (lf 131950724382806) (lf 7969822198936891752496) (lf 18143619751945)) (node (lf 16711688377) (lf 8855274924974350483510) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 7231754255613330292744) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 891809487940616212) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 1116992771199516696) (lf 1071971067906293840) (lf 11208532131)) (node (lf 1613893) (lf 8633977048683239768122) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 8781397851398063046664) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 7969741119849947774998) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 1080949681536499740) (lf 972862188887408666) (lf 581639)) (node (lf 97318390292621) (lf 8855274910680699322396) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 8486421118188385828936) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 6125039685380314759180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 1080969472745799744) (lf 6494019617145101828134) (lf 5436219409)) (node (lf 12550824083) (lf 8412580083304722071596) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 765694402843820052) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1080989264223535204) (lf 972874283515314224) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 8486403093894271664182) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 74773770174472) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 909835981346619412) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565637) (lf 1035933474257109016) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1026922976333447226) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 7969822176946659196936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244399) (lf 7305739397988488773654) (lf 3244399) (lf 3244399)))) (node (node (node (lf 106507) (lf 1080958477629521964) (lf 8781442900588476366880) (lf 106507)) (node (lf 4228259887) (lf 8486403079600620503068) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 1117002666804428872) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1080973870792310856) (lf 7969876236634862157862) (lf 10403111059)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960776315076) (lf 1080990361923141718) (lf 120960776315076) (lf 120960776315076)) (node (lf 3195157) (lf 882790193923571732) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305586188) (lf 1117024658312331376) (lf 1071957873766760504) (lf 1279039888305586188)) (node (lf 12819325111) (lf 100061598629942) (lf 12819325111) (lf 12819325111)) (node (lf 1603336999258325028) (lf 6051225685288554807304) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 6051225692985136201750) (lf 3293511) (lf 3293511))) (node (node (lf 3288653861) (lf 1053954470104891416) (lf 3288653861) (lf 3288653861)) (node (lf 98530627489893313900199942) (lf 9150666026733141884986) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 7674755336560062316552) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473785) (lf 7969903249436533407766) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p35217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff60cb808100ba0a249a18dd122323f4c7538347037a03f4066803904721cf439d87f5100e1b2c39786f3002a07bc05e83a707fa16548a6840f80ce103a9a1c289032e020499d9341868e06f499fc239267b1cec403876906e54cee1048dc6a67340dc99bcd8b0412410299ac239259b4b3438c533385e63f4c1048d728edf1ee43b75331a1f24514997c2091bc91dae39787f50ed54cb689e82091bb54cae17982ed1fc11e263b887888e272014389532981f204ac08d532780620fca992c089262d4c8e0df81e2a4fb03ac93e5321883a4a8295dd2bb0471477604591dca63f018402680768def1bdc05e531d809647da398c04b00c21cc298dc04d23ed48460269210a633012c90852e380ba4b8a98bc0f301914a9e9538098a5df4bbc092412780c6049c977c01b24cd1bd602c80bd00b21bd43fa870725de046a98ac4cd0cc54c4e04192b0a6231ddc36d530f80b2021436892f2a61b05bc0da530b8fd61f2a3c3c8070f0d4c26045828f019111b6046846ca60f039406453058576032294cc39b03691dee05e929902391bc605e86f10dea20143fa86db0ef601c400383fea607192c25f530180ca0a4406452ff898e198a97cc19701024be297ec2f3110d4bee0778558a5f303f417992b0a5ef08e4007815ea5e7129c02c83ab25e54bd602c92f3883e1002978c78f09751bee37d80bca5df0bac0fa52ed8de202f23f5c8090fd619ba381c703100a1c8c0d452eb868e0db2974c8070e4a0692973c7e10e52069201fc059007e10c4038476d8fc21db2972c24b057d4b8e07e819501060d1c179815f25a64a6c38b5289802a02f494486c8a5c31ee43a052df80c6049a3c0c7710f014b763b787b90e354a9e95380bca5b71bcc05e528b868e02f4945815ea3db02f425f91ed0de14b6614a865a8dff00ec02c80d502e201c437f810ca5af1b045d552d581ca0afa94ac1bf25294b4e07e811a84670d1c119526f80ca49ba968c08304651d7e404875ea59f4a6c39352cd8fc21cfa965c7950ee21bba964c7410f721bb2963c0e504ce0afa962c08701ca099c95752c3852207d239bc7e70e6d1b5636a879ea4df0a4493747af90121eba960d29b0e791fee3fe87fa8df31be405e479990121e6295fc1b107411bfe37f88070db94a9607092a4a4f7018c93d52bd872e47fa95dc0bd25121cea39cc8050e714ae63fa872ea56f1c9c95ac7f50dbd1b1e05e86f10d8e1c8c0d352b38266068a958c05b017a4a64091475d90161d72373c8070dcd48d633792350f794abe02880a4a55b201c39d52ab83620e92954c18f02e602f404b92a78de2201437252a5810e012c05246d18f0202f436886faa5471bd405e52a1817a100437a929f8fea1dea367c6cf01794a7604680c88e9f1d3c05e529b8fea1c1a94cc7070fea1bd23a7c6f72406046a367c6f9055e1b3c3a75297900a1c0a94ac29d2527019418081f4a5231f8438c528f832a046a946c8070e291dde4028776a5171c54944c8070de549ce05e92730e4505a60448168a50f1c8c0d2473181c201ca384c7090fc21cc2942c703100a1b6a941c1a32503043493fc725100e1bfa91ac80b0fd1473e8e792350fb149de045927688e3023423847338d9e1cca93ec04b00e51f5e40487d6a4f70c0c09252798e6602f436786f8a4ef0a641225275889e49b20b6c08901fe05b2939c8050de149c6032829d24df06fc0fa526d80c201e2935c065053a06fc0fb5269809e1132933c0e900e54996044816c8eb718d435e46d78dae1d6a0e5c1c9039619f2931c5270d4d1b5636a8800a4c305740bc525f8d0e0fe4281525d859e0b9292dc1c30069496602881e28ea7202c3a9525789b613aa92ac11905f11fb63f6866e8e3f1c7c3cdc7fd0f35494e3d6880b0e39494634686bca49f1a34354524d8d1a1a9a925c06f0a2e35da36cc6d90f5a14ba924c4c70cb5491e298834d0ecb1ed43dd8764a48b13a429792438f2e490640587aca47f1ac42a3865aa47b03bc15f523b83621562369c50308ca1e9c29786d30f6148e629892378cde1ec491ac7fd0fd948ce28192318f2e1e8e40587a2a45f0d741af82dd048548b61d0922b857a0ad40645229805e00c42ba52278a8602840d78188a44b073c14d8242a447046428252218532090290fc2970485487629f861d07c6126a90dc50f243313642745217803600c41f6521586ba0d8404581c10532090a909c37906b9484603080eb00e5483e1da846aa41b02341da8470a41732a42ed8ca2a4134824703841d1bf148269038e09084237da903c433083637ea902c77d24071f84384520185a20b8a0e1c1c3038a19f2203c067080d47fe07481b4a3fb196c33191fb852a03228fcc53b09411ab634786aca3ef03a48fac06100e501d60748061089e01d2252c53b09491abe29486aea3e7188435951f18d1a1aaa8f7c06101d601da8f6c8050f1d11ae046846aa3d7155435951e98a8e1aca8f3c5490d65479604683af23c9102603084470811113603080ed089a01d28f2c48308d5478e2238406a3c307840ec8034a3bf150c35951dd853609128edc1c70481476623285f28f7f20243df51d78c42475629d86b2a3a7119429a51d1820e061a8e7c55f0cdd473626780c8a397041c0b351c98cee19cc2dc85b3053e07d28e3c4df09c200d28e2c2cd06ce0d2a8e1c4dd0a5d) (ReplayFast.packedGroup 6 0xa141a38197037a1ff218fc175063d0aae11b82ab23011da61039120855708dc105905d046e01cc17581bd04fa1da46e8820b0e7e1db4155918f268a0e348514dd1846a37441278e54855708dc155920783fe0824860931b1b8d1bce02691f4855708dc3b4807305d60aac0ff8209205e4c6c6c542ab837a09f46e8873f0eda07fc10482ab24ce3792155c20903fe06f49a28387054a0aac9038d43266a1bca903d1ff23ee05bc02686f31cf9374611c8235068e093c75c4769846e1cc43b4880b9ba208448ab480982664a3a3b4c731046e4cec11b873100e6202499781bd04fa0bac1048d971b160e341a3934504724ab43b44809a65e06f413e81ff0412369c6c580510e32201607d8d588ffb4cf411c431f81f6058a18bc3170cea0c7a11bc07305d640dc87c90e521d60d1c14281970ffa3a34127933d046d1ff681b90f921ca0a141a390eb00e60bac3988db701ae2014835838d0ffa3cba402cf2f206e0d1c0cb880501c60a140da92af070e201e39f876d06d9201681b80fb032e0a141a3816f02be4ccc38d46f580ca1bd23fec18f25dd1bce14286f28feb01fc95347f3819e4aa23f8c4ad261d058e14281628467020c11947ed85124be237fc0fb0dfd1f9e0c893288fcb019c98b47e389524bd23f0c435240d01c602c807082bf02040af409980fe026204ec07f013908d6041823482c302040b0440180be100204ac07f012911a6042846887ff017c1ff440380be100a0f7c05d03dd048e02d8122823b016c08e411f80b6047a090c05b0241046e02d811a88cf0214233409780fe025a04dc07f013508e60418238846f020c11b47c18ffa1fb23d3c7fd0f4d1d5e3fe87568f771ff43e0474790121d1a365c7f50d951c063fa87008eeb201497646c5900a1b123b3c7750ecd1d363ba874c8e431dd439047118eea1c423dac7bb0f691eae3dd87aa8f3f1eec3cf478d8f761e323edc7e70fb51f363f387cc8f171f9c3c547858fce1e123e1c7e70f851b3640586cc8fab202c3ea47c990161f223b8c7710fc91e563b887948f731ee43f147d38f721f4a394c7e10e511b2640386c88cdf1fcc33747ef8fe219ba3f4c7ef0cdd1b363f4866e802b1b3400a46cb8d960052364c6c900291b163628014a68b0d1c0cb828506d94a3e07e805b251d4b0e03292c2a44b022c912521f8116487a910c08b2441478e03391e2815b021c05640a9810e02a20fac06503e911be046846e83fb01940fe41f980ca07e20fbc06503ed07ee03281fa8493022c124424181160902121c08b048509160458244a3b7022c8ed42478116091a03dc06100f5029e04380a6814b021c05240ab810e02aa03bc06100ed472e04491ca82cf02240b3416b811205aa205c06708151036033840ca6871a3c3535341876a101a8f7c04d23dd01d60278074a67f0a8406446df8dbe1fd439381a48f5b018c3d653359ab205d46a153318ae200d297bc6130d651d2e3f3874aa5df04fc0b892eb817a068a974c49523d51c66071808702c605bc0538719014901ce039812980c604a2969c1e3230b18743595181841644d23a0c20b20b9049603181248e7703dc0b18715a5d205cc0b88e248de7020c1a382390e821ee4376816300060252226c24f049a39f20b1c083032e0d1c99a815e817b020c39487250fc2201c39f871525ed01e603192ee80e7058c03990f9228a413c8928feb00ba09f40408195037a4b4c84380db0e623ae41278173046a1cec3a088070f721bcc37680bd012a00dc022918100c201e42268443231612a48c252d383fe499e98d90d48f5b012c933407380e6410487591191fa602040cb8347051206f4179933e80e709fc39887ad00ba4b4c81f8fc91d3203440ff90c1009a4c6c838838d02e64bac09b913301020184039807901da113c2249131225244b423d804509524aa2975c1970e3a4b3c0d152d384fe020c0de92d31f1638fc0cb834701a2093c11c87410f721bb438d92eb1f3a05cc04a800302bd4bae98d81ff1f554b4e0de808304fe066417992d325d63954810824f071a08d439d88070ed20dc2975c2f3033206f4041827f068e03f411c873b0e82201c3dc87690e364bac0af838d25d339b40ba8f1aa5a74b4c0ff91f7009a40ba969c2f3033206f4041827f068e4cfa3d6c27f21ca40dc7dd8e8d0106065c1a380fd049e08dc3a087b90e36057c397c1751e5d1c760cb805d05e64b4a0b1c16326611c6631091e68e0f4ba439d43fd8a9a46320b1c3fd0e5e43ac8728db7206e3eec0418347032e03f438c816302be1c1c9a2906a8e0f05bc06b805904fe023c0cd80e3255e1cf43fa86df0e0e4d0408e84dd0a5e15342a787ad2212441c40584350e3a01c401d817ea55f020c0438239046e06ec12592af21711c6607e819701ae0d1c041827f0e2e1c5438c87f5100e1f8438087250e7e08e411b80050376092c85c934320d604cc1c681a3268b05c4797534380a2021c07180a51e5e05bc096810ca68304ec99cc54d22114cce3b783728e5f4ccc3975337810205bc0af80fb1dd51cbe99b82890102065c9a0933b22310ff699883fd266643ac8728db7206e3eec746827f01060d1c02c80d70072093c11b873d0e821fd43dc86df0dda02540b9906b0a9a153c8849107027610d403843fda6724cc4040819707fa43ac8728e8d04fe0d1c127933d046d)) (q (ReplayFast.packedGroup 6 0x10c14181bd220e44366f28d43068e021c11c873d25361c746b9910b80c60322883c061263a3ae41a380c906be20724e6cfeb07f64582086c16f008601cc14a9107021a37946a18347235e09ac1af89cc821b043438a816f2219043614a8283037a0174885810d1d91442e0b78283037a442c94352af832e063c8435287a13e05c47b451af82de4a948b4cd9702e23562883c073220e06d2886c04b00ee130c053510b852a4a94025824b04d601dc0538235082211cc29d874309361e5422184b9095612a48d75107850606f41c382b10736441c75c8eb1068e065c1768807900e08e2883d2c5254a1c4e6d386dd8402376a086c0831d723b3c1a3819709564aea021c073206e010c6db810d1d1a1c4c36e906b031e4a1c0668039221603cc88392ed0dbf1b7c038510b80e640dc0218db7021a3a3438986dd20d6442c0c792870526033401c82bf04964b9a885c39522d11b76039903721ca010c6db810d1d1a1c4c9438293019a00e40778399255e02ec143910d22161b7437186e70f2a025412582c50c82195c88392ed097d4abe03990e50086043474692af0e254af632c86b2a21701c41638657221610dc88352afa06e36dc1cc80ef250e0a4c0668039257a4a1c066920721720e641498039255d4af636e86e725ca0252957c0ef00e20afc13491eb0d66441c2a9843522114a1e0b7817320d603bc7e94713808636dc0868e8d019a439481b90f9050a0d1c0cb9287017a1c4c0d2906a8e27010c6db90e521f2043474680cd250e00e481b87130db601c4372809725da441c208847300e603bc26a865923d54a1e81b810d0e5e3a328b4d0f10446442a086c0431b6e01cc072810d05264a1c85c8739a58a01448b4410da55e439481b90f90e7240dc87290f9255e04347975157a2ae0afa086c0fb02194abe03980431b6e05bc95749cd8c122732957d2c521724a1e10d910a8e73000c00281628e270d1c14287130e72478c00782388e2f0e6414980e5258a014413381830152432c162410da3c61c5c380810ca3c70d1c0cb815e9fa70e640da4043a06e01cc3988fd320d6010c878928723c5010e74680cf02e6063c07590e5255e43e41ca8293057e478c1258e8d019e010c97352af850a481c8f1d21121713f4e8f190f11fa64a1e10c910aa3c73cbc74680eb21ca0e6c98d90b903760c7c87c829323030afc163861b04e945be1499316a2d3099c16180a922b318648ef515784d61aca8a9c56b0c1544f60c792eaa19718643594fd3a63642e211bc7710c5901ce11b90eb00e644f410791569017069404b87f38dce1c923b4c175240d1d061d983f087f70bc4947423787f608dc03987688d8b1594305444d812a043438086e887f708dc03986c5046e06f413e83fb049e08d497080d101060174039844d031e05cc9b386f90de600dc02282071bb645a49349177095245bc221926c8d8b081c82443fb846e01cc99d82071d6101ce03993650e8243ac88c918110163a9c8758283208241dc0b980cf240e432c026808100ba3d0402083fb028647d4936915501da113c22491532292453423d84a90fe50fee8758283031e06f407d808100ba4a1c94b86c50eea4abc1fd811d02523f4a1fdc3a707f645348f191530d7612ac8ac52af85d60c0c08d8fd2a40f09449575181a302202a37ec6fd02191bce01c80cd0de546069a792bc8e834d9411b92070e8246049b6936b0082082c7b6536d84fa06f49b3936b84163b329b4c53f09f14d9e06d8173049e1bca903c23704fa4d940399207207e3954810824f01a24d9c1048d8aa6cf4c6c95e902f02de4aba903c237089a481c8384237a06e08dc87253658e624cec40590eaa6ab038c0da533b8e624d5499d90e4a6b3153c89853558e624d649aa53638c6e03229b0c3ad080d4d7e2c486b2a6bb00cc1f7535b8c3a126a9acc2090416380a9abc1c303c51bf694b86fca6ab08dc81b52f18eea4bc29a9d1c5265b1d9c33747fd89561ff2702c4a9095637d47028067267d1c1e0c78706a61f3da4255933f1edd1ff635d8e04889b08dc039820b0ffa428c1058209040e07fc0de844ca5530eb4207444d84f611347588f4b049e03440ba80410de5113613d844d046a4b8437692a901a23b32954d30f23ee4c6c95e803726a639f2226c24f089a4c6c6a147fd84124aa4104932d0ffa1cc499e8d58a65b081c98e932c8ffb08240ff839701c61cc40da87fd1b4d4d4e0b78094a6a306d49a7c53d03154d362ca840ea59b057c9668238a69714fc3595349875a102a9a3c53d0d654cf699e92a71ae54cf609893338a9a3802997c3a908014ba697480a6a653125405452f59cda1c5497a8f1aa61f350c99a8d5925eb010404a52a98e62365a155c4c50cc508de03982ab20d608dc95490f1043e442a954d2f525523cba97cc4a90fe94aa609592a8a5eb1cc406d8e8d049e05cc0c78f2f00824b9e04a92e70dd54bbe073849101514bb621b910aa55f010c0dd86f3812a4b2411a42ab84f60aac746824f01a208dc0748f2f02ea010404a86e50e7208d40dd86f321714aa67dd92a7860604a23fec7fd03061aca1d9c3b3076219f28a2c05104da374624c80a8935309b435947fd80a209b43fe80a90c2626a415489e08ffb014413680a90c32184c51b42ab8e6208de6db8221221501ce03982eb046e0aac8a290412232) (q (ReplayFast.packedGroup 6 0xee41db867c8de7010c6db80151e5e051c99c41bb81060a1494540bd81060a141a392ba808701cc00a9211217206ec07590371e5e03ec021906b028204ac0b890f11f76058c9b790f8808701cc90890b91e5e40dc0dd80eb0e623a3418f90f907324d4200ac0bd002a010c6e380d501b24d648384043802a02f4039804320e2033c98c8e98808700540218127a6361bcc86040158086005498680bd002a0334021812704223b3236ec20d0219049e05e801501aa010c03981270406084485182930732436a1e0c3b307d9049e05e801501aa010c0de80b1016601cc09390871e360d1c07d92cd02de4b141019062824f005402181bd017a02c405980cb00e6080c108820d024e45847a590d1068e03ec962816f2599049e7b680fb231e06f49bc8162802b02f40218073002a362c98c8e55019e408404ed31b227a40ba00ac0bd008601cc00a8126808f09ac99440158196011c00a93351a86033c6cb91af1c05005600a809d016b4cec06792e4815f02bc06780dd1d9102be73680d3213d02761cc934f23fd005614981bd016a02cc065805d072a4dbc8c082c7057e1c544e68641049603ec11a873d0e864b84380929b0ee2005406780dd1c7e3b24947865703da18a476740158dda02bc73680d30082027484f810f002a0f04934908e808f032c3988d590dba45a438380cb016602c436e8d9701f606f4966834305260e5495392c71ae6369c02382eb07091b7638b8da70dba0e649538e051ae51c4e3e087b10a5d049e02181bd017a02cc06580730e26201409393191f57273407d81631d72033c84349cd9e36033c7124127808606f403980bd019602cc3898805024e02cc9be931d2636273486a8205231d27360de92e326e11eb626682c68e271c4c9bd471d9e4608047a5471382de06f488392990e3a1c4c6a18eb91d6247dc100804d26e51c4e96287ad0e251c760de937d258206f496292a5049608d439e929b139a1c747d552c19d724b0471f537d837a37946b992c1868e1c749608238a6f71c5498c9168a6f305bc94c44b581de06d205ec0bd008612d49bac21122694ba607792988e730b3c17144b580e602f46e38043096a1bce1029134896b484486040bd808601cc05e92e9096a4c3236fc031081d12d614984b5031e080c10686df21a242040778399057e09a48f346df896a06549539374896b0a0c0de805d0e72084410691790de64dec7669379007205cc25a86dea6f70e5414980830df24a8c970929b04720d0c976838505d64a3c80044b58de603cc766937902e646e425a880aa6f303bc85146f3872a0a4c15f824b1d9a1bcc0b7937902e6428a9bcc39503694dde01481248e7303941498203041a4ddc1ca873921a14dde10890dba58e436a974c0bd25d2010c986c21120b94ba605e804300e64ba407280ef261a08448c7530da55e0a0c0de834704721cfc948872926ed4ba605e8043050606f40398203041a4ba405c8197255e43548b0839b25324c340b78eb90a9e15343798039231646341258435059201c432086e326cf1e5425f52e9817a010c108918f00e6010c05e8203042208349748283037a0d1c11c873f25221ca49b393778e2a478c07d81a51e354d9e0218283037a0d1c11c873f252201cc05e8203042208349749366a6eb08448005367821a4d9c94c410d821a3ac29b9ce7d063e3c8a9b8ce3f063e3baa974d2e9231d4c36962805104ce02a42a1839b21960b22974c283037a0d1c11c873f25224ba4986816f258a418c0b88f22a5d34ba49b3c16f261b478c07d8f6ca5d34b1494c90d0a21b184c305410d863e3d2a05ec04300e602f40868d8b01d64d9a1fdc2f12091043614181bd021a03ac07280ef01e6350c6cb8dff02e6063c1fd8d730e0e1ff69768d59068603ec96643fb831e0a4c14181bd0106017407e92cd06860fec1c282eb251e480c3fe86f687f7063c1c383950346376c393929b07f504369b3810d1c0735cc9538706821b0434383cddb041e380a086c293050606f41ca87071a8644346cb8173021944361ca8e05a61a46ba383c39505260a0c0de8e051b2e4434086c707021944361ca91691c0b06541498283037a020c02e91af02de381488692da821b043415f4e05810e0a4c70280c91bfe005c974536fa4f64db600d91f4a6cf01849b3936b803247d299dd33b21014d9e14980c8a6cb15942c5533b841e428a8c0c39905264c6c8c052e5a5ca3ac2976c293072a0c0c1c252eb8c1e4b9e3188608a5cb083c7664fab9fc208047d55287831e06547ce5267a63a38fa8d7c39905260a0c0de819501fa4b341a1838505d64a3c382910d857e4ab4086c24b046902f6021828300e6043407580e501de362c6f28d971a864abc1a38173017904360218073021a362c886913d840a4172023c05d0fce011c07c86fca21b4844817438fa05e0804824410d80860a0c039810d235e499c8868de51b2e0d1c1c7913ca21b0a0c903910d24224352886c283240e4432933c08f0e2946be0de9107235e379418f8d58a35f0a0c9039267221b06f418f92111e45441e047816f02ea4cd47a98283037a0d1c0cb82390e7e1db48ff838707360db41768f4a817b02f40d2410d821a010c0de9107100b37944028162a20f043402181bd0e623ae40b180fb1c4904360398043050606f40869107221a4c6438a5107821a) (ReplayFast.packedGroup 6 0x17cc4b3847f12da1acc39f861510f5203e29d92f68e7f25243d9874b00fe020c15382568be7021404185f288ff1cfc23f47ad85664c1223fc9490f5a11fc3d947ad92921ecc3ed87ad0e96203c03e807f0106151c32f82a32456236c4b986bd0526032415d825710f525ce34689728e7f25243d987db0e7d25ce3608972835f06bc06449499292020404285329b2f0ae41d04d8b847a181a4e6c5650b1924e63c587b291730ae432f48978382090a403c7fb0fb10d461a8868d0d7e25ca1a8c081010a020c35e836506f60de44a48939112e22e426e82cd06a220163b285368ffb134c064473f810a020c31286310e7d11fe3ed87ad08fe1d0c43d47ad810a020c30b860f12ae259c3b4c55f0be911fe041807f0e96095c151878b010a198c259847f098e243a3a1c61b0d651cfe2f989668e7b136c29a473b810e038c064471d875a11042034719a6161692383c053014d1bce1a383728ddb11b423883af09491b96140828d1d411b760d791ca8d8b03c406446298082016c06784510fce15ce94b86e488a305dc04a436d84fe0e341b643c38ad618121c7c27f071a1be43b7836c846b14f40c641a1a62201c20c1ce6d08f6423a0b1c53b02ce006c05341278096029a086c2950cae18fa05ec089019202d60118166815f1884251409d8c8a16643144073820a0b440b5406b83320bcc08d404383c60b4c17240378c221b1200ac073002a00dc872804326ea371a02ec0531ba1010e093907101d63cdc8fa812b00364b7c7e44037802a02f403580bd00e6027401b8d8b20420184067927d1ca900de04e80bd0086005403980af050606f402e8707006e1cc405a4037a4d2484403080cb010649f438a89cd030a47d403d8fab01f600dc1498395057e0b1c12586570cb2131411a86090b261cf45578a8d14de1b2c1e181a1211d02be04e80bd0086005403980af050606f43988706813b02740218073021a362c82492111b4d04362a780bd0196010c03986f301a604341498399036a14f40b191571a85058e06583990ed206d2086c0bd00e6005402186f301a602741c79211021a1bb41008e7c821b0054021809d0e620e3a04ec043021a02746c5410d80e602f40658043037a043494c816f0a7a4a9c402931d0315043608680bd0196010c0de801500e6060c2ab8162863f114403d41839ae63bac2b9931d23020c7c7f5416381fa060c38c81630dba460470081311ab11c660b792e88dbb3d4c098918c8307023c98e87430305043605e8073021a066c06e80af263237fa086c6dd017a01cc2a6810c8dbb02f402180150dba01ca376d17701a63ac236ec10d0de6034c0c185730262380498e8eca8ae7499c6b941839ab24c74712410d9b2e4c6405740bd802a04340c180bd204204fc78140bd830601cc00a8043017a04321fec573266102f605e83fd027e051c2a590a087fb3c6c0a6854b1ed502f602e81bd05061bb41fe80bd24f64bb40808360817b4abc36e80bd07fa018c38c813f063e427c73684ab010e03948fd90a48e330ff40318f6909563dbc96f829500524c1c39d46ed8dda051409f90808ddb3c6c0a58f4a8dbb3d4c09f908687fb0ff47ce813f1dd50ff609681331e35060e086801503063c0c0a3854d20b5060e03980150086060c08642c58aea19f20c1c54f030508e611c812d028e3ffa11cceeb02763daa0c1c0ef030608e41cc81b50a7a062c1628293010e442a162c2c51fc205147754239830606f437686dd03061bb438c81bd05060d1c11c873f2522065c02e82c501de06d43d6816f07fa058c02880fb0e391c660de8283068e08e439f876d032e0e1c1b682eb05da4cac7a5812501f6006c38c46eda2c205147a942c5827204b47a5418381de0e6c0da853d031603bc1cd8183052606d429e9156830703bc0c1934f2531060e1cd80ef03060144162820321a90b1614181bd068e065c11c873f036a4a440b7815f01f61bb20c1c39b01de0a0c0de805d07fa4a640c186b304d60b1405447ad810e06d40648063266d1bb61018f2287fb0a543768f53028e0ff2376c197017a1c6407d8f6909563dba086c043050606f400a8073021a1bb43838d8a8e2f103c22b47079b2e063c6ac9169028204ac3fe88048ddb010c141801500e61bb47019211050606f4403921101d6018493e807b0e2a1c1c38b8293072a1eb2376c0730086005414186ed1c0748448108f03205e4c6472a8177240d1bb69088283037a017437688078e621c5440392071e46418c0a090d0900f389475881411cd91bb690880eb00c2020c93e91f50e2a006401b87070e2e0a4c1ca936f057e4a1c1258235255a4b8496d86ed261e4bd404a812b1c7d1ff66ed87fd1ae51d0e0988e00871f376c14181bd1bca0d1c0cb82ed0662201a086c073008600543a1810d1ab2376c0a49332821b01cc00a80430e864844086838e9b4f0804817410d80e600540218743021a1da6398934e821b484407787311fa60a0c38e810d1d721da486a410d837a043410093728e870a0c3a18d8b24224c74974902f1caa05bc9034743873603bc14181bd0e8635640da816f267a20123a1c0ef24224c748c092e902de1c1c38bceb9240e4352383c16326e603ec9038e248de706f46ff90590de63da2162c61905891bce077931d23023b2418f918a808700540218db70de641ac09f8f2e8773)))) (q (q (ReplayFast.packedGroup 6 0x242c01f4da18c6a1972485d2e7045a1ac4125890b263a4b1a485c6b10496021c044931d10ba20ec29c853b124e244408580931c2100fe9bb833f1afe092c00c890b073647dc01f8d83045a39ec85e902a9b07031401581f50116022481890390412360a01fc01923ee0e6c97380c5005607d40458e79007e368474b8dad0426437a74bc20303fe37026d0c0c5005607d40458da0807f39e4359801923ee0e5c1cd80c5005607d412580870116078c96985890c2e43240cb932902b64cac9858e191a723a0c71b8e9d1d2e035c179812d007d4c2e043808b011205d4049930b1e4e0bcc447532b810e022c74981751e654ca604588610bc20a9c88e50c98116445487182091b8539e61cb839b0496021c1168347219242f473c50c984a2093475050bd8d66023400c808b0056078c01b86170d7e25da77cc85302ba242273dc087011209441268e4a9cf339ec12790c892b7023404384c70941242e9bb833f1afe4b9c125801900561acc73c8ef91cc208b448586bf12ee185c30c81e312b642f4488490b82ba092c06280bf011a0064045802b006e183c30981e305864ca481581d312153be6062802b03ea092c05f808d0032022c4238ef910ba00dc307861303c60b0c99588529df30b341168ef906ca0d2c3b087bb0d7e218430b885b0bb641860e98f0f8abe15f277cc24b018a02fc046808b07424394161861910a539e69738e7910b2252c1168e609cf30cfc6bf92e70d66092c06280bf011a0064045802b006e183c30981e30586251473c89089cc3022c77c8e6102e605d47874e619df2021c0458e1902e2398273bc087011639dc0b990609cf3021c9958859129e024c15381d31cf14cae99486bf10c14ca6043808b01120574049902b1c96093472450bd810e022442e92c70126074c7224da1a17a368410490b2a58f4b1c42e531d811a0064045802b006e182c0f193198cf20b9a988c4650bdd42fe85f8fa705e642ca987c4650a5d4c2e985930d072e3b92986ced91c1e05cc76d530b9dbe0d1c76c52558d164952983c4d90a2613aa6bfd377118a35fc973886525d305744a952319e1a353c1088f20a24b1a2c08c85130216141491884eaa1cb08b423290e522494b9e29e92e6a1cb3f2417990e4a5cf021c044903d83620622816c55f045a11942fa502b810e022c0448e452052093c8154d7f9afe219480bc53d1eff021c044818a9aff023400c808b00560224973824b25d235fc0f1803712f608b481e83971df135fe97492e7018a00ac0fa80bf010e00640458089108647d49838e45205a3dfc8148d7f049e0e541cb8133202d4c1e046808b0112074c4b1803712f608b4982cd83040640c2973c8a9059a221497492e6a5eb13748e952e9818a00ac0fa88a9010e0224974839b25db4b941798ed91efa05dc71752e9817e00648fa88430112250c08c8f811ac208247c252e7817e021c00c808b01120d343b087bb10864b9c139826f0c3e186c30a81d112c625fc4bd855f0bae15f2973c39507363e248fa901b0266361a972c0870112404c77b81771c8d4b8e30d8272a59b08b41a785f10ec71f6c3b152c98f8615ea80ac1d31ed93be6043808b0112392480a81771df13c562af8f14a58f05744a55287811a022c9734f158bb615f277ec0870112399e77e92871e2a05d473352c18ebe1d5277ecefd20354aee13482c2a55f021c04490191c9a05dc77d48038dae200a94cd1ef0749395e0bb81711cad4a2e35f88c09dfb3bf40bb8e4ea50f05c40b98e1ea09b05d47384eb39e9e41340ba8eb2a50b0a5c0e381f6807f00fc93ed285023549ee0df925d2585499e148918ea40f014c05451ff8cca19ac28141cd839a073c33e51af810609ec37c518f837e07da8c5c0ef07360afa75cc47508f63ae28c0c53b09121aca8bbc0ef019145a6147825d22c307041205157a2ae375410690eea2af087c103821d1b7944f62ec85d31929171e2e385cd0b82323a885c55f0afd403602a87409f9711dc23a8e209ef31afc6284f398f361f62779c6c3169d06860d083fe847308e4779812d028e40342f58fca9de73ce409d8edf0bd63bca79ccf390bd63de2883ce290276383a878c60d0c2611aa17ec0f101c6389a17ac2f50cd20bf286dc477012d4356127809525924b42868c19501fa057a860c61f015142e608292648ef7016c3bd50a580aa00d2847c56d21031a5c33e476b850a06f417981ef0ed60dc2051c2b70c42028c139506b89621664200506381fe04927e9c35705320e127ddc69106761aaa164c26b01ca02a2160c2c901860b027d5c37505ae0d6a7b7c3a522de1562177d0f305de3efa7b6c55d0af93d4e2ae86cc9e9714e43594f2f8a7213da0bec71f02f93c8e19d831a9d9f183c3594ecd8c3e1aca765c57b0f761f62764c6170cc50fd62b481d70b190fae1f5801f07e93ac607380a89c0b0ebc1f64e038cf216426e8c2d106c1369e3cc87bf0af619ac274497383ba0b9a4b6c3dd09fd259e07791fc92af13342ac43b18cee16342c5805507620fb24a4c3e30b21248e11e8360921f1e6c3b048db8aca181243dc1b1073d1cfe2b480348be71ec43cd84ea88ff15a42b3803486a317cc23f896d0d860d4446d45f392921ecc3ed878b010a01fc31285f312ce203c4878481077e1cfc358853912460f2c9b289568e7f25243d987db0c4a) (ReplayFast.packedGroup 6 0x24ae0e982a504b5247602980ac917702340459152916704647f348b18c4e158438c4875807e21d4354868d10e9221e0f6822490eb2184062802b03ea00546c1803f10ea22944b7888112fd21d635f887491030cb40f690f490eb2184062802b03ea00fc4ba88a903da43d4195884290e7172c4ba486190c200546c1803f10e625bc2e785d112fe1abc48048738bc2218401f85e30b9625d435788fa90c31a4c00a8d83007e1aa4430897f0bb618244af48618d7e00fc35480150bae258c304c0870116187c0ee8274802b005430488c510c24a2a434cfcf21d20bcc89d4861802a18244628887065a00fc434808725ce244c42488af01263ad42e785e50bb622ec45688b710b7133430b88578c6a196a304c0150c11205e085930c8c13221c97388491166182429288b110aa2072304c03f23e1005601f886125ce182400a887523e221142928873102e215626c9124802b00fc9739377002a215c42a885d045a47c405f8019011614a440a807702323b7c7e381451acd215642b80bf011a00b400c808b006e1a3442d86ab0a4a14a442a881510a201dc1f8811907923b9c6b781451fb9005601f888126ee00540ae91f10a9a24aa484c22d02323e0a00ac03f1102023404580891c7a35fc116801512961a3435585250a520234045803726ee021c016801907e2247429d8551126624244188119112524768159377010e24cc48e89091062024c08581191c1d38f61b2868d073e15343554d7f859a0d2c3b0879b0d1a1aac4998525123a20c44adc10b260d182697388610c1200fc9bb888510ca256c4a9888525ce2194062808b005602240ae880f12f608b481d8f8305e207d4818495ba6ee03140468087011600ac04489170126256c116897b12a605746bf81fd12ef15ac31c860c92b7021c045808925d239223adc6930eb5253e0e98580925702240438d7f25ca4abc1788e791db1224e4498e4108ea38f2449c47708f23fd2448c68f0d51223e1d5928891030314433c02b03e9218630488a9007e4ddc44988610a4a47c2430d2e7108e0574433808d010e00b400c808b01122244430853b111e024c724822d114200dc44a83f3208d218644892e7108e057443380bf00320224430868d0d5614a440d80770216353409c8ed88c1322049738609108e224c0ae80870116022435f88a5217a22841168e490126223c489c53b12b52186043808b011240ec726822d0126228497b888e8c134ddc01f88810c124b9c489853910c1244e9738f4b0d7e021c044892b129e057474a822d12ee184c4898093065a393274ac08b01124122495c60f0c323a52304c88125ce24ac825803f26ee182435f808b0112256c815894f12ee057411690488c131afc062808d010e00b4045802b01123be4489894f012605747248d7f045a07f44bb86390ad643c43044ef9a17a3a5677c90bf258e08b474a4ef98116022477c832d122208b481d50bf818a021c0158089012607d46bf502b811a022c01b8087005a0064815504b807e2182815c6132055218635f886112b6214c42c904b10ba42f63079286a0970234045822d217924ae01f888125ce0234045853b125608b4825885910a642f6232832d2241412e116808b01123a5477c9049865a40ea74ac0870116024c1968e9492572204973853b0d6224aa6bfce4d1c5e0bc4723492b811a021c01680190116022435f8d7f10c225dc495894f122600dc0ae809307e6257c823c3cb1ca135fe6bf9287258d35fe01f928712220cb46bf502f87961fbe3f790298f3e13a277ec79f0fdd3a5e30b86b29cfb3c4c77d81731c3935fe0468087005a00640448e4d209211e423b9047209613341f6488190ce00fc9bb88770112205c19792e7108a05747c3811910e900fe9bb833f1afe00fc73e8e9710ce031401581f51dfa4b9c4229029011a006401580890d6621dc0ae86bf1102256c307861710e221f40f18465206e40bc0ff904092b718644ad502b8946128426183f0a0531a14814853910e540a642290290a3e205a814c6b1064640a43cf88010d7e1a8c44085e50cc613344365029902e042c98388749dfb3a5c062918b072a00ac0fa886725ce39ec4224e979d2e1afc062802b03ea0e6c1ca8d83114a021c044818510c239ee7308efd068e39ea74bcd83010e022c139826f0d62185430f86bf114a25dc34282cd1d2d3c5629184f69d2f257c2af81d106463c542ed87bd0f8620fc36687ff09ae1a8c286851f09f224aa73ec03f067e35fc434928b1b07021c04582b925c500fe19f8d7f007e4b9c4248e7d116222d41258d830d6614ec4578093011a021c98e881d117a042c2328e249cfb14e445a86b31b07092c0468087003200ac35f88c10c1e185c30c88bd116e078c45781d30126119473e49458c561ee437c490b9e1605cc70a403fa6ee4b9c01f890b128a02340458037018a00ac0fa80871cee3a5c1cd83971b0614ec9638ef92052024c9958d3904123a0a814c08d0116211c87288589d2f022c7308847102a215c08c8edf1ace04fc7c94e77817e4daa4a2c90b26ee0cfc6bf92e7018a00ac0fa824b017e0064045808903c63a5c42d88951cee47d44a2815d26093a5e125802b0032078c74b4e77811602248148e77072e42fa74bc08b0bb6074c8624e4f9c5e391c1798e4e9cf7021c04492ed1df939e60bb8f7c9217)) (q (ReplayFast.packedGroup 6 0x2d60b180b500ca019c8348211213502d624b8163086e02d49bc813f01aa00ec2a380f903224a040d2454780ce018c7fd44978a8e058c0339327236502d62a3816326f2019c032816f02ee02d48818ec3092e4b1486c449780ce01948818209229d02d69bc816f02c610ac05a817102de019c06080171ca6414c0538497106712643594813a4ca06122a3c16326f204fc20891e90a8e20cc9d2818d1025350694d80f90fce07a4365483382de008c03393791066059c729483382de030400b80a70a7610449e1416380ce01849bc841100c635c407c883326fe37e49d48d950256064408e929b0e4e058c6fb8551279a033c6a053cd8aa2018403380631ae2064409581a502ee35069e18d4082c7018403380631ae2064407c812b023a4a6c39380c1002e03740d2816f02ee05c46a08d89014e02940b191f2a78b05dc9e253cb810606f436453c5819e025a9d4c06100ce4dfc2a68df8a6ff018403380631ae204c4416483380c2019c4198df726fe1f846fc5399804e005c29c93a8a6ff0184033937900c635c49bf812b0a9a36529bfc833273214e4292806100ce20cc6fb84110d664f1441384b7107a4e049bf8deb08ea37d29e2c8410c324efa9ccc411279e14ec9e293990d65202e0bb880a9067018403380631ae24de42a78d9502564f2c03080671bf637649e688410d4a14949e784c7107a17242ea8832a79f20ac208806700c2009c00b882707da0f146f553cd80ce01846fd85cd0bbe20dc999883ca79701840338df90a2a143c420882b0a8e1a9c33984f8a79319dc27e53c580ce01849e393c51bd54f1e9c18df3082638229e2cdf7085237ea9e1c6b3274b030424a93a509a94e0e20e9382a7374e6c8cb53c18c2e3b7a9dfc6bf10794ef620e8d5ea77708b48e253b981461a8a9dbc421085a37aa9c7d38f1ab94eae21284231eed4e4e0338061275e4eaa21cd393233210e48cd5393885e4e4a9dac419084a108c8d353b3840644429d8c20922bd4ebe2118425083e46f29d6c0c1091e4e0426a53aba412382c03380612412106c70453a98a760fb29d3cdfb082a37ca9d2c0170e863ac29d1d3951bf14e8624791e8a73f04dc9cec191035137fe31c86bc9a8b37fc23c8d44a5db1a5497650d9840643629cdc43723354e66013801707e218741f653978c3a477a9cacdf1082e382a9c9c43123694e469c88435086e46d29c8d1b1087246ca9bcd37900ce4e447b0806700c2355c21b8f64a7234de403080671aae3d9421c854b1ec54de69bc841f084a108c7bb854b1ee54de60309379271f10846af537980c235742a593791ab54e36351938b8d9a1fda9c4c137270f140441646d58daa1a8a9c2c77d253e480c951800902394e0e20b8deea66f158c2c645bba66e36f22dbc5bb0ce216da8b3d167087245ce2119174a2cf45cc212917ca03f407c218841922e9407e8b3842522d9394e729901f02ea39aa729c17702e2394a9c0c027002e186430b83eea6671a4c999537f804e4df26becd331a9e34bc0b98d4c9a6734cc69a81751af934ce0bb81711a654df630c860f08dd3ed60f68fb4a6f7019c0308dd9083a37829bcc06700c2357c20e8d56a6eb1aec190537380ce018c0308d79083a35c29b8c06700c2367420e8d94a6df185c2c5536b8aba15ea99ec2b907494b86031806126793f1e1168fc6867b1a4419e86a89b53080c1048da907364332832c69106764b827d6c68f25a536a603180611f5a36a40999064a6a3358c09e8d92a67b3c4c99e93511aaa4d6609a8d4aa6a3018c0308141269f04ac6b5533d80c63c4c0308d631a9e04bc6c94f139e26052c099813f1dc53c4e99e8f1302723b6a99ec12d028a3e5a99dc1ef0e12048a99cc145025a3f8a99bc1ff1ba94cd6099813f1dd94cce03380650c6a16ea998c425200d4ca696983f0a64f019c03284250422440a419c83725a620ca6d1c20b1b454c766c7820b1b21419e108822120cd4c2e1bc83a0a46301940309230a60b3d1c6a982111e514bb6032806306fe0b5c19052e9906e208c1fc882ca18f082410190c6a5c7187c0ee8e0305c54b860328063059e0c72969c06700ca4b1e2b185b8a55f0194031837b062d4a2e8fa801d03e94a1e30086030b650db60c9836ca17f42fc1245275875210541ff513b809644ea929c04f24e943562b5860ca0db41f4104906c8e370ebc23546eb8d2a1af2119c1cb03e900161a3824f000a057c001800f21a9001638d929125c21bac11980050129435613d90d4a473065407e8122a3e30ef433e518b850607ba8a9c199024544ee07080768bfb17f41de846ea24b1f6c3d951218dda47e2864d2df0641028e34086830d0a19fc33386650d7e1b0405187dd0f6a2e1c61b893d127e33fc1bd86bd19e618f431c85310a5e0324681815708ca32bc9138aa102ba2f8c85fc2d706b9028e5c38c37127a24fc67f837b0d7a33cc312863d0c72032468185ef0be211941148caf01462c541168fab17c5412e03192df00520322824c06503ee00ac0645047859a057491c417ba4a605ea6b7c0931add40ee2078458a057137c1f74ff587923f3e2af857a9df30f246d34ee78d62061a76fc5630b153b2e23e878d0f8938162c6858b00aa381274ac55f1d9617ba73cc2d505cd38f62af87bd0faa17ba6bfc3cf07c200d26b7c17f0e3e13b2499c01b264d) (q (ReplayFast.packedGroup 6 0x189c2f8544b851e0394161544986ba0d7c04582dca88f0224045835e82cb05942195393a86e059496f939285bb0b7416f8034a88b1a143418b48a45f0d7c1ae808b0cea48baa21c379073d510623884a2a87f0a3c121522f86f248bc1af943d85361af29c9c2d706fe1a54a148320a44b0d6c912867c8a4f149c9c9543b835a0e820f8c1f12873101c2dc53d38c3a4f4a864c69105ae0d6c1ae8ec302ca4322a1bc2d706fe0d72a1ac2d706fe0d6aa19c7a70f6150c6a1885d30bbe3232a18cd210bb23262a17c2910cb950b634b942b8ade19f2a14cec306b510ce1b0835d0532090a216c61926951086219842d0842465a3eec7dd0f1a024c2409427877e13f2a12c6170cb5508e26e8b049173186c45c542185ae0d8aa0fcfcf205340a43e2541d89b6506e26c8cf4a8331a2491b54178796490aa0ac6750d51504e3dc877ea82307d42de540f87960f2463047738f761dca6d3c3cb1b4d5036263846ca8171334330528b81d64a2aa04c2290ed14fc69f887c4a80f19842db856f25851cfe286924c87cf164c2c683e70e7d23ae01d88eaa5b34b643315405898a196aa01c323249d500629486a6a7ff014405651f1877647c2743c1ed01263a1a9fec09309014fee266865a84b3024c12c53f985ae0dd41ae53f78076213a9fac051014d4fce07380a6a7e31e7c27753ef879648629f6c3b508dd3b4e1dd84709d5f3b4c75786511dad4fae34785bca7d3174c2ea8c9aa7cf14fc1f284fca7cb1d941a753e38fb61da29f0c6c118a14f7e1de8470a7bb1eb432f53db89da4f663cf87c4a7ab0a6c9ea53d78d2616f239ec15d0e794f56124803308e14f4e1ec8edea7a30c6c9e7c0ff02cd4f362b19178a79703cc16351798d1e16ca3f0d1790fc1490e26d873d248613a2978c0df25e1168e1fc85a2a78f1f043ec85f49dfb157477e41df83be16429e2c4c507b2115a9e1c7c10fb14efe336834ea76b1d9c1a753af838e0a5c124506d888a16da403c8070be9001613f80048377065c0dd5067a0ce41b2440c5cf11011dae0cc876a8de70a14379409d896202723f8c0d90fe14a062599280a18f0834863528b85224a2a9c1c425270510e69da8438a27b170489e5389852645da228c04108a10aae30c82aa8dff04fc37f4f158a723c520e4c1c927114eb602093c4a75303fc96f53a58b7e3db24e6c6171399011e07380468fcf016c3f3539b85a20d6a46dc61111b548962ff9224a3b70a5c8ed435786ae0e829ccc5230ab14e560df81f48f6b14a4926431985ae0c6229bc7dd0f6a14da9c9c4f70ce61a9a9c8c37b0dd540562e290148e6b0a440fd46f18f7e1cd20d0c6f1000200340d0538985fe07e29c3c1bf03f14dfe2358036a6f719e42dc53798aca18442c650f1a1e2181a9b9c67b06394dc61cd8e58a6730b441ae533181ce02aa8c5c29b0c0218fa826c1bd231540961e5910a82c7058c8269024a65314e427c41498292352a993ca2d14020f2c50752e98baa17242ef8d1ea503107c24b521f8d2e158c2d952098bc2172c64b5179a2f248228f6c0eb058d1f868bc8e090fc2382a8bcd3af2721459e6ce8d491af218a46af51658bc61784648512399ca0f2c65f51038b7e17542e98c968b8f32442e38c8aa1b3041c932412781c2049a521ca4314920f2c52250698382078a829c67d0766407e2b780349d87071c90f4e5981de06d46ccc2bf058e365629e87429a8316dc2d98315024920ce14881f6904f09fc06f865123d9202e02980a4816b357409c8eee80af49b400f84068077018c05a803b00ae202c21184252015202e03180611aee10846bc46c98a86063202bc54b00c6018401d805726e635d202bc0b50076018c20f9330807702d43648419083e109401d91a50a96015a0c0c181014d1b2601d8057016a01842a593c68907136c274403b8906015c9bc8061101600ec096854d0a96366201dc0570d92149401d80570d921a9420880b5004e005c413480ba6f204ac02b803b016a1044013801710161a942928827a6524ba2405d37902561b2642080b508224ba499993be890710449bc848302564e643648827096e20f49c086b28d9310449bc848302564e6406e8191016a107420f806108e61b244198d488d930104405454783a21602241c0b500ae107c2a6937083d7154435941e788324692036c4e30cf9015e05a939300da02d421284190846469c208805682c705dc0b88e5880db4de403680b502624e1a036c06100da02d4208816300c202d42088e07082637c49cc855880db01b405a416380ae4e52036c54f272500ee9bc8061007601b40b1812d0262377a0b1c06d016a018c0308d6b08463f92036d37900764b8403080b500c601b46b5841f0aae4ce2036c06100764de409692e10aae058a01dc061007601b40b1d37b1bb901b62a7806100c600ec6b580b51b264e242a58dde80af4eb49cc86b2807701b405a8425083e45ec033901f082202d421280c100ce019487a8209228200ec8bc848309aa195c2db92e8807702d4212937900ca43d410491410406434c0318fe701f2019c8b3803b00ae021425683ab02c61c142ab90850fce06446a081eb2545058e0318fe700ca43d406380c100ae1b249e581e903ce448c3a7825d0322066415f90850732459205ac547016a058c033854f2721151e2a680b4892f4e6c21584312365) (ReplayFast.packedGroup 6 0x940d750c98ff21a8a17ac2d105ea0de41ad81b107420a3c12181c105cd40a626e8cce9ef3136c26c8cf2982f009412142f585a20bd2609c1191fc90bd67bc82f50d8245649c98c13182e30f460d8b4f07961a14241879f1002432419789e0982f45649c98c1724862d1434285db29721fe4351832f13a9305e8ac8c170796176c801941e982745646118c2918262d1c34294bd20521fe4864c5db0d4540a623287af0fae1da411483611842055c97a4f7985ea1b048148f7895c71b0435f8ae2a0531afc36080a327262d442ed902929761a8a814c32f13c5400e26d84d9185d327e35f8ce695f30f2c57c42f585a20bd25b9c6750d4d2b7626e86cc8b47189c2d148c789b252aca5b425ba942096a378c68f28011b261e485d5283d0bd6a27853d05ea06c41bc83a106b60a3c12180250d921acc91586228d9306c406480a10d910bd6378868d118e2dcca74869305ea2b745968cc31a520f2c2748b1b8f3a1f0c80a4add8d1a490c65894c302ae1a543468b1a85eb1a34a74869502ca04943498cd1161e33a46168ca916fa339423294b505ea055c56e91d285eb1a4c3468ce50d2a2df4674867f06ba10cc1b083650d6e00cc114846f0ed228443ec81190eae1e9c28390030b420bd25b9c6930d1a346466c8cf5196e345426c85c5290527e691a93a4918f1a34239947129d21a544fc86c3118d27e634691590d2634ac59794e913f2055c2988add8f621eec80a49f98d720d72463cc3916a6530c0ab94b713c91bc646386f113f253a456e948702ae327c9c98b72993f0f2c5b34b7399622c6e5b794b714052be61e48c6495bb27e4a748cd12726521c5be8157296e28424fccd1919b22c7467a8cb70abe13641e584e90f3a1f0c0e9857e8de31bc4a0083eb08da2b744fc84db09ba508c6668b1b140927e6a00948702ae4324831846d13f22be4a078b6789d22c46a37879695f35004a4381572192418ca4f92430a621ec43dd90c915f231641e494e095f314c43d8879b09060f245aa94b713cd27e6a0083eb219253c457c940107d6432429887b10f7627e458d94b716ce2c445ab4b1b993e319c588c46503a60a9486b49f993f227a41e394e095bb2b7426d84dd18412b76a0083eb290e055c864906308da2b745888b4f186a1a2ca5989e09623490c8144adda802304ca788b471842300c23283c729de3fca378cadd28020faca4390c920c62c6c5b984d919e22dfc5888c751956284c19381d3054a01bc2ee86f120492c6ea008b731fee13a43ce87c3294a2c6c64294e18bba253aa52c4e90f3a1f0c2af94a50afd3fde1e594ea96e7331c5b98ca118d2281c1e381190bba3fda56ecadd1879231e46394e0a9c70e0431b86bca9c3513c0b294df29c20dfca3f54c1985a1b0c675547198821b0ca6048c782ca513ca6f853d2196231c36194dd004a005c030806729c6539c1919470918f5374012801700c2019ca7194e7118e0c8c01d549fa8460fac864846d15f2490c57383c9293d2be65628b0515d22be41e38465134604647f954f1999a2de434594b3141940a660083c92052507aa77c11913ad53b60d78558a9d70f2462d4add95ba308aa11c4db284553a626d84dd19a1539e0f182e2a9cb00ec46354e38a52130c22d54e1a44a1af2a6ed44f292a0b9c0e181e3003e015423894dca9bf19cc271802707660eeca6e943d870250f41ad54dd8a7a536c24e80a10191536e26480c8a9b344948e9525983824962a6bd22b074914ce2f791250a65407e2b6901ea85b50b401a54d5854e3f5aa69c3d109f9534602a83ef299f00cc0f154cda7260d02a65c05509f9532622f852ea98f44943b454c58c6a19748b7865aa9870b4490a82e6a8db51b43de54c19a36456465b54bf8f5e14c2a5ec329065e275aa5dc7f929731efca528f0ea96f1a2ca5954b586520c9c50854b3823224e2a58c3cb0792318aa57c4d90abe1fbaa56c4dd127150a692687c50a1a1e7c24150d7878e01bc86b9149242237b249cd4330a6111f649c847c8db31b643de50298bba300256ecc17185e2b741e584d92052409218cc2d728520c620b2c02f02c952ae0ab8186a95315743f546918d22529e19d86a8a94b074417354a38abe17c2a50c74d0f8d1bc63788226a93f1774a0f549d8ac21a2431385a583da1692a19d4330a09526e8f88470a93344942f754978066138aa4ac38124a20a6c9cd53d989da4f647e7540983a65212921c4650796120c921879d02ae1f6ca048360a927150427f82e700aa52461d983eea91f1574592548d96ea282408c8cc895bb074c56e548788660d840179486a917198c9088456a9130ee420754878066138c0e64fff9ffe3daaa42c3cb09064f642c054838796507a7ffcfff02564282a40c3bf26dd51fe1a082e4a8fb046415281ed1f6551ee14f8232a8f313643f754778d261af2a3ac33f249d51ce312836524a151c601d88fea8df4904298546da4825152a35c1e105cd51a6a2c80530315519e1f0858ea8cb0efc2c950c986fe4322a31c1bf0b7148be1bc922ea4370f1490d5237a46e474aa30c1c1287d517e2b1858ea8bb185c99b545b8c2e164a3c5c47d0f161e72a2cc1870316038c054545788ca490aa2ac4db23a5514e00e803307d942062b19080a8a3173c2f28c6c96ef1a143408b76904700ec411544f811200ac219544d8ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc6fc4237822e2dac2639564822f228444e811709a613349b18236822f045c5d0843b17422e1423984b313762d8426a85170d7e030c5d1863f0f5214945bc83c524361e743c285e300de10f23d4cba10d7e4d0c5d1443b8f6a554a11bc1170a962d841c989bb170a145c11b8ba3287a1a0c259812911361d6c5cd840d171a0fe426e90991ff2140c09987a90f0a10ea44dc4d311422274aac9550846f1a342a586a6822f228444e8ba12aca494408b84cf2ab23bca08bc9bb0252152c5c2847307262d8428b81170b2a2e145b084d5081a0fe407690991bf204cc7fc41178d1a152c4dd812908e611b45c688a1113a49448b78b85113e226ca008b6109aa032c076806f249638346e98e01022e0a0423082370df5559e349863d0d7950f6450889d0bb217345ca8b9b26b7185c930d4c50eb51dce23a90a68d571e643d786ab171a120c29783bf078a0f2422f8b6b26b62e52355c53b09d20f145b5439387262e84aa9854d2ace1aac3b9833f169d0d7e35e829b287a01cc1af4773aac20e4eab388a1113a15341c986bd26c606cc5a786c1249a2e8a1c9c54d0a9e559c450889d0d764e24ab4865f169e185c5ca877306461b045d1934307262e6a3b9c6ab24c10e4e2a7819b114222741b286bb271255a432f8b4f0c362b2415290150ee60e4aab4c1b32ab1559e3468ba32aa21a345d181b3114222742a786b501921afc5d082b50cc155965d195638d7e2e82ab0c6c3174149863608ba28e3f136c08584eb0e3e4982aafd5592abb1af41cf955b873a45de14a9176aab30df4064555786fa1af414a92beaaab06cc1d055538d7e2e8aaa8c6c1169d553e05a8f4f1bbe04b47f2554d84ee09d41588248a8df51bc16144a3810e023425153a388724e8aaa5c6730cea0422aa4c0e10151551e2b383d50b1555160688004aa8704fc0958d688a43146429088f0aa8316b433e553f836208d2a81c3e92a0554f62709264aa7715a4a9753b3a1ba4ecc705551783c2545aa94c2cf211d0c26184867ca98708b412a534f8b9e302a93fc5cf18f1446ea6185110a3630126c9cf131b264d3c6aa410fa4fe043a866c3d509be13f2861c62f0c0d3a6e04695289cff39fc88d8eab04a2433273fce7f049a094c74d4e7f9cfe093c8615539817e031415f5537851e0912a37c28f052a181a4e6d46f139954d61478240aa6708b41a55531809e49b2a97c6170b1954b60e08246aa570b441724145872e4ce205ac0b5028a04bc6bb546f8c2e159470288daa2ab33d4a378d04a2134424700820922a954a61d78034aa4f11bc2b383af0b21548ea918f1f1aba04cc777411d81f20472a92c2b904ed548ea918d77027e3e82a91c12b025a366a8a5d0ff1be208248a55521857209c41d0951f853209221d8c617076154761dd846aaa374b7c18e513f9bbe44fc10490f2aa33131c75852dd853a07da8f1c0fb23c64b7437948db8aca185c46d860b03825422a0dd4e928363362a8bd50505c9545634b94f90cf9544e3ea85f0a18f0eb4a824dcb9b96369486390b6aa230c74a87c1030cf9543620e84371bb1542e2c6867905c5542630586330481541e1a082e2aa0b0b4c16a8034aa070f54a7d54f985b2540a977c05325dd372ea7c8dcaaa070b6c01a5501853e07daa7fd139232a0d1c82f54fd85d20b9c1678340a9f739e417382d3006953e610981ff1b61331e5098cc6a9ef37848a0820921e9372e87490c71b95068602f81a0a9e753cca7ac325066226faa79cb53065627928abd1570446087c1078daea9cf539c87482111b9553c647185cf11b153be0d780c9013e08d2a73c20b044236c2a6fc615268d0dde1bb80c8a977537ca5d851d0a1e2762a6fcc211806145c4eb4cc7a9ce30b2509ccc70a22331c28f89d8940f281c288851f142552ee4e985131809305e00b802700c2019c1f9845882cb0bd4286816503624b9c1bc83a127360a3c60b544f8d1a0cfc355416582ca513c17a4a19a9be144428f8a18a89f1434a2754b78a32283a663cc210a32275a503ca070a32331aa52d4bb2949435e86b94b70a3a144c63f54eb99d628ec2898d06a9cf30e428989e4a89f0b5ca27943506fe1bac14d8c1682cb45640b254e18dda12820b2d4dd02c9281628d852114092696a708aeb0a422692a70c5150a32267a582c6c11809268e4d185110a3e26924d1cb050a32268aa6fcccd0a322832a6ec69929795336a66851b0a2231eaa66cc6f0a2a3332a61cc030a2a3082a5ec2d128fd52eea5d8a190a1e27caa5dc51d0a2631eaa52cccd141a145c63750d799a2284428b8c7282cb0b4486b8165294a1a34a6e8025002e52ce0f182e6a94b52cc86b82f529825294a5bc9f70a1e2872a59c7b5296627943618a3aa96b2c3c58b8513135952ce17a90d70f6a5296a6085131a0e1b0c61c416582ca513ca6f4add95ba1ef2a50c7950975527e6028b430232274aa4acb4f13c2046461a54938a7a0f5c27f5487807621aa9f0c6bf27c151c633984f6982f305c29e94db29d90bd629e82d105ce0bd40d8818d00a2078c0e0939386f20d6a931c5c31a550bd617a926327254bd6266845aa4c7456416882e525ea4ca4339949324c65332a37c46519614e4e17a90d785a20b9c172944f0a7a1acc31192f509fe0f94247855921ae533297ac2d105ca1494a6652438076240a86bd49503c6) (ReplayFast.packedGroup 6 0x160e20893611e1106760b7817302ee160c2089361033a5584ab18f0708463c020cec19d270a05bc0b981771a9a55c62a595638a72558aab7c1cd2441558e8e584f8aac3152c0ce4f099a9a3c042128f089f13064c7c455538d66123c95e943f81e613529dec3ab095a10029acc03900e1160e0ce85830a964ca249cc6850d062d622c1c19b019e4e140bb817302de023c1c384f309c2472c6a68f070072053403886e10e524e7c96f930c833b05dc0b99385011e066c29c85590a46149427985830d6624e44fb890303394cd630d861915ee024c632419d82de066ca1f819c92734e140b98177033614e42ac871d2ade148c29285830d6605bc0478939108250fa49cc17302ee55bc9d489391df7355c9de8d5a927304cc99a841f1dd1160e29c86b3033614e42ac84f30a46143438e817702e605bc9c2808f26b224e40ce8167004650fa0cecefb033a1c740cd8f011e0a3534aa992df025200bc01881012ae20dec34a83050cfa4f7c7338ef70b0615d478182890b2a1fc29cec01b28b924e6411817702e605bc067808f03360e1ca1f8d4d2ade00e44f5807113da1a0c37084dd12721ca49ce543f82d2059c1bc9563005e0b7c1ad9571011250fcab055718062006c309861107dd55be7808f05083e35329acc17702e605bc0cd869f26b205a4784556d86460e7c1bd881b1032535c4de556b859a0d329acc32328853beeab5935927523beaab5c32302964d649d48d4caacb4c249cd55638c3e1884ab183ef0062059aab1c01b02cd558607a8377074138060a093589aa73804aa18d52aaa73b640998d4ca6b3066c78993591b250e8e188830507454e160cd8539009e4e1407685590a4649b2a70c08301023922a5accb102322dba087c0f9021d517601883eea87b04aca06c99b0d7e2662087c191025605dc020810f03511c0e0c8870302354f5609581351c394e160cd853924e94ade934855887f70fec81b5275809e49a403b844f0ab10c7e076831ea4bf03740d2525b838e0a5c0fa524ba72a458e02690c3818647d26d0c0eb05220b1a5c6c3b5081d2c0620d84b895ff18445c64adb8c3609c2438c29f03f521be31a85b290b7129c25d444b90de21c457f844b1606176c2f08afd26b62c02225c44b11222bfa225c44b16021784581833f0d862b6a225caff0d262bfc2258b030bb6179457e885b15cd215e266885688972bfc861844b15fa17743788ae68897158ca2e93c10c2e112c6d0926f26c216e2225c617278251742b1934308961104331926f0b712bfe57f85cf0ba22c0c3da8ae6a187430c3488b02a187173c57f8697294e2c0c84c86c115b5268e4d194b4a1330ce492e4e9b86721ce23c4c0551d351d963b2853088cf16842cd917481370eac256805f010a065437d92db0f124ab4373846725a2057404d4ff98c3218841604f91839607e20e4c1c9081e5224019830703f13bce254850124e9383625683ab07fd091621f9360839f091412081cf0c0915ce9d685730fcd380609f81331dc1362e7218d31042238d25c6c5650c0d2e16318865c96d718c430347838f321e0a59ec2f322c5226e2b5889a8a0713642814ac981aa068c95b807094af04b40958d9c93770b2c366494980ca018c0308d651f2204fc76e48a1859a0d9c17b489d8c360ae432e489b8c2a362a3d4c3dd1dbd1bb62368619281a1bb23a7c5af2a011bce0cb86f2823b04ac08e46ab8c1e430a24fc60127a9127630e894888a3033c22843f58c3e0fd221dc05b0e9d0e3e0c9838e8727016c9c242b7893e1ac424e411d83220472158c04d24b505fe15b82b10191045e1c9817f1746045c450889d0d821afc5a78ba106f248b208bc393022e2e340bf8ba3167a10ec5bc85390ab22e14286852316c21aac3d884dd0a62055c0ae818714ad1aae34188a1113a1fec36086bf169e2e84a1e86a30646535a21dcb8d170a05fc5d1955109b226ec0bf8ba30a3e0e4c21d84eb0216295c29e818d030e4994017801b05aa1afc1738ba113523a5c0f1443b82fe2e8c59e8393114222743cb92410a62055c0ae8a5708760e84915956288770e4c29e818902fe2e8c08b88a1113a1aecaac80e50d7e19845d0417f82fe51d45a7417f937610ec52b819f02fd10ee21d86ab0a4a2de408b83930f522e342948b61170a1364450889d0192226c5b5921b0f2e490444fd4ab0a61226e050889e82ff10ec355852516f2045c1c987a9171a2e1426c85290a1a26ec08584eb0f2e1e8492087210a5e05fc047889b113f538430c956091372de45b08b6b078a11dc049909115923b341f547a988761514355c11713760e4c450889d0ab214e429e853b171a2de452b8b6b170a032426e8513021613ac3cb87a124821c84298852f02ae057459e86ab169e067c853847702fd1aae1bc83a1056e48ba21dc68d022e26ec1c98b8d170a1ea435d82950d56156429e835f167a0e8421d8b4e8d571ea431e8b9b170a2e3426e81170a1a14a42928b6116f21aac3d2925e8f532e145c684dd01861a3408b89bb0726228444e92512ab20e0414e8b4f167a10ec2ac850d0a5214945b08b790d561e9492f8b9b0f0b16dc2da856d080d10ee29c853d16f2295c2898237833e1c7a08bc11716d6131c5d08ef3046e1a344dd811716d6130c5b08b850a2e1324450889d2ab21af42a580c90c7a2e6c206807b07f2)) (q (ReplayFast.packedGroup 6 0x2346db84ad010e34dc0448d81011636b402f80fd0d7636cc0af85011b76152c2a68db91b1e034c0b981ba82bf022c6d680891b0236cc1a38285032a03f40468db7095a021c69b805f017e01f42e184111c1a1de43be929f251a1db4951815f06de033c0b78387036a363a2e1c8f10b8624d2460cdad0bd636fa45bc05f01a64c82452d29f080122566fa8894800b05cc00248958eb6031405f80891bb2493c19f833b26720b1c452895f11ae225445b82ad06ce3732452c029024a175c47088a5107e23041b38d6d023224fa6eccdd912c537d66fa924f2527258c6ec85dd275a2412774c8e50d8625fa6e8c08b011237426fac0c500564a4c35d85b69bb3175c4bf4db58d2615ac77443619bb20d843498db50d7637d26f1c3471bc537f60fa85b89beb02246c4808b1b8a008401680191bc651241a388c49b6b022c6e2808d1bea37f42d985eb0ad625ea6b8c08d010e254c2328917098647e21b0c68f0d520cec34780c5011600ac04481f50b7219e46b88361007d35c6062802b03ea36d40448d89011637140148361024a0e146b88de3068e4bf26eccdd92856171492780c5005607dc6da81ed06762252a15c5c512c54f262328952a75b00b400c84cd1226116c6ef84569bb325d46ec89590bba175c47d92f512dd37660628029005607dc6da820f25be24ec41c8dd91ae2046435294a711310f9e30e83e6a71f18742c5449d8a7e0f8c9e4849ca70b1a4ca15435786ae09ca9aec08b011a00da0efc61f07d2077a13ac27501ca029a0ebc56903ae127291ac3cb1f9d48ce074931ea3b30e0c06450ef9b060052868c0f9023d409e3608c308f9f1b5c3e7501d8362061a80cc55d1ec748d42bd470798e21afc63940e188b2116c070849189221c1a79ac51f142919ae268866281c3039c070845a8a6f14cc23291d90cd614da299c4650a653c7e30a856b0c0d169634485a49e1b21c439a865c9e130cfc1bc8f0924a10d661ac91cb24493c26aad94429e0f18e43034f018b7a3bec185867c9df70a741194ef7863a544496f4e69839639a2774c6390b653ac600e935c9cd30a7418581f49ccb0b4c1714e518c3e077499b4e4d8c3e16326f3c6930c7216d22e4c1ed059a0bda2d1c5c90b4516ee6f385bb1b55379e6f382090406433a6f3d0bb042643ba6efc3f30a460fba6edc53d02cd363635882728097012caa44d8580a23ac2130c26105811b6626d855f079615ec23286d89ac3486426c92329aaf137498746ab8ad61aaa181cd57060605d480c4d5d8c3a164a6adc54109f9356631783c29aaf05dc1814d4d82ee05c47234d4b9a0228d42898ce48d430e34350814f13c926460df831111430a740fa411d8a020472433c29b04911fce34481ed11411eae29f84fe8f4b1494353472b8e5605d40b88e688e5739440bb901c8b07160c71145098a12385a380c01f00ed1bbe7148f0702e63c7a363ceff02e63c5a2c1cf1902e63c02284cef702e63c32181ce6502e239320dbc303036d13960bb8175204d12f62ae90468607173c2ed85e11a3906de0db8d250b96347a0dbc5c50bae34aa0d5c5dd1a49069e0678177275a1fcc0d5419d90ce03220a5c2091d2105061048fbe826b05040a58137026a377a0a5c1411ad6053c6bb4141829a052c0998fe4822300b41f7410f8d7e293204bc1cd048102569c2819b0a7206dc0888143012a15647849522812b06dc0888141019e4e140ce804109ca0e1c087850900fe152c38e84bd275204a496f93f9005e160c0c781a70e4a1cac373876f012e0254239824b0e360c0c6ee84771bb50c0e1758303060a1bbc3638de68ddf11dc6f286c7a68a0dc413c8289048236b22c1cd891b0a363402f84a906060c146c38d8103260a2436344bd8282033c047819b070e35d46b88d930952160c0c9818f1ada35841ca808901ea550c3808d7308ee4eb43778795097212f401d864b267e35ea380d1810e35160e02080cf034e1c94373809708e611dc38d8d728223033c0ce81b7008213941c381108a1313941c380cf036e01040ce813f022306ac3938701022106de0cd9385033a14e40db85590a4614942c187a5011e54fc037899103361564286898f1336179434187ab0fee1e8c284841f1ee526460cd85590e3a04cc4cd85e51ee6107c7b247ab8bca1a8c35f832d2ad91e9629c9385033a066c0db85590a4614942c1871d1df5160e0cd85590e3a1434047953f019e0e1c4c48a79150a160c6ad8d5709521e946a58191034e1cb43ca84bf0bc2357a3d2c71d1aae12a406793a91a9a063c0d3872d0f2a12e423984770e3635622c1c683019e00e4099814b0b06069c3938725253e1b9c04b8a7b09ba14143d287ab0f5e20048e186a308ee118423185cf08023d822c1c683031e52b453d41b7a70a023ca9f819d036e160c01c83871322152c78495631dde3b640a6818f159126460c881331591160e2a58f091aba55cc6a581371aae10fc4c441b7811e54fcab881b6845704cc77841b788224d840679385011e54fc0ce807f070e160c0c781a70e4e1c94391928d0dce4e3c6ab8039012e0254125847300b2063c29c854b1e1213e47b18ee92a3a053486880fd1ebe26441a1846308c21b2c3ba81b7045609e41208f34a71f4e149c755739aba352cab0c137275714044c7538f8a964eac9c74f098a72152c27c84e125bd) (q (ReplayFast.packedGroup 6 0x21dc4578e6088970cf448980191ba202fc046808b08962054424885310ba2114232822d1e6e41c409f91f51b8d112e6e8833d010e022473084a30a16112c4938911117a21f4085809302ba3842225cdd110221194225416382c61bba285c021011620c4414846510764d7428544a3811a021c0448715094640840bb8e548a67148c4ab450b906a1aac2e088388947023404380890e2a3c0a24bc53f07c6128a21fc5390a4625b21fdc52326510cf605f833d202e06d21b5c33d00420da636086bf11c10cf684c82319ba22182117c465293214ba0afc6192809056e142843a80d308441108f28804301a40168021080e1bc4207402180d2056c010815f110a3744489891701161aac4bd88c5045a254c23280af0c2e250c6ab94c712c5057e010815b00d2186c057c02d0c6a196c26684068043056c2ca806907ee0234045808912fe008477483871f564b9c46288650462221419e897b27220dec057815f0c4a16bc4a98943122e08bc0ae8d5709ba40fc82790370a661ec43b586650f4e142a19ec615117508c60108ee902b601a4973886501163eac462808d005a02249c886250c72254c203894312f6057426e822d207e14c429b8d710f66245c30e87db2946258a057c069011a021c29d8621015e47e421f815e833b18848ef402182b6008431c8158804301a40628021017e00b4014897b080e250c0928ee925ce21944a9823106ca511c0ce8015045e0cf2118d2e710ca1374454823106f2231400a815d2ad62014117cd7108ca08ba19ec8a9011a0224462803f02ba0fec7c54231818a008405f8089288e0674462803f02ba41141079032845f188448b415f8bc624120adc069005a103a0acc08d0116435208ac6750cf216ca04dd4c3045a544c3a24091884a125a034c091013601a207ec90b1de9034e72e901102ea3c2a04dc691004202fc062819d013608449268dd101a615147bf40d3817e06d40438089113203141c29377109a2124423881506ce3edc0968f2a81370cf404d803f112221d2066c2110442086c85a406980d24b9c069897b0122084402c80c5004202fc046808700fa022c04488e5022a06744548dd1118a4ddc1c2836721c640cc74490f91f6e43dc118822f019a00e40ca80fd095a223a08ac8e500d2034c4bd80910442084402c80c5017e0234043807d011600ac0448115284223140ac82bf110a08b486f9119222e3a4c88a81f7084a12b41d580cd06d60da42ca92a082b303140ac411580d2024410882210446034c4bd80c502be231408a8159817e3664043808b04e6187c30d8dd8822b031405f808b057e221411690df0602444a034c0691129026e1bc944680d32194069897b0122088c10d8221042201a4062808b0056026c0fb81f5022a158c0ac815b110a08b474d833924f6444a0adc02d0032187c359858b0a7614e41f691e90a8a116a0acc609018a02fc0458089057e2214116932b2071045604880692525034e045935d12c617142eb89750d5625fa04dc86501a6045404d8087011602248188e8302ea3c9a08ac08d010e0224746872f206d034e04380891d1640d40ba8f2c813708b44428091010e1094482809b1d0a39d41348d7081370eac2568231045a08bc02c807d00520224066803901364f243fa80990dd24ad43659359022a4b7c7c0409b82b2056c9444091817e00648fa80d30122026c3ef85790d2225d42e8890526ba25ec01580c503ee02342e193c50416245c9e48db68af3026c04886910af122be45a822d1295204611688b508ca22ba3efc0910d22034c05f80c50122026c3ef88110c120afa44cd2e50a1205c4439c1751cbd204604d897501a64d744bd802b018a07dc04880bf0032022c04493f91b062314442822d23ea20423efc0c5017e0b1c19e85788137024406980c5017e487c04d87df0c120b0a3efc0d3012218d490f4583895a0eac45b409b8c6a39dc9ae808b02be1824348897b12fe231444282a7045a3702048c0d3013602442c187de902337142ce8dac8fbf031405f82bf1ba221d22c1c60901a515e6439897e82c3394c2c14091812205846e885788b87373c2ce8dae8af3031443a838482c3034c04dc0c5005607d434992c68123034c9ae808d010e01f404580890af239dc2e18811115225ec472944726ee23143ef83671b0e370c69e8de51b9a35b4117822d0462034425683ab032a03f404d86f725121194948809102c122566e888c48b87034c062802b0d1a170c2b18dfc8b874934928935d018a170a3efc08b011237146f18d888b8718fc30b854b0cc515e6043808b288e005430f82728977031400a838486c319d49bd42839c2a15e471040d39cee034a0afc08b01120dfca1040d381a622540af86912855057e34a895912ea1774a0088fa821b368c6cf40d3912a0d84062802b03fa023404580d3021a36b46db88c11b7e12b41d58599050e18b44ac89690fbe4bac94f896f0baa1002086c08d0052022c2ce89591132043409285dd107204646b38d731af60a0c25683ab0bd618b4a09906a821b167449d40d382be16744ac893b0b3a22640468087005204942ee8839023234c46b984ad0756100494f87930bae082c4b78d69217a04346ba80d308ee12ea0afc0c5005607f4014815f113224ec0928d65023220e20afc0c5005607f40af93771ac9057e062802b03fa) (ReplayFast.packedGroup 6 0x12a43f188ab0b2a0aba01ec0d9000f35b403840038332016c06c8001000e000c01e811b1c2a1c3494d92670f0216543f18e230b5e38b4457c4ab051a4a8a452c5a1080113067108e23075212a402f808d082203642608e2d115e384c580806101d6233498093090526385c70c8e1f0b42064c45288aa960312cc22b48af896601d42a68454898312cc14a8309919a115a0a7c7811c42104406c84c11c46017c25484bf07523bcc58086410c96100470784731c5a16542fe918b0d76386470f808303260e3445787230352053c96f81291c3a0b6c08183088983104406c8e2b0ca21304239920e9b0303642598e25108e129c25c43ff852a21e4466439387260ffa6bdc0ed00f534ee69d85589aeb09e414088cd1c3535ce35d8e1e9ae31ccc8264d6d886e38aa6b4c1371c51359e3ca84b881b3036406e8d369aa308447154d3d839a092269dc6b10cc5035e06d80d71a6f384c03a8d2e9a671c343c084028437086c70a4cb38a7213f24bac2211a5d25be12e82c292db0bac0fa4969a3ea34ba111c301044638724b1c27f1c3603cc980495f81ba048425f87950e19252e075829112952566943846e929738ac0108065019124d6032830f0cfa0ecc08191c709c508663228e2a80f30eac200407580f2388c49d8e2b0042018498d8e15042a01d470d8e2705221b1203cc93b1c5603a403c931b00f6385422482151c364a2c1cd83070d4e53f203cc079127624d4715802101d2018470e8219043e385470d804d24ce49bc98f85b106361014a7c4079927638ac03c931b060a385410c8e1c928b4c0470d4409888e1c04204493b9c2e38ac102c86f040a386a49ad1f7053a0184074801901911c262ca82971c320a4470d829f1c5a016c13c91af0f7218ac3238e2a801f0a5c70c80830522386c14f8e2d00b609e406f84ab0c962512005c19900b60bcc00592a325624ae400781ee80170024005933a837b09e414882931c2e387c0de82f303de1c2491c49278c964bc2488c1910326383c1888e1e921738ac06180bf043634bc466877e8437086c71548f18202543a46bc2eb062248e470748d381d6386c715820b043e085470b8e1d252a3852466c06101d60322460c2eb06020c4470793d5251d22f611a93ce9177190416048b78a9638a245ac34302de05aa457c19304fe1dd2455c083050a4a8a43bc4a9094e12ac7118e251c5a02345c6917710ee386a44cc2231c5522561d990a491230c0470e488f81be104c3c988310ca238aa2cec59d1c5521f62558e2c8fa738543bfc2151c350a0e0758e1b042a38aa03ac21b042a34bc70d807500c200848bb4075911e38a403a8e21075221f4716809d0b3241ac3228e1b0efe48443e98e150506179c10c86991c3a0e6ca7e488f81d20fdc259850d111e114c03d488f809e47da43ec41f0836104c6978e2900ea388243cc0211c5521de2d78e1710df082c715475182065452157d2851c310276254805f083a088410f820b042a34bc70e8e171c2a4c6c94a8e131c3e064c04e906b001a209a04ec75110de085470a82211a5e087c70e931b1c26082c70b92951c3e064c32580df05020abc12584a900be1dfc94f87b92546027404185e91d863862437c221043e082c10a8d2f1c3a385c70a931b252a384c1c68e1e8ea3107432580df09524d9c3a848618d7638b242ece2b040b08149088e14813f027c0c643198d2a0dfc35e86310631216e42d8df1083e468a42dc4130832381a42cc9fd151232cc6518c19046e2f1a181c3031cf9214e4298d9b210604e47d04853a6a204ec0a88f96829b04ec0a3814d1db5035606a92b2909b2134128824d1c712136719824f1f5121267e58f5c908f211c7b484791c4d211e23d84751c49211674982851d4120ee1d4906a90731d3c2d78033081d20d68918d1e824306442808120897f12a420d84be8f23007c205415b8106056a3c3c05507e511a623a88310bd61e443c38468906311d442d4829981220463608c90900b1dec1c9801107fd1f7e3ef90d321ea080c6f047df8fbe08441028da48fbf42dc10d8db08e2b1c5485d82231b3d1c5610b82191b79052e0a587151a76082c69b471584220884742414b9d5a052c6a445c3a2ae539ca7b45bb80d21dac2e191670b76082438a45bb8b763a422e1c5c3042208847d986291d09170e2e1820b1aca18a469b45c39aa6170c69d817713291dae833931d1b391d1618f80cc8be7136c2f9852e80d34c140348d5f04123cc238acead0c523f622ddc6291f810436082816a80d301a41058d50819b16ec38a80cd021914763a2876b1526147453c476b8a2e144c53b474593122634287898e8e5f051c69947158b76085410d82051b5d04be7898d931c02353c0978d628ae711cc2b946ef883e104c6f946e9885246c2365c0eb00f5199670283ea8af3183c92686310a96196a29bc561262102be30b85630c6a1a4c05785b2892f15047bf444b8cee19cc437436b89b21444275402180420daa19ec61d092d08c626d810b09d50086010833d010e08d2010c0211226112c6e890bd0d8215e429b82310cca2132118c019005608c40f18e9a8ccb237446988cd094622aa2bcc0211b06176c46b45378042176c43c44a3845a128a225c44b0a17185c7a544a3811a021c045808901263a64724846502ba22f2225d35d067a3744304844b10b2)))) (q (q (ReplayFast.packedGroup 6 0x4e0dc80131c5a02ec70b80ff1c1e065404080071c4602cc07b802300520a5414580c9119a03bc0798d2f1c26389c09984a9029e10ea0dcc0ff1c1e02ec70b81b905e606f20dcce1b037206f670f801310c106e60dc80d70176385c07f8e0f032a02040038e2300b602cc0de86f90fda1dbc2808e290a9a0dc41c68e12837b001c7118023005212a40648e2701da0c4a0dcc0d7002638b405d8e1701fe383c0038e2300620a8414d8e1f1c320bcc1d584ad1c4a18ec23840138176385c1c481b9000e388c05d8e170b4203fc707828f0526386470f81bd05e614040098e2903df03642a58e2683730a2c05d8e17071203fc70780bb1c2e004c1788e1d05e6387c0038e2309620654059808100b61bec3c086f90f72168401883950c5618b432085e923da34bc9e58e2708e24bcc7124013800e388c25880ff1c1e0654059808100b61bec3c086f90e6602ec70b85a101ee10ec0f7886f002606e470d84011c2a104403791ef1a5d02ee01780bb0dba035c4198e1a8dbb02ec36e802f0dbe0a5c14e82911c32387c70d876d07551b7e05d80b68dbb001c7118023005212c42548e2d1c4e0a7c98b80c901da0ffe01e8d2e8177001c711802f01760a7414583ff1c3607d417583010dba12c443046dd9c3a03fc7078195010202cc07b843b043a4f5469b43ff805e4b0c04080ff1c1e065405980bb053a0a2c02d80071c460ffc71384a90dee480c46b88c10a02384c223c54d1c510ffe0ab800701fe008c01480f323f60ffa05dc0bb1c550eae0038e2301fe383c040819501ee02cc95885011c52016c1a3838f06e7153470940bb9c3e055c0038e2301fe008c01483ff053e0dcc25480bb01910dce07f800702ae0ffc14f828b0b2a383c0ca80811c46016c059802300521be437d876f0f0225b406480bb083a10041d58e250de60dcc70c83430c024eba1ffd54b022a16cc33b8108801f04140838218800f001c70b800f06dd001e0078d2f000e0bac01792c30079003e36f8595000e0bac07f8e0f005e01d470981910dba387c1798e1707fe07d4223800f1c4d1b76011802911a638ac0648293053a386c222c20b1c2d0ffe00d926c855f4c0470b414f85e635ca05cc0ff1c1e008c014916f01e6387c98082f31c2d01ae6a88e16800f00c4203806b1a5e02e470b803d005e001c14882ae81730dbc035c06b0e1a1e542088075088e110c2248e131c4e38847148d81029e386c00383ff10f901ae07f8e0f088a387c03580b90322001c7098e1b00ea34bc4ba829d0db901ae2228e1f01fe383c07b80230052046c0358d2f0266384c71593890dc1111607f8e0f01ee008c0cc811b00d634bc8838133088a384c7138e2b10ee001c370c2211c3501ae03a84491ad2384a003c0ff1c1e016c05980f70062001c14a829105260a3c7168e171c3e38640cc80831ada4a8c06c8e27080e1114715859b209a1ccc223870b1a5e441c035400781fe383c05980f7004600a406487e5119a032c0778e271a5e384c0998191023610ec90180010dc2001a36ec0290046032407f8e0f005e06440ca8e131c221b74082821903ed0abe1578e2d0b5e07da4b6c02f12d935b695c934d209925a6958876d85d607e2008c0111a5d0986104896881ff098407f8e2d053e385c14a838990de386a07fc26101fe386c1488e1710ba0dbe6a88d2e81ff040c080803110de385c07f8e230432103a07fc0ff1c2209844378e17053a387c14b8e19068e35b406b80810166361c697805909621bdc3b68d891c3a0e241b74d89860a04a26c3c26101864db26b6c26101fe38440118029031e065c7098e1f00ea4e2414e8d2f1c3625d61048e168b5716ac70b46db890e1aca130c2610b63385c01485ab9c560dd610582111c3623346974313841234ba16ec35d0491098607f8e110102040c08080b31ada0bac18a8311060a19f470f8e1d032e0984711805f016e1f8c2b58e2d0db64ebc2588e1905161be43b79345070e0e241c58e1b1cb2384a145c0230052032c06442619ada040408183150cfa00bc2d581f6843316ac2d8867c8177389c07980ed12ea386a059c0b31c5a0b7431c828b04f202de01781f681670b741458279005e189414682870502387c70c8e1b016607d40fb83c30c1e18541308375048102ce1458279005e07d416e82871c32180c1468e1f0c4a02cc1458279005e0c4c2d981f681670a2c6c48e2d051a387c13c828b005e07d401482790502386c3f28e271b0e389401193891aea0a2c05d80b7016603dc01882eb06220c04707812f080e046c208920f0e1a086423994a09b0f0b741458279005e117c6c78e1f1b0e362471682871c32488430a83c303ed36260188d889b1f0a2c018828d1c5a36262d7840e9b0f361c14583012a55361e14582791adb00bc0fa42dd851609e401781f505160b7471682871c324ebc146837f1c3d242e09192051c191b6e16d80ff06220d7216ec28b04f2008c014802f01920b741248e1904f60a1470d8e1f119a34bc4858e2b1c2a088c93742dd805209e4011828b0062006c01782dd0db62c060fb87e38b52550236dc0310052008c00d82dd020e1aec1ae428b9c2e0a2470f828b10c10abe25584b1095e389c7118e25011a1f9201ece1b0023088471540038332016c06c8133000600f436d92b50eee4a5c08d8009002222bc71688391c46) (ReplayFast.packedGroup 6 0x2c716403d837e01d469783011c3a087405b8e1a800301d4697800101ae385c008c0b1001301d469792710435000e16882e6800301d4697806b0006386c000800780ea34bc937821a8007000403a8d2f042608240018e15037e385a001c077018601d4697820903ea385a000ce1f00ee030403a8d2f000e035c70b80030106021470c8e25038e000471087891c2a002471380f30021002600380831c32071c0428e2500ee03043c48e1500ea34bc00480118426386a004c07700ea34bc07781231c250006001800900020bac05c8e0f033201dc06580751a5e004470d80f301de389c709842b026649f4038400385d602e4707819900ee032c03a8d2f00b21dd4951872325360354001803c81ab02e4707819900ee032c03a8d2f00b2001c71382fd01e6384c70d8809071a0e3c70888b501a903660df8894800701dc03a8d2f0172383c17580ef0006384a06bc07506dd01de03b801180ea004203bce1b00ee38aa05dc4d5017647ca04ec28f12dd01de01080751a5e0844157407580ea06f470d4075813a01d403b8e2c813b02742ca81c91c4601d47168e2b0042018400380c301d603b470d8e270952107406b8e170b5a085410f8e151c3a01349ca81bf05fe00d43f18895074e0eec71084011c4a4a7c44740d79c56030c0108374813b38ac04e82051c2d027603a8e2d053e54048c7801d1c2a0a0c8fa40779c56008403080c9053e111203ace2b0042018400380750b2a166c2cc8e171c464a1470c809d1c4e0364255864501ae385402681bf231e00d406183a7075a0ed403b8e211c4a104423440d7850638ac03a859b1c2e0084980877e80ef1e4403b409d81da102203ac93b03d20d440e48e23096238ac04e8e2724d2388420b83a908021e04076805f004201d470992851c320a1c0f789110df6035c4a241ef9c561cd49c387d283d3072471184b11c56027471392691c42105c1d48401253e017c312802100ea384c03080070b6e07a402681bf006a15b42d98d410d2e383c937925b24e2064470d8e191c3e035c45541e98c4a07242db8e2b013a389c076802126021f4a04ec1c91c4638ac04e8e1b0d9607a471481c91c4638ac04e8e1b083a191406c844f1c42068494f8793098207ba0f4c21706a207247118e2b083a191406c84b100be008403a84bf0f261e5494f84030a02383c0f48d750df5085e0e48e231c56027470d80eb0c4a008498085b683df20c471241c99c5600840308007037a386c1058215043e385c70a8e1d009a06fc01a83b705c208640e441bd9c560084075930110ba385a006c4a9032204dc20d8501037a003440241bd826e106c0de41e99c26063c45e8e10837b064428083928373013493641a18952104c997414f881e00b471586e126021cd49338e1501de384c0798e270247041410b8e1c820b0bac18283011c1e000c70f40ff8aca164205dc53b09a902e600392de816f0a4405881f48167226470e40b1844638aa040c61504ed002e69780810016386c32b80651c2e031c06082031c2a0b0c13491e8810321e41ff8013852a4c5a005c06512e9001e01480230062001c711800b096212b42548e2d1c4a389c23594db09860a7c14a8e171c3635ec189400b829e004c05b8e17000e388c07f8e0f016602c405d8e2d0b42002c0408e1e8163004c05b8e17000e388c07f8e0f01ee02c406c80d71c4e386c05c8295051e048c7168e190e1616846b840bb802602dc70b80ff1c1e02cc07b82a10536387c70c819905e64c4a009c0071c4603fc70785011c5207bc0038e2301fe383c2808e29034202dc70b81b91c3e004c040c2930711004e0098081020a38b2009c0ff1c1e02dc70b80bb05e2387417581b91c3e001c71180131c22016c05986fb25b61dc4956859d03d221bc70d86bb072a38b47e983851c320d0c968862b049622ea0dcc0ff1c1e02dc70b82f3017702ec0a7c0b70b6104160038e23016e385c2d086250062020c04283511c323894238860327ad02ee05d8e1b018602dc70b801b04c102ee05b8e17000e388c07f8e0f00b602cc14a828f1c5a38642d0808324f2413205bc0b701760a4470d80d701fe383c14e8e1f03321c2205dc0b7052e386404180b30522386c06b80ff1c1e016c14e8e1f03321dd439186f90ede03dc01780bb1c260e344b48199035204641b840bb81fe383c0038e230176140422340bb816e0a4470d80d701fe383c14e8e1f03320a5c70c8083016603dc0178968816f004c7088107020a03fc70780b301ee00bc145814f016e38b43f1808103fa0bac95881991ae502de0a780bb000e388c07f8e0f01ee00bc0dc8d2f083e02dc2ca84030efa480c0fa82eb22a6047c70f81391121053e05d80071c4603fc70785011c52053c0de8e2d037234bc0998372837b004c7088107020a00bc580414f81760a2c0098e11020e041407f8e0f016603dc017814f1a5e01d47098191037238b43f1808103fa0bac21d41b9800e388c715894b013a386a0a7c0071c4603fc70785011c5202ec14580b301ee00bc0a786f5034306441b9414f800e388c20f8031010a0004712807108d61b8c2398d6681770a2c0038e2301fe383c01180291c4e1b1470980c9032203b469781330176140445b40bb800e388c07f8e0f016603dc3bd81a1010a106471291e51c4102060188083010a3864712860108e1)) (q (ReplayFast.packedGroup 6 0x46fa08ed2690822110c8d9844f237a14047b9811d0e1a1e0470691b9009a0bac90891f50e62030c768918f0c521a5c12588b5250e3b0a4b4c40300f214048dd4967a2a24574006915e8dcb259c221844f12d21a5c2d9856d0ad619dc934804d059e4c8c125841105d6018498d925d242247d43989295060a02fc1399053275e03dc1a184710dca423484d90ad1f46428c0cc896f8a02242a372c6e5200e3fec7f88fd91c8612ac02f807f071d1b964b686291daa3b4476286e5001925b67ac8f771ee63d947a3827f001925a6026932304960bac7bd931b24ba42c439883051dae18a48074967a43e110c76f4305860a492a4b1c5610c4e08ba491c9230d1a25668e5867c9297134c32f494586021baa49dc3f902c1249e49381950322066480d4927924e063c0cb8f98924f3e247be49118a2252da46bd25b250a1a5c4ac435586aa0432469c5c1283d231e8d4912b0bd6467a233d17f08ce43d2460c8551a0d22ee45d88bd137e14444db48bd8a26147c5c448bb936a2dc428c8b7c916f12ac49348b5a26e3b44127915c81a30104068824f089b03ec0ba844c8dfb03e437e928e9157020c13d92a289430dec19c955c893714ec26386630942039424d4205854a074c102489f87964fc40a7480b8cea19e42da449b8942202c24d489989ba22460ae8468911f0e0cab345bd874e16f243ec15d109921ee4268879a58215da43bc6390785044600c8110852307dc942829104dd21be2ed85e5181121860ae84db0ecb1d94ab5485d80ce116ca7244238bc229c209ac135053a108a42dc477094e1fd2429c109203d21361b3956a90773c8452b8fa290670e3475d86291fd90c7610c831c90634e7427e480985120a1487048058cea19ec69e4101820204923f9c63921e11b4e26e86d28b4b15ac2d247ed81e24cfa006c0dd0019048609b81208ddf107437747e59ba23c222bbc3250fe505962bb816485eb15dc17a47df8a46524a37dc6fb0eb51f4e0cb954484bf097ca2547cf84c649623dcc04d26451e4e29f94d28f2315ac6f3477f85722b6a3bec60f16d51dc630d95248edb18449b247638c1e356239ac07f29c1124607384908e67144c463435f87020d7a158c06105611c8e30d95208e2b183ca84438f81b60e3a384c19723c51bee99994c48a8f151c86b46f9866653d2293c3dd0a4d06061d683b709f9038e07181808deb14ec2ac443580b6066437c442f80a60ebc24583ee884719cc9b94105820a216c211841b082a37ba082c105086a10bc2138df6886b465c21a8dea820b04148cc46e3853a07ea2d8c55d0b8214442d846e187261d6a36fc4d70cee520427445c98d121722335c6170cd51b7631a93908b6316c490c46d188ba4aa422d46c585961faa32ac2cd24a918ce29e8f6f10f518ae34a943705ae0dfc9e846038a7a48ea2e6c4db113d171e28c8c128b634b243ce45ab879613640858d6e820b04148d845a58c720f0c306861523b515be2b5856f04911676266852a8b370774a7e459987b24dba2a3c5470a2a28122a3c5470a32147c633454793d214444f544c192ce198a129c253109a38da25fc1ed02320bea257c5cb293911f614e81fc88e70cec39c446988ca53642f7444782ba55aa222c61323bd03fe30880fe841f0b343f54201841e0802204d4b118e20f1c653440193a61b0c4fa43ff8caa1aca16dc14324bd0b6633c82db05b235fc9b743d78aba1a1c33743b987b235721dac067218d0eae6f784771bd90ea64498ff284a7023c4268fa704a63f121d3c3b9080d0e4e14e8384871300bc019945307ce0fc21bac4a903750dce07180aa86e311c415b436f8c624e421a8c05103150c4e116944c85fb0f2c9ec42af8b921f3c2d242958be21d8c1a5428b8c2a1aca141c2cf2a5250b213ec47f03ba02d2130c1dd29f5096e84f84791cdd09361dc840a8447077435895031c060b9a10fc6a905c219f210dd5050cf9083e3ef820f0e29002600492e9043617642e68d1c84374ba410d8d2484031f7c38a820d040236aa10dc57725d2498a10bc83b09621b4210ac02f0036078a102c25b0af907be30c91d483d3078400141c98c621af20e3c61b0572198a0dec6330191054698c858e829f0f2c2bd41498ac6519a0a3c1470d061a1433f86bd16fe0dec3608c2e828f051c31a80a2828f1a0c3408cee802300447568e81049a3a7209ec4c3094904eeaa7805902763b8c0a38d6a827704ec0988d54826b19cc33d831a82470ae41ce410590b610ac6fc40d78c36188426a40d588ca11f46ab40b9826a214a05bc3d70f5502d630f8590816714449f740b1877e151a04dc22d227101de30a823d0c1501d60ed82e680e3067c154907720fe17ac837406b8c4e158404d4059816a04f40a88148807b039402880a923be4b12008c011223a0944867401184a6093c862400b852249bc84c82be8013171c89e91031939001e2459206800301dc06180bf0b560024709800100ee02fc03a8d2f0016387c13f89631c36389c00381050165002e03a80111a5d0026000807700ea34bc0778e1b04fa09fc70b8e1f0012084c01e8e14800301dc0608001001621dc17e400b800201d4035807701ea002c71280591c46133c9a0400b80ea12bc005406b800201dc06180bf01e6389c2d580591c4601d469784ab1c5a16bc0a7405980ea12a42588e270017) (q (ReplayFast.packedGroup 6 0x46c83a8f19212a09fc020885a823701fc02d838f0c523cfa07dd28708e103e602691f50186463c005800524961a5c16783b303320bac39892112636113c22184ab0952037c03e88d7213a3b1c2b98f6681bf129c2548f5f1d8246ac84a817705b64b3c3f34005a49601348fa80c3231e1a5c003802100c20b3c06c819901961cc4908931b089e110c06e87e3020e002c03e80df0952129c82b8ec1229a44b4002909481bf492c02691f50186463c34b80070042018416780d90886113c908873101ba1f8c083807d001603dc175931b0822037c3988735009a47d40cc805b0196484441380f9050a10d43ba876f0f1e1bcc25c904108ee392a07cd06f02563cca06fc061009a110c227800700424844925873123ea030c8c7836501ba0bac0cc811b0e0a1b9c065811f0d2e1f8c06c810700161cd421d827f108a40e488c811d1e65037634b8115243e16cc06c93230cee363427c82730c4224ca067c92700be12a406e80cf253e4ef47c58eeb1fd61c247e440cf8e4e497c06740dd823602343868781277a44cc8c6905b0e123daa067cf951f26037c455408d84f2046a006c05b00be3f42005c00b000e113c2219269009a4c6c908924b23ea1cc417580cb030a023406d800d01ba249c07c87e70256395c94d87270346263c0679191071a456a067c0cf0a020e348a740f9a046429c84b8e6f02ea04c49d540dd8822110c227800700160234026926926364844398802101b6003407c91f50196492c34b82eb00c20c2c06c81090cee16cc03e80dd2046429c84b909f032a25ba06ec1910fce04ac94d87271cae0692006cf8d200a3f547208f9f031e050c006838d07223fb494a8fe281b7492c182925c811b4c6c3988185249648449348f051ee23c747a1800102e602347768991060a0e8c7aa8f4d0d5a1a82046cf612ac23dc2005c44f088649a4208800b011a3bb47b88f610a02036c2ca931b2422492c78e82eb02421c343c08e0d08063da4258807d1ee9036e0df804d02b5033e7f68501230d0236046800b000e0084227844324d20134030931b2422492c8fa87311f3e429c84b8e6f20f20bac167925d0186032c02d81310a0201fc94a8307231e434484480d92536066413f810725461f8c25890aa811b02343dc81bf00c2001c0108d7f020e0f3c2c3804d249647d40619515231d023600580070042110c934804d00c2092c925921101b647d439880c3231e1a5c04685a9059e033a046c2eb0496198490f808d0c8e3abc314900881b70bac93487311faa18a475440cf8cfa041c06c408d85d6092c84c873124ba1a4494a883300f3311c2ed8c548017110c0df8078800f110c93481bf000e002c8038079860a497417281f5270e0a7c08a400d82e203ec06780412505002e003844f009a06fc0309211001a540414f85ad272a002c991824b0106098c167931b23ea022c92e88950fc6032c18281071de2402c7c78e431f4601040a1844c8017003414f9395037e54042d485950b5a484404684110886113c003800b0952013403083d901ba022c06d89351de240047ec8f8f00f2037c3bc86e7023a390c131804a823b01040ba90da81bb037402680bf23e903761e7800d053e4e540df95010b52484404684110886113c003800b009a01846bf87512a0216a42ca84a900be10448008fd91f9a036c042807901be09ec7c7929f2546065c35d8ff0801b01340df800d2495023602683af00fa037492d9387011a4c8c78f846f09161224139408d875e023206ec1bf009a0036006815a811b0f6457f846e80fb0ebc0268061037e02342219501053e16b49ca94f90e36526c1ec928701064c8a005d269009a01848d991b51eca3fec8fb8991060a426c8c4917501ba050c0c9838b03521c9439687290dce1e5403e80eb0016099c12584511d8901f684d80dd049e0c541878193037e0e8c8a8827f023a46dca8087e302061e2406c91ad00fa203425386f6849f06fc93781f522a20a7c8db811d89564c0a003d24b000e49a408e931b215104760df804d023a056e86181f6823f06640ad411d800e113c20880610b2a07cc12784a9023e1c343c0811d0806140485680e92539047e1758007089e4c6c79090ad01f204c4280811e849f001c221931b2135036e1e780891afe041ca8a4007889e110c9348411009a01840c880db000e0bac12792850b2a00342d4856d0fce1c3494d87810e4e18048da82db02de05dc7628263254918062ca808b023a0ebc3008ed32a2915b67bb8f650952048413cc5011a65093e9089163231e10449348443089e036c003800d0d2e1654175804d037e018413c87b907b20b3c8fa80bf112a03dc38d86bb01ba06444b6812b0fce48141274279882249a4221844f01b6001c8b1918f001a3944041424f823a44bc8c491ad094e056a08ec4a912d1020e8c78697009a06fc03082cf23ea1cc405f827307661f8c31091c707e5003634b844f0886013490f86e50b664c8c35886210cee15b427c83f2800f03740c8805b037e496c93781f524e24e1c0618279053e16544b3800d236a44e48ca91c10952020c1c6864b115e1b3c94f824b049e25a40038ed4801b03740c8805b001a44bc8c491b701060e342559273273d036e0c8844f088649a40df8f73237a46cc09580f90a02047492d926f03ea44dc8ae8279053e020c06d877b0962) (ReplayFast.packedGroup 6 0x1af202dcd2119f234346ab8cb8809334846868cdd28aa32e2006c465282d001e3f1823523950016925804d0d2e036c002804905c201fc33e84d723ea02fc98d873106760374259845303e6016c11a850d000e00344f28c2d17623104539804584620574588400d809a1a5c06d800500920b8403f867d00c247d405f805f26361cc419d80dd0966114c0f9805b046a143406582eb000e00343dc93c10d8628ec6758bff1a3608dc55f400f854a0ab4597400d81b64a5400681132636249c002921101ba12cc2ca84110496011406f951d001d01fe06d931b001a044c398804d23ea02fc11a82e100c205a403e405b81b606fc002921105c2013403091c701f219f42b780f68093112408e40458c420014908924b0e6209cc34b82b7250e4eba007c0490002003c02d8f3d1e82011404c405b80fe0e3413f8f191e42160c78d400f830a12cc7338f59001e3cec3288a8e809306140898927026e01247338ebf1d423adc3288eb9151d012602d813d010a129c0248e63104e39ca024c38d02563a8c725804902e21bf209ece6d071a3a9a09bc05b008218a404c8137210d0266253847709724b2c04c4137a0ee42540c1827f25f1001e36080052636046c08e850d0e6208d400387b927a61db49e086bf024f278c6158c51187e3074538810b08ca17ca003c11d0892484406d80050e62046c19181d103ba001c06f850d0d3236d409081270ba601e2093c11f183630a4a428c3c82431afc623411f9e1e1f0c3ff93b8823b037425980db037e00141709295009a114c3a784050432436408f86b10a7a14ec76f865b024e4c8c6d0811c823f0374259931b0ab10476139813d052e0b7423583c28237148c07dc53909fd03e68e384fc81ef00143588d8d1dbe1ee206ec005009a484406e93c12646037e30d931481bb01348fa80ed019602fc06d81bf000a492c19d86970e62484417092952636003403080dd08924264089805b046a037c3f191cb2672249c07b90911e3a39bc844909720f2408c02481750fa609fc839849f23b6096c84f824b095a1fd207bc0f71cae50f207bcf431ee63d547828001071a05cc2118a7281bf1a5c175805b082216cc90f901f264603dc12580f90322037c7a18f731eba3d547b08f75000209fc03f821681f3016c85490911cde42ac844909720f201fc1408199042d037e09586290e063aec1c68ea881bb114c3a786bc80bf017c93240db837e013403082e5059e07d4062829f022a1014a8240d989ba308a068c6bf1799033e0678b9906662d2a067c32d064a3122046cba518aa0d9c5ff4083810629441968a7281070c941998a5a801f00047aa847b1ea1003606d924b009a47d4061918f0d2e529c02691f50186463c07680bf000a06fc0308083001e114c2918731009a47d40309211249602fc061918f001a0bfc041808d037e003c34b80d101f6033c9e993230c4209ca068c3bb2a51033e01a846f020e15ac33e408d8106492c0068339252a01348fa80c3231e03b439892112636001400582b70d2e08d4046939b01a2033c35f8c1f14062a44156819f1f29034633093150c360d62067ca01194e3074547810b033e3b6a046c23502d1003e202800f0069020e002804d23ea03b4061918f010616bc05f81bf00c2492c00682ff0fc6471c398931b252a0ce434b81851b6a1d6ca4d82b7001602340678ca9102e2a42067c6c10d7e3072046ca010d7e280a041c04d23ea030c8c7924b001a4a5434b86bc80fb19dc429405f8062041c10d400b91260ea40058e3e801b4974925400b88f63ff2003c6210279001692582cf05ca001c010804d23ea030c8c780db00160014925869700c206fc16784432422036407b859501960bac398931b089e49a42089295010601f404687e3020e36d43ad924d0ab242fc29d83a1019e00347188edb1f363df47c9805f095205d40dd400d801a19441c689e318a230746638c3f08ca3ffa006ce39001a3f447c28ee11f8a05dc1ba40cf9dca3e647f48fef1cce050c067408da43e037407c932280fb001c010804d23ea030c8c7924b0d2e0184167844324220ecc398844f00fa03ec06e408380c201342278007004206fc8e39328800b492c02691f50186463c34b8007004201841678443242203641d98731089e49a400286770ac616a499180dd01f6099499491f91265001602691f50186463c221924b059e1a5c08985b3000a1aec18d40058822113c003931b2422492c398804d23ea030c0308021059e463c34b844301b200142d9807d0cfa138408380830016044c07b82eb252a249c06f93432422492c175804d23ea030c8c78595252a044c98d8927011a1cc40df8639217e077484c80d1198e0a944d140d1a116414475e8f57224e04ac068408da28e450c0468f3a810749a40269323010603e6499826523f10016030804d037e110c003802123ea030c8c7924b0d2e0b3c1b283b3000a03ec06c80f7089e032c39892112636104400580f9023619dc08385b30c7242fa08dc05b0b2a0bac01095150fc642042b793230686092c08d811d00fe047c314838f1e923d14322813712bd047e0cc805b023e1404046890b1e35047e03f90af20f642841468477116d04760cc8001023a39c4046c131011904760cc812b0fce02343858eab0ede0db208dc05b023639ac7528ec1010a0e3a08dc19900b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e60cb8219099a019c0308919126e24c43408457077e120c2e786d48433086441685111055096e266806700c2093e2a6845a8347096c3578823049e23ac01d88ef04b6419444681190076038403181a31dc606c4085884e84b70cfc070424f81c20356292944e817b490c05e852301a9086e168939281ab086c1df924300ce018406a84cd08ad035605e92431282210410d892d01aa1514127825b0f3a1f344be897101c2031c35986110c7e25e49c884af114d096e07080c1002e4c1c08588630d6654fc30e90c0849f0efc033806112c20f2c48a84c308ad086e49680bd0a1a03544b8894124321e743e18279122a086c12d89608437490c06a8971017a24b4286894124321e743e18279122a1f6c10d84cd0c2e093a10dc92d017a143406a8971128248643ce87db0f2e136434380e1018e00944be85450d66184430f89790486220c2b0944d0d9a08b4165821a84f314ec133918512c1099e2e2936a84b715742e2814e849f196c312863112f215842f7846512a1086e9c988c2817b02f44a041998a26486205ec0d5248603844a880bd033214f40d8884101c224b403180610e6602e419c88a68333038410b8198817b25c410d80bd1081086e29c895109ba0384060801703621acc4ab855912fa130c48a896312f21854054953e817b038405e88a7042f0ce495741ab8cf64ca205ec0c7018202f4431806300c2005c08c825b0986153c053930d0e5e548a0ccc863114e24b4420851300c604640858eee81ab490c03380610332116c92181990356130c48a84b312f2019c0308459077e03544a041998a96490c999897d0a4624b44a0850d035625e434984d900ce0184969845712c20efc2eb941e8283019403181411fad038610d8217064600ec06380c100ca018400b802501c20afc06681e300d209e414281b5050214f40cc827f049e240c2f08e9711fd093e21f824e83330a1414080e1042e0c8c01d8199055a0a94435826710fd0a1603080c1018e038415f806500d2086c031876b1aa604ac14b820b12910a0614080e100ca018406080c7057e0334012801703c6019c2ab855326be115a140c27900c2030406380e1057e01940128217019a01a400b81e304360c8c01d819900c6240ca4382a51aa609fc3b585e10aae3b2447f4279804a005c070806500c2030406382bf019a078c10d8217064600ec0cc806306763eb49268529111a23e4a43947d11dd098e3d285250ce64ca2070c0e10c364d1c070826303de186c7a58285018e396410d806700c601840138017246209e4a9181eb0502086c10b83230076213c08588ea850b066410d819f01c2186c10b832300ce018401380171e964d1c0f793f704ce1334140c52908ae166c1f9426381c2186c10d8217064600ec0cc806500c24c5433191eb0ed6067c9a3884e81c3086c06380c100ca01841638263050a0a344ae806901c225f42ed8281052f018c030812b027e35e2070c0c701820b1c10b8323007623fc033806500c24d1c29481b501c2217c3b5817702950a360328061018e030416381dd01990a161318199055a019403080c701820b1c10d80631aa60a063b593470369098e0328061018e0304163821b042e0c8c01d81990d62187c310806904c623d44ae8285055a25842f0827e84c7085c191803b03320a0415688ff04c60a16a0086730d4a13e460b428180c2031c06082c700ca01a410d8217064600ec13f85d70b8a176c47f896b0de225f213fc06300c237540968fd88437066410b83231046086c13386c31079086e10b832310460664294821a84f719ec27e40d581aa254213cc06300c205346b181311a9d099e033806125e9098e360897c84b7019c030845a842f493c0cc82170435093e0338061004e005c22d8459098647ac2c483f284371b044204217842e4b8210cc51f0a32246210bc06300c2153409d41e79ab606ee33d82e48347018c030812f104506660d18199018e03040328061058e170a0d1c1a3266623620d1c59503461a64a7881990376068c0f38337103d07ce1e585b083cf019c03284668377066403280630376222435d83168377068c0cc80651101068e471868d03321aa44714199864653940dd88df00c20664266885c83330c8ca7281bb11be4ccc46c850d11a2079c34381990a46238c40f88cf0d461fe43cc81a301fa212a0f3c1bb11be4ccc191819929e106ee19194e50d7e1ed447141ab80ce01942b5863927ad06a62889218834b15742df857a83470c8ca728523119e14f40f78e9711964fbc46a4199a9ca1334030852910b9065e29c8532832b1a2c63f41938326347c2ee8c96832717442e28c9082e305c470481e72365045633c86750cf616e4a3d811480870154021418f8c0a182c14d809683070a644024171a5021bbc6fd415b820e51620a1c54109fd03f6085836a81a7034c07e413d827a05d40b98f1c827b00040b88e6e826f50c469193e91a59034e069817702e2391208ec53909c503de3a694c281bf037c2ed91650bca323a06fc0df0356327206fc5d722c903761f883ed0c3a4cda06dc4170dd1032e8d391b5082646f204cc099181e1afc60840998d821b0c64e4085800a06e203fc3691dd1017e62486c31a49001e83e8ead02e6410a002c1bf009a056c00290992495001606d82e1252a4c6c002939b06ba496c34b8731000e) (ReplayFast.packedGroup 6 0xb72144c0170d2a1282143c70700120a341438c871932037c36c4287858e005c00483eb051a0f2c1438021026e1194236864d0c9e190c8ce914900264682143c3cb050e11947e78e950c923b2a143c6bf1935069629e901c801300241c08009034a0d741d181a5850e0024144834307960d146438c83034a1f143cf924d0a1a4fbc63a434586860f2c143800902ae136c926850d16cd0d0e1a1800885131a342b5828880130a1c004856b0d260a2686c90b90cf9002616e8707050e00240ab828d068a0f2c6438c9505124daa1a2c38d0796055c0d282c705131ef492084db0a610a1e144828707010a2e3618c62850f0a241fe8287051254741a3828b068a4944910836d805e525a144c2ff05110c961928bc086532ed42888bb685ff36d43c8920f0b490a2616e8707050e002433b84d707d60bfc358828d07964154a8e82890c0a0ca435d918285ff0a1c00482ff09ae0fac14683cb20aa02641b68c9d192a0ca4340855d23063d8c1bd82cd16c50db682a86bf1912057480e8a8485ff2eec17f8bb4850f0a1c358839106da15ac43b920f07550db61c8838107220db41c883c307960dd41c78c8686eb0f0c1e583f306ea320a1f9c3c30bae0a1c1c883c307e60f2c1f5924d20aa14340ae84830f3a1f0c0d2853d14fd0ff62a2924c87e70f2c5dc8bc1177a50a40d243c386860e421dec6c3191d0e4614386b107221a4c2b5863910ee1af49078f0087230b74143870700120fac14683cb20aa0a246438bc102ba14f45414289858e0f2c82a82ff02ba1afc29e8a84850f0a1c22f920f05121a3423583bd0cfa0b2c1d5839118b6318c62b8c5d18be136c2ae86c318021acc2fb939116aa0eeea0c852e87571a3433e863927d639a4928439187220db21d1c6c318e10e4622f83911902321c6418ff7034a1f143c68481011e0a2c576809314f61b0c81e8c068723117c16d8342871f3254926850d09060e2e3ce87c304cd0b6e1e584db249a1434922428985ba0a1c9078db5050e483c16d8707051200241f584db07162f0464e8c95191e1024340855d20aa44ac1a48f628717136c144800907d60a341e59055233644ac17f834907160e3635f8c96871715747b1859f0d6617dc8d442898bf61aca143c289050e0d1c1c0cc630d8651d4600434792ee0a2c1a38c8118d2321c6418ff706eb06943e2879f13da066463a434792ee0d0c1a3836d98e21b0c1aed47518050d1e1e5834715ea3254926850d1636120a1a3c4db068e493428684830f3a1e5c3e187a3034a005c63c89f111f61a342508b5f0d16488a1a3c2190d86302ca14936a8687323c361947518110a1e14482dd12ee0fac16d8009051a1c1c2f484db079644ac82a919f08c20bfc1a3834923061aec30691a90ab615c41438f630816466c2cf834327790bfe1e58bc3177a16c45db428985fe0a2492883458bf21aca144c2dd05fe0a2c16d82890d2637fa144c3eb00120a3438391db0bd20f2c8c1919f2202118423182890d6617e48d4840d233616844528343a82618b2194cbc1193a32541a2868120310c9635f8bc28637318c3618c00862b321c3618c06861f31c43618c0286171a1c2ae932c860f323c3618c08860b2f043618ba685ff0a6435986150d72025a16ecc650d7e318a16dcc87058f1afc64442978d7e31c2146cc910d7e323a142c6bb0c090a063608a6284ff31cc57c8c9084f7024c4f34279802e0ff212dc6391135094e1c0824f8c761af2121c57108d508662e585d71915085e3078b8483570e6472c41a3834627dc1938b6483470ca419a89b2832f23c496f4141875634fa070c5610b45031e0ee861f2a15030606b82c2817b18748ea406789b2083a032c27b05cd018e173867b1ab50186173867b09f1011e0d582e68077147c085889e804f042c76e4017802e0c8c070924f255e009c01d88a6804f038400b8323255e0cb4013403b86562102013c3371031009626c86c880471574a3c4017834602f401d80230d7e23fc4778063008e223401280170b8e208a00bc1a3017a008c35f803b11fe0094023888d104600ec0f788e711de03040318027002e046429585391e961d0c9c0937d01523f747f084791c75009601d81ef11ce011c44688ef018e03040318027002e009441185190232018429585391e963a5c3a18ecf27024df4a4381e30152090c00592bd04a50186070806500c601847df8d7703da050447c83950eb5008e0d180bd0d7e038406380c100ca018c0308197127a008c29c8523107a14643598047114604647df8d771fca050495d8da8808f085c070402381c2068c05e86bf032e24f403381b1107a24a4288806300c2548c0cb81a3017a1afc49e80670046130c070853d0d66030403280172a7e011c05489a90e89019e41e89290a22217c12d894c8047019c030824f034602f435f8197127a24a42888023129a20f410c854504b6217c359873311463b9c976926484b7136411888550f2e228c92092ed0a62057445f421980c60184a914197834602f4999825b04f2065c10c827f0b9e251a13fc4cd00c2019c22b83bf266613742e788371242176c0cc89550f2e4f1430b9241121a196c318930f12c908660d180bd099a01840338457077e4ccc12d82790d06065c10c86a30ff21efc3cc87d72432248448d936b123e4f1430b89070cb6189431885371249)) (q (ReplayFast.packedGroup 6 0x26414683250d7e321c48084db05122d8c166868523aa184c3108c9915ea157c36687bd20c100261439475050e00240c48c5b18ae317426d834518c2157c34881a0852b40540e982a501ef03dc3e341a198022ecc3468b550342317c31a86e10f0906861b382cd052a1a240d085eb26a50a5616686890cde0a543b3822d109a2b9c6ca815d14e90d16474868d0c62183c0e482430532073c145c0170ffa4f720e7c299039e5474ab74189850e00240c48c69176a31ac2bc8c6f068e005c23288ed051631b4930861b15d214bc892902c8517005c2af846511da171429787b10f661eec3ed90151e1e17d457481d10452186c3d6827083430b341dd4189802e0a1c00483eb03420f2c2bc836f031223cc642828b19064d0c930850d0c362bb41a2921918e90d163ce87c303a64092145c57906de0624642838107960dd45ad85c50516520a0c4c0170796136c16d88fd068a324c9a192610c6a1d6c28686b10c36120c3cb92410a62152c2a6815702ba19845408293057e03940c4434589b60dd45b085c506890dd62ae82cd0d121cfc3f7436f97720b6c5df4345a6d61f143cf8483051714347dd41a1802e1a643208c81177623dc26d828b0b2a4d0c930875b0652143430d846d191a2bbc93b8465045a14bc89a91290f621ecc2f3854b0f4e1f6c3e88c77226217d43bb81a123fd0a2e00b8bbb1902136c47b8c8b051632342328561068a494429787b30fb617d463b822d0d0e2bbc389861b0f5a0b344a591d916b90d16312822e8517322c640828b0d0e31da145c68d0392136c348828a84874bac121877c85170d945dd8b5d070a0b3414c828b0ab61df2143c009050e316c6328bb318ae317426d834518020e3c1b786350eb60ca49c8836518c22d542af86850f821d8444e953315cd0dbe1c784db18ba319462f855d0b821a041b78c610f821b341ba87610fee18941c886bd06ca1c4c2f5834a872319d462c85110d460c8c172438f91d20b341448b5486eb1f0436687d90f7a528c7878229045a07443bf8ae686df319462f868118ba157426d860f06de2d54823934714e90d163608c6486531d6c31a86930ad60d343b142f7842e0b7432d428b8f821c4c3b0845f069608a4975428780120a1c194828b05ee1a4c31a875b27220df41a28375190a31a46448ff716b6157c16686850bb63d8c1c0c4d918e90dd631a939106ea31bc6398b5708ca157c1668685068e1c4a1bac63509b60dd464d84650a5e1ecc44e87db07010dd62ed8374871b0b3434287c086eb005c3ad837d0c6a1b6447e87fd299a22e4a4281d315e50d162b58763241e0dd423542f785160bdc6348c891fee320c2d88c7485ef0a2c17b834518de31cc63685c10d020e349c88b57059a0d1c2af84650f821fa43ec87c30bea40b47b6822915d207443bf438d98de157c3128347045d0d1626d83451936325c2af86d9071a18942cb9391113a2d9457b82cd278640b21c6c55f045d0d162ed86d90796324c2d88c7a85ef0bdc1a3836f16ae0b346398c6d0b8215745bb86310fd21f0c7b6889d03a62ba217bc36f0796136c17b8c9716ca1574166868903263d8a17bc36f0c1e18c42ed84db07960bdc5af82cd0d0a3d8c2ad860508be31e405987972482470a17bc3cb0aba1a042d88f63059a2d62145cc8118d6324426d8345191a11941c78c8b0d2618d43ad939105160d945ae852f059a1a143d887fb0eae1f042ad838d0b6a079434f82f6871b1a141c6438f88ca136c64885610d0208bc312939116ba0b343f487db0bea08b444e8aee871b1a8c19789ee868b18c41b783450d2615ac3b1875b08d6483c1be8375806650421a2cc911916173c645836f16ba31ac318828b0c1e3c3432d81ed03d64442194c32919121b046034329850e0024414832906ba136c1a28375181a2324232852f0f661bec3ed861b205a2b621bac4db06ea1194360852f120a1ecc37d87db0c360e068168af6868b136c1e5834518223034605911b11a50d161a283808693157c23284db079600349f787ef0f3a0d249f143818db20dd63608c9a86530ca41aecc730d82300a194c0090c620ca4349856b0ec61d6c1a6d20f2a3a3c02194c82907960ca46088c0b0b623012194c329068b1b040c94343802e183c318865b042e42f4302916f0ce20722194c3cb0d82325c9b587c50f3e151c241428b8516324216ec01722de1baa145c51118ed0a1e0048bbb176a2ee45e183cb09b60a1c5df846506524912143cbb509b60ca4241879724822edc2d88bbd29921d8a0d2c6c1174d00260048287034a316c4748bb318ae0a2c600834313ce29d402282c78a1a513a022c4db00890696004828705ba06944798c69190e32142af86c3180e27b41a18a7b0bae042c39f889e834b0b740048287058e06942af82db11da31c43618c03068629dc0ae8345068f1374633434588d2474c31287b724a24e443b383652ad62d5a16dc46505b5069616e8009050e0b1c47e8c6f1932503c26d86c3181a27cc0d283431502042c58884ec8687005c34693470c46555ca7741a582ae05740d28a8085bb002414382c7190231ac64683bd18120b74a2a87b70ece0d0c312925127220d94ab58b5c8687005ca2a87b70ece1a3426d88f708d219b41a68365067e557216ec15702ba069453e42c7977e2eec5da8bb91782175c36c4287850e) (q (ReplayFast.packedGroup 6 0x16f20bcc5410d663dfc0bc81af097b54f40c344b38766377a0bcc54109f213f42a68235030e1264029945d24c9017624b854100ba0e0c0d7843529fa061c10a926480bb15043598385018605e402e823d8cf651fa02ec54109f213f42a6805d046905e62a0834129fa0b944d490b9031503e61d5955508a100260bc80f908ce00220bcc00901f208f4383800901f205e411ec23d06f24ce425984b982ce085400144b38c360e8e6cb91eb038d08f61bc944703620e8415a823c86331afc5b142f38366156216fd1cb02ce0b7c912425384be03949c982c30cea094a11ec52b077606620bcc00901f20de4a23828904364ce4295854720c605e429d91d523e6184c76180df2222465480582f316c61afc5b2417981f200241bc9447051214ac2a3933920c605e410d83eb01be496c8d39111232a402c1e582f316a905e663b8b5d13de046406f900a81f303e439f8178833314f41d1417981f206646358179047a0022055c0e5015508162ae8204847b0bd453b868d29c6300c47682d103de032462b84d3047a31bc2af8319040a12cc57442058126081218cc68d0b8a31b41d383188967134c476835d8c360ff4331423d980627a40cf81ef18ae1a3447694e3019218c43078ecf047a252c2a2854915d203940498e7081f306641ae4017802e03e2258c0172abd01f600b807c895b005c3f644ab802e18ca254c0172ab9129e00b84c084c3005c1304223802e088a16cc01705b109f600b827c8713005c1c444a1802e407a141c0170505127e00b922c837b005c0de448b802e2252009c0170025122600b951488ff005c23f4481802e5592234c01726b5119e00b87e482ff005c0bf4463802e5562230c0172ad1114600b9362889f005ca8b4377802e0dda226c0172a09112600b9502888b005ca6d443b802e53ea21ac01729dd105e00b94d687cf005c1f34409802e35fa201c01727110ff600b87ac87e7005c39d41af802e06ba1e1c0170ff90ef600b93248777005c98b43ab802e48aa1c5c01723f90cc600b91e08193005c064430f802e473201ac01700690b6e00b91c684ff005c8e4423d847a090a0ccc0170332301426c88c9181205e400489d329760bd4531810b09d61e743e1827f0c3214ec8f9926115b24054605427f8332274c0048179181209fca5d82f514c6042c60284d909d61e743e18c010796005c464868d29c60b441d380c904ce134c18c8c0a83330b6c004817904fe0c3c0f783eb002e1a346e894e30192134c0f782d1074e0c640cc8c7913d629e462c855d0b8a042c1e5857b0f8a1e7c27684db18e9066600b868d1ba2538c06484d305a20e9c18c81ef0662066419d862a833307ec094819913ce21545aa4199879606642bc83aa833321540cc838b16bd0eae1e584d9136627c44f981ed0b8a3ee487e850129050cc653a851d14fe0f2c1c593ee863318d48bc8691280d0b6e004817904fe0c3c53e89ef0662042c0cf8c770a264c1c3d0871102a6044c08c82db16b90c3e187873f05e90c3e63b8d950d1a538c4f783ab16ba0cec18c427f82f2002413f8c0918220c3c53181ef13a630041e58c050b62302c3ad837f10aa2d0a17ac53d1b2a3b3c17a427f902205e400481ef07d60c3c36089f718ca09fc542819f13ee31fc29585470b56424c57b85490e850c3e29e8d951d9e151c17a417982f20c3a16dc2d10d1a0dfc7914219aa56000c1329435068105e60bc8c0f0132302400485d713a60b6c531810b04322b641dd83cb180247543098c05181a4c1c3ce87c320c10eee1dd879d0f86253a10cc21923ae300210cc9d31812175c1e583bb0f3a1f0c10c8fcf18190eee531810b260e301216dc0091812175c29e8165180a52ec60084d907964fbca41879d181a1f0ca6f858103a62b620bcc2db00121b0c4fa8a8318fa042c0cf8513260e1e84388872102f20cc40ab8153286e04645b1421985a2248c12d855b0432053a16dc009013214f41de81650d86102429e816518fa13649a389f50332144c3ce87970f861e8c16d862315ea0eec5b1868b0232141c1fb8db5202a325216dc53d02ca0b6c63143bb86fe50d42fc925085b7537c64c82db190d0eae00b88f70a7a32040d787328747005ca764165a3e611140b2439195b21b0457b438f8aba1a1c4fc43819b4e43221bac2cf074d0dbe2ae82cd0d124cb4426434782ba21ea1a2c1c10ef90c9633a867905a60724910877c862b244c00b8619098e06c4915922d0d76197a0c4c24910ce0a6435e4009831207bc004417d8462042c0be4307898e1864318865a85030a0454243058a1a15620d2c1a5178506863098f0681430284a9f419582ba08c4487956a83130624a3a830f0312002418291d7032a0c5207bc0f71e1d065626d8307032a303c57a869116c60d9c0d08c990c26477c4308a8283430b342af822d238a1d843e0868b18f9065626d81950d862b640d08a6302ba0a1c606886106ca494431c8c0518161a2c25e4287859a157c116834f0ec21f043458c0483430b348ef8613180a3034345855f045a1f043b087d9069651cc2f841958d861a445a141898e0e037c04c8009051a0c940c48c89120a0a245b291d715ee0b3426d853b0d66184c64d855f045a06541b289f718fe151c295868b03421b3454287970461068695f953722710656166834b0ec206543e041898012) (ReplayFast.packedGroup 6 0xd761ae8ccb0a32282a1aec51f0a22285a17bc0210c1e18c417b41a98f3206a2183c02106b9057e0af83070653176c2e783288b6700cc00f81e286f74a148c78270860f0dec183802101f24e42143c5db0bca0a1a2d7c2db0cf9057e18386dd02bd122616d8488800b001422b45a989a203222bcc21509c5057e183863502bd14de16781650641057e18382cf02be1d6c201c30105c9057e29b830727f61ac4266815f0c1e100c28685b707ee1b042b9c5730d06176c61845738bb630c46228c190da630ea201c6610d2e00842ac84030d7914de360886e8a6700841e180c925f61982298cc770a2231aa297c61905ea0394890451d8d62154432d44bd8c324922255c6b10cb90bce18782f301910c1e183802105110c1e34c83070ba61b0403c43638d82278a16bc2d706fe0c849d492df06c600bc85f43918a321444504438d8d7e1b0462343298d82310a183c0210d7e1b041448c4685eb186497f428d82ba13743b24281898e1bd211ec23d265107360d892e70955069616681a3845a090a0b7c1cd048d05969d4933880bb18c430781a280130024131816500120174140816e82f3365c318854f117105be0bc8bc3120a01740b280090a7206943a18b6515ee0b340b78a8518fe14e40f78ecf18ca326c1168243191105e602e817902ca0024140c281085a0de4a2385391d9e48bc1d592bf239620c40b3428180120594129c61b1e9505e6140816f02f20c1a0d2d39106f603e20bcc00902ca017429c909903de3b3c0bc8b5b18ea14e43a1909915da24e40d2822d059a27b4299832f04a6320c3ad836524aa4b041a542538b821a8c3fc87bf2029069629c8ecf190905e63a1909912720ca4146817914f2316463d815d205a094c23284d70fb905e616684dd05ea05740bc838d0abe08b40d2438d93e6324c28c832f0aba17049c642f594ea0bd4540436f845a4f1a146c28d16b22d545b0833582ba1374129432994822bac5738af31586057426e91d30abe0e343d8430780ba00240b28539176e42640f78ecf13862ccc5d98bbf1772046428c868309ba1194a19852e82df00240b2816f00b90bd68e7902c850f173c645428180ba2eec29882cd02ca002429c81ef1d9e1d0c63b8c5d191a2bbc116816f14fa3204121c46509ba05749f2853482df14e43a181ef036212f42bc405d80ba05bc4fb41cf80aa0b6a0bdc4b9242905e60ae875b06ca491a0b7c05d0d82274a02ec0090a7201740b2874302f207bc7a58ecf039e304499a819f1936319463f816f19121374232817b02ae50dc121811916c905ee0bd853484870b442198129006611bc71f83731f39073e0e783350ae5073e29c874302de07bc76786c1039e1a541bf943705be1baa0e7cc0d180e3004232949f02520d042368fe082f320a40bc805d178616cc63f8af702ca322426e81cf1936094c0f78c64839f31fc64484dd178630440b28307039e0ca434a8c9706de2d920bcc82900ba05941c88243065e05e419a8695180a2e9c0e78c0d180e057426e825303de3002121c16500ba20a43608c050d0614645d388c90722301c0ae84dd048630341298c010c3252fc3fc86a30b821bec6054253a9b240b2121cc05180e13745d381650c62183c18381cf065219c434a8c0b0c0e2d0c2ae8229059a06969da866e80bb01741408165001214e43a1824305d63b3c11e882903de356c99494690a1a055c17a81a484870cbc1938c10834b094c0d2882907221474606828709ba301a0ccc3c30331073e318860f060e068e0e481cf048505e60d18b4280bb0a040b2800903de14dc286882905ea16a434a805d0d7a18dc0bc45a98b522d0a0b2c00904c60592298c8f705122d72146c8510512294a0b2c5bd193a028c4fa8c9d001231f428c853902ca2a0c480828d0a620a245b1832f0232179c2f48bc1059a17bc57a80df0d46074c3fc87f7023e1efc3a98c99202a0bec2d78c948bdf3274480853105122d8c19786b3051a002430a8c9901be157c35187f90f7e1fac2bd84d7284d17a6004853102ca16ac25c93388bcf31f41b28379178219543aa875f2ad6057464345bd8d7e241429882890b7a05945428bc30b6631fc4fb8b650232037c09481691f1d16f6298800902ca0b4490985ab097116ce0ae8c888b5f07943c845ad8c7e1af22d5c21b0a721acc13280028b531b045b245a582ba474a2b9c33713a515be170848a855313f403284e109be076c0ea8034800f0aa400344c9a73a122a240cfdb1fc63f7c6b58fe110121fc2129cb0518fd05962988573001205940d8930b06f215041298559099212020b2c0090a4a15cc004854104a6059414642538a6215cc00485410d6615bc311825303620632129c1b104a64c2a2d1d5670191168684987732141165631d86228283050423acd4508ea11ec6a145738a6200242ca85728b3f0dec25d84628b2b15042ca86b28b2f49940c545958a8206c4a9f81870932436427e41399c1604e4805458383164e7493245738a6200242b785728af354fc6ad9207018605e22b9d53f0ae619cc33a8d5b05ce3ac402981e28ae7555c0bc456f8a62002497381b10a821acca9f809f04d6118c1d0456d888a066229bc54100c2050c9948055205514ce64489ed0a3231d2298c0990d1a1e94004451d86ce213496086548a030b8402144c1832e0c820d7c6770cf6)))) (q (q (ReplayFast.packedGroup 6 0x101422644e98bc213a22d1c1b30b45179e2ac81b308c2168a2dbc5cf146516662e78cfe8a132444667851f143513a62e78ab6890300142404463800a176c5cb4329899e118cab3830e853b14e4010830f0c7a559c14e83290b6e19dc1228f1489a33de427444c58d061a145c344818b9e2e72228c6c1198d0ca62db906d0b6a0914a3840678ac2019a183c1df00260ca4268830687b31584556432983be186c01083fd08a2197216cc5612599077e1948617268e001434c83d9068254ac2e7800500260ca430b931507b213340ef862902524b6491e838502d2249c9fd91dd0d320d04155846d1e1a08040f081d908fe00c420785e709021b0400282d9186604645a643d980260ca430b85fc877314246a6887320250dc62b0846506dd0aae26283b907b2166415592c50ace0dc2194c1df0652004c2668021075603e433046298042198c96c88cc8bfb133401083ab0cc503e635d80f88bf712a423084168ad31a042b445f78cf20b4c16a840926dd17ce35d86608bdf176c2e78bec8bcf0ccc1968b4c8bcb136c2d245d38066007ca5943cd83ce0b941ef83cd089916f65e38bdf1aae2f9a2b9c44d05c914be0ae9456897b18d42da44898c6a1d6c1be85a907cf0eac33042f585a60b9a10dd46304fd077e0108469000a086c360869d0d2618d43ad82f50ae60fdc2258efb0b6d057e99885bc8027004c244801302be173c0ef436f859a0dba0efc5e5097a004c2fb85f30ba6077c30b8af101261b0434e8c0b1e96514464183e702fa055c0ae922f177912f60ef861723a90bd625e863705ea131c29782be8ba70a1c0ee85a19c9a19e44b945698d061a145c143f5812615a20afc53d02bd090e2e9827083bf004c143415f9d2e0a1a009c24302be00142b1801307ea00840ef82db0c3e551c349867d0847101c08a42438bca1a642118243013110960ec82da8487179400480130042090c2a086b3084a162e0f081d90b12005a212c0210892517a18cc541219a018427c84e10661090e00985e50846002421283190d7e32646318a8305be31f43148bc1190e0b3412143198bca001421183188a0b18849a54475995e32d408c84dd0a090b7e3498379245e0b7c35e44258ac618aa048c091270637ac2148df6878754346ee842522e10a5e56f8c45045a2eaa10dc0210c6a1d6c06ec37d07560f0c330401382be394421180130bca0a5a009c4230bca1a6404c86bf0bca108c0af8563000a2d8c06e81d903c20cb434980bd18c6162c29e86b30b12555c44b81f5043616e42da862927da004c17083a680270084955911f21c247bc1648013042211d22c5cc6315ea2a0c056858a81bb1794211815f000a517c34980dd266e1874631945f15ea2a0c48e858b812627d42b4c10b0001037606e83ad022a0eca06ec0dd00a654fa22dc60325de54fa211c15f004211a20afc5e50011044e28a851b199100160af80050226108c1ee8021088707640f082db1e29108e1ee81508227044c002869502be008416781d903c20b6c33e858703e314e400b411382be00140f880210512191207ac5870bcd00f63608bae800b00f400280210c810016010815f111e158c34a854902260c3c0cb80050b12110c22d837f02be15240898021111e0c3c34a8e51019200f414482c103c24f4c002858908861acc29e80ad01ea066c34e842288b70b3c34a86bd064220e422d84038a8a1aca002c15f0ac61a54447802102260c3c0cb82cf000a100c35d85b488471b0421186bf175e30ac4f1871f187d100e1678402800b1a5435e80050641044e01e80210512044a29bc69506fe50d49428536800b20e40024549859e0b9a256c5cf19c50c2622c8546824f1afc360812685bb01440c641998ac64b1c1d6943882271b042fd403d82be185c16e82cf022600f435d819885b3173c4ef4199804211a434a94890c5a0bdc16c904b0b520c24335403d8042057c23481130d32162c295815f0c2e0b7435d815f00421a5430b8469059e12b41f382dd29120a2431682f7032e161c74b803d274617f42fb934f078606642a485a1033e17ca089c15f0c2e0b7435d802102be185ca2d86472a5e11a42b485ef077e0b3c144862d0d2a0c84089904b0b5219ac46686d10a1a193436085cf184d1936360900309d21a6c3cb87a30a0a173c61942d98d2a161c01082d90cfa18b423482f702064b7a17bd18f06410b76010865b05ba197201ec62d05ee185c9b785670079191e0af802128b6185ca97862d05ee0324269866301ca1bb48fc921725be18b401086950192134c0af86170cb611a42b485ef0cf24dd2322c6c10bca4d3a320c2890c81190e34a85ad0d7a0a7c19046418d8218ce2f085cf18990f4e30e83d2807b008426583070cc600f41b8462d870618dc375462b87c64e3a2fdc5e50bf518a62f085e519322f041168af48c03173c59345e98bd2115a244c5e50d3248242e78c94800b00142c741f18ac61a5c010945f07d20f540f884888bf7178460745f98ac222622fbc5cf18bd17ce2e78a7e8b1751442f2851124fd11fe010840908fe162a2f7c1f72a0250ba221c443010a4b1a2f4cb8d056d179e279867c8ba74fd413944ad837254c42c943e78b9e17944f843d38042164c1e983e6824722740e384ad0245132e26580c885af1a54a1a8ec305ad0e461c88f35199116f648e804b08b9) (ReplayFast.packedGroup 6 0x11c490e428185024d542084449982a14644ea444393b614646174411898e44821f0cab102ba34321e7c6810d0630ca03ac51100e90ede14f86bc86c7076400b42bf87c601e2155d4650905095e35187f90abe1b14a5c423d83da3a4203ac1dd00ea4862111c67510ce060c35e41e5a19a01941f4843a83232ed428a8bd08227044c298413383ba182497182e3079e0f842264075877e01d206cd00301b1046e111860903ba01d44b990cd07d2113205ac11b076e0754023403b88860b9201cc6c10076284c01c403b8072143434c823c807300e4aa8803900761b044f0403b8d8200e4a6e8bad059a00ec5708013065a1a1435187f70ea61a641a0949505f60be40f281ed06ca312c3ad812905823144153886880771b0401d8013065a1a1435187f90f3200e434c834114de02d4614810b09de0efc9718c450d7e369c62881ef183502d612993e080771b04196868500721a641a093e10c6600ec62240b1824218aa01dc0130d461fe43df803b1852369c8ac8c1a807702c41744039807200ec36089b080771b0401c85e7002600e401d80b514a20cdc560888b0d320d040c88b4b2a56185c598822d08d22d3434085610d461fe43a387990fae17c43128b4901fa2d1c099822d2986095c0e88093093a2d120c8c1d31e1e1f0c3ff94450d4502d6360803b00721a641a083370bce004c8ac853d1d2e2d143158b4b168e0e04333948280771b0401c85e70072004c05a8a510d32186c2cd8b4b0abe3d2c5a3803b23aa2d1205ac0391b2a179a01cc6bf016a00e41b140b58d8202d401c86bf0d320d0400988e1089e00c41968699068230dc09288b28243079c24b83d5089d02d636080390c520482033cc2b0702307201cc6c10072019c0098685065a1a8c3ff87cd016a274c05789df0ac207b42d383f913b102d603380af065a1a641a080670072064429580b5020630cc0fc81ed21e50646285806682670a8c32e40398d821a641a0832d0026019c20886410b36185c266931525b254e415f8449247a233415580e5210a378475a8191026600e4564899d01262752323c3d50899190603386338c2e4d1a14bc2cd097d019e34286990682004c31480cf0d461fe43af80670c6654ac3608a6b17560a5c166834f02ba30ea319c067002618a436086328c6f49c492d939a8c67186c3428699019e1a8c3fc879914d627747a58c25046230ea033c6c100261a1434c8629019e1a8c3fc875f068236543158c252a562eac14b82cd06960d943ad8c3100ce310a315c2e90086079a314c6850d320d04009832d0d461fe43df8f0f03a20ba2300c6bf172d179e36086bf16a1171e51b810b1575167e5f783811795164e08c827c889304a47f3427d8252402a05ac1290b8d01d673c827d016a19e403a42618c12187caa3859307d20982070cb9717262e540708b80888719ec221428786f2167a0c9c28703250e260158388879b112403cc49700f10d4e24b83cc8633125c18c430d8a820182057c0af08d1060e1a9818282030c3408042af8d120aba1c4c01d071117861ae8d4a84471824111427d8c1209f2070c68701c1113e22782e88bb7049416a82e48b9f157c2e74449892e11222e7c4d9137652e22dbc5b70a22147c4e445b7938e14645e845af8ce606ba2ccc6bf0a11120634984808a0f01d4a4844e98d7e0cca250c3b71e290f1e1e483c7178902c605881e6890312842d7447b83a2509c2c044758cf61e4c221446389ba083a22dc32f023d110e9f3844c884b417c7bb90ad0dfe382a1acc69327364ce41ac86bc87bf333408c8a0c81b3036461043b787be0b6c1fd43a98bc218020adc6b102b619f2183c11505c90a7692b8cec80271afc009410383b20bd203cc0631ab6078421240138d320014009810300f2027e2918541047a018408d81b12a7e116c359809f228901e6183829d0c6e040c18386410a7a118c34c86c100f206c432387330bb6343216fc32d0bcd0a76081829d0026001434c8021029218a42b186930cfa09fc16f8341089e541a16fc53d03624744271427f80660edc13f429d860e12b42db86c1060e18cc29e81b1060e12042cc87330b9e344a081c01300420a7408183dd08860542081c69d0d820a741838013000a008423a899914b22aec2748a71017a158c72881490c520ca43498a8f015a0b7c52682e70cfa297ca9681d904fe08b4554951d080a119455084e322663a6489881190206110423d83a888eb0a74360830700260014315847516f6120405e810b1ca205245b680ad0a0e2b2a23ac29d0d8218ac23a8307095a21542cc4475853a1b04315869b0d3a0c1c009800527a639440a480ad0c9a11d46738b2b07ea3302326c0ad0d8230ac60e83f515c5141e049800088eb0524728862905ce07649e980ad0ac61a4c16f867d09ae09fc1fb8475194e2c345ec8cd7034a333a23ac10b000213ac3cb87a308ea024c58a81190a0d18ae1838013000a28dc2db89e327a639440a4862905be280405689ab139e024c11682e72a5a289423684651d31179e19b89bc853b0c1c00980210d3218ac0db86c100f20a7429185390bcd191e2ed8cf88b83311c2e08c4c8b8f0cbc2e34645824a1384994462b860e118c31586370c82176c42a8cf88c83176c51646378bb63372315c5db156118a601085fc829307840a4433386660cb45a845fd822a)) (q (ReplayFast.packedGroup 6 0xba47bb9139064604b42f693b90d7e1fe4051850681770b0c0048e0b234e4e8c21591bd081a101c3498033005a007c1ba83a703c60b8405d84a901e649c42e1424587d6475424782448a0f1fac7bc8a0e858701541f583f123ae533a0bfc163229626244c683c51315055635f8b6c80b307ac2228622804b055419182e905860554191852b0a8e0f4c01280c72a5612dca96805913ee28ec4d689d10bc6026a012c155064605fc161802502aa0c8c1e985470a56037c09c43d3a4ba176a012c547004a27da1e8c09100110f0e2038104804b28ec0128a108587500c0aa417fa4664a620b8c5570749052e4e289fd01ee268206ace3d1e1d0246048817081830154174401782aa035429c80c10a1a05fc214814b002e3cbc26f840704c310e49d3414b8a1a0ce4322853908520914248814b1cf20f0c06f83d30bc6098416143c38a1a0914aa980cd24b609bc0088291935a145c58b4245a6c21f820bfc17f0a1a14e425b83c30d660914797867b09be13841718331080e037c21c8de0848b12dc12283d101be45cc6f0417f9086145c4a140c182aa0354060817f0522141a032c53900c9141e29c854b09fd10de19c8dd1007d086e33b867304350a46248814b05220f541f4843a85230ce412285390852037c359848f0c463ac414881150d26141a148c2910a964eca0a5c53926be015429c86b3091e3ac408882db0a9613e204ac76b012a052a0bfc15501aa14e4060842902fe005c0b884318302101a00bc02101be05440ec81e1002d05fe9b085390d6605fc1ea83e90b1210ea0bfc53908521f8427986b3067210c417380030cea0b4c08a803f1f2211d4311817f04d603320bfc22302fe09ba218c2e101be14e421486b3086e475c134850708621ae41d0443780aa1f8427985390d66188c0f19069093246040e184310d6a10dc27b841f1da2025485444f79b3a02546a44437a36e46b42f5912e886315343f04429837254c403242c394762afc6838b2f174a33140378093023234c2060c5390d660f0c1618407048a137c27b8557074a0e7c079829301810b0e25b84292746155c1d2839f01e60a4c05d82c2885314e4359849107a2037c8be8eb50aae025484243d18b120f541f482e30e724804226811510e90f0e25b83c326c210c41e884370852375a1e8cde1085645b201dc3d1007510ee19c843b000600fa25bc1b905d110f69378e6525850f0e1e18de122f6107c8ba415582aa1434a27854682ab51d4295815518fe2a1463989f7021610f419c812916ca0464777443d920a14ac14489f718fe176c6098b6487bb04645cc435f99a204645be415582aa51d42958521067204a429383dd017a12dc298835f02322a8c658806f0bc610f21afc5e306bd14c62f1827c87bb178c012900b07ba046429843dd94b60f745cc435f94b60d7c5b744b7943a280c51384b7078a486c232878a8a4f178c293453195460f7467d4025943a009451745278a562844668859316f914860aa94750a56178c8be4155a8ea14ac51d8abf1a0e33ac085895b0f421c44290833902a914866758a3b157e042c7a74155974a046403781548a2b0a9c0e980f689cb1f243cb43dd82160f249f88ff486c708b458742af9536337c5ed8b7d19b2157c34594e9208d06ae2b08627055d04de0d5813702a713946828153147225ec1b1851319d23d2c05b843f016a188a1cbc3290ab20e5c2d1436389ca054c51c8d0512f60a245d18119157a34b442a8ce90c8a02dc1b18d290b96402a1b1c97b05123d2c5d1868b06c6188c68c85ab295a05745fe419b8d260ca425484610ab1054e2728abd02a60ce45d1852303350d8e1ee81490f52517c35883628337341451c885519d1054e29184e51a0a143455e8a3919d21454085895b17461e5c3d081190ea61c440a9819b073e0d9432a944317f914564bd828889cb0cfc35744b594622e6c08c8cfc858f2de40f68ce0826f06ac09b82c71472326c28b8d04826f06aca3a8a39157a326c24e806f026e382c89d81b900f63ddc76a82e701d201cc27241379472326c09b806f06722e8c24e897b0a5612d429c8f4b1a0a0464290862305524e7492985148a4311d48f982e70372085428ac1251af112d64bd85391e96162c0f2443d896e10f209bc49d026e45f224ecc9b0bc634b209bcc9b1a5a25ec295849d026e0a246828a391746176c459449d8a722af408d8b2d0bc61acc30e8cc3096e024c8bd93311d6910c68bd8ddd086245aa1f1c7370eb10d7e25b806f087906ae629849d07c6143462888dd14de1bc46258fbb169e1a2425a8c290a72149c6228c35292a19142ae81ed0d1a30f426e9047175a0d7c18781fb0b5a18fc2ac8fbd03563f0c3258fb2896b27842898c34893b0f8c60689e10a2e30d21f1c7b507c511ce08585bf089f157444f43e393c230346288a6f07c6306c25b85e300de10f461485251f765254322900a887b0f14085843d0f0613ba1f1c8dd14de113c239849d07c614940ec81e105b63cba239c9e114de30a40858c0d00de30d498387a10e2205543489494889f27846068c51188a17542278c291df20f24085870f09de1e743e1858103a201bc0aa84732929113e29d8c510a4a3eeca4a864523e62b8416094d4882312d44ab433d8a4220bc28a882483af127419e83e30a7e1874866944100a2005c0eb80a501ce) (q (ReplayFast.packedGroup 6 0x26e7a5802480ef3e947d882511c69009601280772276026c0dc807b05ea1dc41738003018619e4120877c813701dc01281b9096e54c402b807b1d360bd419f80ff018603ac076852b0a8e002406f81f521ba026c0ff915e8137441487f8413221d01de0128077042e01dc04d82e9086e05fc01293791d36183c15c82bd013a06f432d409d85ea4b0c2a3852b01e5026e01280771d9e183c04d809d07361554331409d8136009403b860f0246027433180f10739027604d952b00ee048c0128ecf0c1e45a492786ab013a14ac20686570fc205da04dc02500ee3b3c30780ef03be0e9425583a10cc614ac2a382e10c5e4a5435b81450eda064c04d414580aa0bc2077c02500ee0ae415e82b501de0ce419f8437072a06f40a2417780121db44e6848711b505169ca860f0cb605141de9338828b151c295916115fe03ce13d800881df01dc012863100ee0094307809d288645a204ec6070cf20b9203bc02500ee3a6c17a809d0a56151c9bc80df042502760bf807781de01dca9580252132119c31b852b0a8e0e6c04e86110d6605143b68ddb101e485a04ec0df013744449d88e0a80ef03bc168802508ce14ac2a3821d02ca548c04d809d268201dc9b0876c80ef151c29580df281a42b47bb81771daa01443e78317221a01dc056409d81de0b44233821d0a56151c0b29523261614ac1ca835b013a03cc3f0809a843b510c0774165a54e0592077c02501de07640ee85650c220a84120829b0c0a203c70240efa8ea03bc2a3824507360ce4295802501be0024705915f041244449c3925b272a15ac14f860d101e4d041f593a281df0914012821d018e07642b2861101de0a1c15040ef81de51ba10ed4750a8e14ac06f917d1c160874106915f222242649374245a8ea0094124833905c209140ec81dd054254d491083a085431db43088565054109162a3852b01be002470590ad1eee0914a0681771daa01443e782ef062e182c886861501590c5e338856b0e82069a177d341085e4e8a124c249074a00943b686110aca45a4150c0370db61992124c24928ea151c06f8e0b074a45f492e926f041a4442143d2210739077e19f83a4813727d435f89f6804b009404d828722761dc417a8e9b096e01ec191833f05ce000c15e80e90a56151c03982470742058c73f83651302293c51e8a47147e077c34286a310061952143c09b0006009404d8e9b05ea0c5c066802501363a6c17a828705de0c5c1cd82a10c2e542a18bc1f911421d6a177c77f10ce2272143c09b0006009404d8e9b05ea04e40bf85470a561c8c12382ef050d0a8604d817f05420092177c09b004a4c64a9742a185ea091c2a3852b050f060c004427b8cae4af417793a3081a202c1504183a76617740ef8bf31a462c8c517822d00de37220bfc33f04f504e696188a10741026e0dc8025013605fc124813905c20e6c0c18ec90ba6101c3f080088307026c0128183013605fc124944f0a8e009409c828705c20a849d180088543101c20693c10ba50a1e02a810f0307185c8f540f181e20a1a09cc17f049200940c181390c2e0a8209cc18307a6026c0bf8249289e151c012866307320a8493d831705860d5c3f08b651366077c09c4357880e10341d693c085430b9416981e30012007c20387e083070924a278547004a060c30b86190ca6196417283eb073a19ec33a82cf1df6002440581a6830747ac04d417f813600940e3861b23d5026e012809b067e14ac0c18d3b004a026c21b833f0a56151c0c183a1252a4a9ca91817f09a60a1a0bfc3a1038e07740ea81db0c361d0c44e82a102fe547c139849327e505fe30d83770996039c0bf41838136009415e833f0a5610dc0c185590d620e2a0c1c0250cb247a20bfc35707d605fa04dc02507a64cf409783a5073e54ac17292c503060d5433a86a90a56151c0b1899b132e26144c081df0135048e6c1812285e312341e041eb8cb207aa177c48d07d50bb647e88e9115a21b442884a311e5081e89f82ed040e08346e942ed9b76087487642c385860bb459e8fe485db0bc41768fee85870bbc87d4025804a529416184b70372015c03d8339067e0b9c17a811501d614ac1ba81f922be43740ff911087db28dc55d8ba119ce2fec0ca8d168427382c10990dc85870094a528249070e513c1ba8e0b05860c8c19c81371eee091413e42c3a89e04e416143758026127209cc3d3027245f2161ca3904fb1afc51b427ba82a0b8a124d4750a55088e5068a2b144652144ff410fa99e0fc205dd26f24e20e72012c0bb2276009434c85470a5606e4936807b00060bd400d80c301d203ac124816b02c609bc73f810e834f10349d140bb804a1a642a3852b0176040c0d380131c16437474d82138426457c96193b2834f069c05d80250d32151c009852b1c1607840ee85870b12426405e812907da02b4332900b1eee0eb476a91bb025a47a411141a78176040c01286990a8e14ac00981a71d36517c0fc93b2834f02ec01286990a8e004c2958e0b070e07840ee9099017a04a40568ed5034e3ddc122899f04f62622122c12d04f9088e8de87e108ee279a0d3d1a71c164e8c2159341237a46ec23c84d501e23ddc8569523034d02ee01286990a56151c009800901763a6c094900b048a009434c8547002614ac17a8e0b27464d048dd840d0d260e9c16582d10446) (ReplayFast.packedGroup 6 0x31220efca5f17b2042c4e740e183be28ea029c05301c2357a115c1b50ab1089e1f48646843b2fcc1168b228427178445d86891ea508361f58046840712d4585822d17a9036e674836317b5032e06584210406469420d919a8197032c06d91a3083a4662101c427082a46ca0ffcde92326107c8c441e584ea09c20e6c6710399073e2618613094905160e7814483bf2e9408c8d06839f177c2ec8a2c839b183c38a8604838f3c3c9d28d28837f004c6738b7b08b633720ddca391336287451389d1145e280c19a89ac835b2a6c5ed8b0f195233641af809302ba38ba0c6c18d0d7e06b46718ccf16f633745ec8cd70aba3db41668adc835b3de4275879d0f3e1f0c40093b9035a0cbc5cb41ad8b023db41e58cbc831b1afc0c2d327143628cc50785b11459060e54d8cd917b632a444c8cd082ff33ac51d8abf1a361c7c5ff417399d62e944608abe82df2a446548cb710c22f3a0a1d3a5145d04fe6628d251a56113c6754111879633aa084c2e903b615ca073c62705b1034e1818d7d041a0ee2060c3310177551c35890cc815342e40c24095950a319463989f707ea2bda039c0d31af9014e41d813f0455011e9d18439276e0982012c1611afa10643958001004a05cc77f403b908e21247ad40259e2e106478c4017804a005c0dc926d00f644ec001801b035a204a012d475004a005c02381b125ce14f4955852b03ce0634060934700760b22023c025002e14ac02382bf002e009429580470a8254fc9a38499092a014a023c017004a14ac2a0843700e601e402381e480e7005c012852b0a8206c40c3953f086e01cc04a89a929a102561738003217101ce2a0806305523614029c43107a1011e2c49346808701bc1f581111d620c340e784f8804b005c01291df0c061254a9f4025802e009430184d501ce54fa012c0170c66010c00b8025008e014c18a83ea80a701bc19f849705d200ec0394047802e14ac21685411d2e011c6ca94d0808f150474b953f00a606c47588ecf00061c8c7a59519008e481a037c5410a860faa012c043002e009474b8095061a01bc27c40959d2e010c86583ea8087010c0128017012a0cfc0d892e7082d025600b852b092e018c0d8953f05520b74a8c842d0d6602a4023c2c90be650ea021c017039a005c012944f1d2e010c0a185470e8616cc04a40438672005c012944f1d2e3b3c03185470d661d0c00493a305ce000c33d86750cf20b4c0b78043257a103432992bf1df616d2021c5472746010c0c192c30cc1010e8ee88390305009629e8017804a005c29c8428802f009400b80bb008e13d474b804281f74a9c0844043804a02ec021801701f6071c21694d081f7009405d804709ea010c00b84c700e71d0ca6840478176010c02a8017004a01cc27c84df085a3a5c1f740438176005c0218339004a011c173867505a607c40fc8539019a0e541ff86bc808f011c01240bb802e009429c84fd09fe137c74b80bb0011038652b8d788177152c0dd409583be0022039c539004901be26f8055085a0fba032cb6f1962046404e401780ca005c03981d90011005e0128065006601cc0ec81c5037e02ec758853f002e13e4339943926924e843f04017804a019403981d901763ac429f8043067e037c0df81d106720b4c191850d09e605fc40781c30932005c33f86a30ff21ffc3df87370f9a11ec07d80e100de0a8c04a406f844a089c0f6806f145103ee27993848177009407d80250a7210c405d41df880e4e8a039c04300ca0074019843a80cb01940ef800880cb00940218065086e01cc02a82db2652077c032807300aa010c0f18025067213d40bf89a904d207fc9c380958a9a02520ffc02500e6010c21b806500aa077c0bf82e103c618849ce848080e701cc012804300ca07fc9a487e1067207e429c9553019907fe021833903fe007c21182e683ff010c21b8e7900ca0ce401a83ad03d704541734073804a010c19c8065067e077c06f817f05ce07ac02981f103f203341cd84f700de503403980d283e31c7408a41eb886e0b9c23a8003067239e419f83b502d604540fc80cd07360b2427b806f281a034e06982030771077e032802500860f541f484370876162416d932902ff009427a86b282e3155c048406582e201940124171808610dc01281f10036007c0b884fb023a13fa0b8c043004a10dc0f881e1004a14e42188123801202ee2a58090802f010c1918387002e04da021c4b70085026e26a8090808705c404d80250086183c7a5409b8086009484c80bb00aa026c0bf812303bd02ee012909900861db40de85b3101e02ec2038009012250fc2e141df901e53420dec6151e95010e02181719d360b8c33a867b040210f477d839c813b002c5488bcf160632dc116815d1f05010e04d909902fe009404e80550246010a04ed09901760274012853902e23cbc339867709be3a5ca1c840b0012024495e85c282e3027404d802502e2142c00441718a7205c474b85b282e305c40ddc407012105c60f58170813b026c012809d00aa14e484c82e502fe113401d86b307aa188a0bfcdd1002905de1958a38828b28ec2ea8a2e82470f542b940f38a9603c6206809081370ba4012809b1e9609a41ce926b0b8503be35f82de8137076c0ea81dd004a027404d862102224e741f782db05060eb4183409d804a026c35881bb09f9))))) (q (q (q (ReplayFast.packedGroup 6 0x74419182250cfe070c24582b120761534029418d88f215a435186bf031a1fe40c283e903be1e6407e810b02ba329c19f8b0c81cf0fec1728341070e0b9c9c381d1064602f49ff82a9025209f409b835b02d211ec23e8477035a089445e85131346178455180e717c911f64cd8a3513a226fc51380e7135908960d6822508fe11f42e58b2888ff172c55c447d8216172c0008093197d11ee33484150d0e1a245c4447788ee336213ec27d08f31afc128427d802615a435187f90fee1e643d787530d7e0a5c23c827d144a1194500447981fa11d41188abb08ca2a3a23acce708ca329a154c3fb05ca0c8c1a080bd05ce4ffc0f081d9002e4e1c30884750c7645849bf80370062117c8f8812502d611fc35b867f0552268c45d82510bc21afc17181ad0a2611dc5518cb117ca0f8e0f6815d0126391a154d3ff270e074415482e3035a089423b8bff157e03840ae810b1db10b8e501899b13a226fc51382e3135908960d68477044a2b345948ad7149e2c5c0f6811902ba3e02112c4791546298455c8a5b054e0b340f68119044a0f8c17d4479821608c415380010f3a024c39b8cbf110e2dba23bcb911a2a33d4555802783da046401342a98ad21a8c3fc87f70f321ebc3a986bf052f0a5c5078a25139e1cf44cc42978ad203f414b8ccf04622a8214bc4dd055214d40ae8a59052e2ada07eccf319ae03f455444758c222bfc8b49221087f479c1d043fb85ca0d0400b83458a723d2c21f83fb0a4602dc33982f306fa1af407c859480bb01740e686710689119e86685b288b70ddc361817e884f00e4a60817f283a1b0c2138b53189e2ec4629867f059a07b42e588b0889f111415b444d864e1b0c0708b2f1f8e34b21c5cba51a0e34b4675838b059a1364345855f2659111e349842782520cbc0b4817f084e111c21444279346109a223c6c314e627945a98c391882314c0ae8908887b18e478f947704760e121a4c6c30691017e02f83490d862ffc5d28d0729d634b46758111059a1a2ca57434996a6307c61c8bb11882314c6638c2d0d160d2221dc69328ee0e4c2da42bf857e1e4221cc54d24ca061a0bec15d02f910de4c98a2912762852218c44523f105ce0b98a3a8673349410e8338864f1b0c5d28327147510be51a8a3b071e28721e9c61908e2126a0fec2d308ea07f41e9441b88363122214cbb10d862ffa185cd2b1a0e2ffc6758d25174a0e2c26c830a87172afc5ff808d174a111c68d40e7859a0574073419fa83a13b20a1c24502fe0e2c1da81431eda2fe46278ab919ca34542f0823682ff315455f94eb1476067c0bf43b58f8a1e7c36183b4871709141c585bf17f2313c6728d150bc208dc51a43b593ca10a41da442b98a62af45fe8d1919d208dc51c442994e627940858c2c884f2b3456b8a4f161e2b944d68b1d06ce0652211c53d05ca42e4a2c4415882a2fe20d2cbf91572340468a8b9f197e069459441c9870a0722210cbf91572345443e8b9e82230444662441d859a0e3a20dcbf306ce2e6210ec21d1a45106665d8d2317e62acc5cc8d0f1646069467d44159572340468a8cbf03462ca21ffcce50ac2060a1fac97b10ca231444289170946254a1f8c3950d860d6a1d7d37f075e00da1f4caa915322a3ca428ab0848b33ec51782450a26337a1eec81b102a39ec40e43d593a22fe45e78bdb17e629842398bfe828728ec0a18a3486ef0ddc4f243d3a6ee12ec43288c51cf622a21dec72b0d8e00021dbc9bf13a20b341d2430b859a0c2a06ccae516a6313c60f8bb101b23104629868906e10ed661c930718590eb62bf910b0aba34a21d2c9bf140628d450e8a110d12157426c902e873f103402341fd83fa11f41db42bd8686017415e86710ef90e760008d35025a38c20b8c53902e213fa1cacae514e62d4c60f8c39176231040d28c5287172ae42df8ab286ef2b945398c1f07ea30b21bac3dd19f50d8e3618c4e86b734b46628ba51a0e2cbc55f8d1b034a2ffa1abc62711310cfe0498e5a867328bc66f8cfb1a46144c66f8d0f1a3e495c79c944c866b0c3c182432fa3ba49dc35e43178a26280a038c0c510ca210c472888512f625fc31f8070820b041404a424f8482488412743159606293c5948473161d0c1e3618a7313ca313c60f847318590bfe3618c1e85c7024c17142f18d822772177cd531e2236440968f9484133aac6a382091d1d0b8e0ae8e4e80db0ecc036418f8cf619d438d818e85bb1ad42358604828f1a0c3408147199632b4a428cf6839b017423581cc853b0dac14e40b3927e146441f40a3997a33fc0598ce280cf1afc36080a300ce0e3213dc6c104f60e32150c28309d20a8216cc6c10d7e179c60e8c3f1856313416684db0796406201ec6bf00790a8601c82a107190afe31c869307261af215ec2172a6a00cc23542b5871a1b0415a86bf175d0ad62b486bf16a230fc62685c1186e0b3426e855d27164ee2154cbd903be13aa150c6bf01461b0403382ff0b810a6e2ae820e850f1afc5ce427b8d7e09ea141c6c10d7e278c28f8c2a84f7170403342758a3e136c9c6422b899a148c29c822a829f0f2c9ed814e80c31ac4030427180760504096800a84c32fac5ed873317c9094628494ea828b14e41544007828a266c51d89e5000e26b2124cbff157e2e9451d8ceb032a346a122ca2f19be343c5f98ab3046e) (ReplayFast.packedGroup 6 0x10ba069c1b7074a034c0e9831481a753a40df8faf290a52d2055c00b01060054035867b0cea3e4405580d30bf60b4c1238569002a005c33d84a105960c8c170841d00261a8c3fc87f70f7e1e6407b8101082a508c366855f291d04060e990151e1e088c55a8d110462338207bc0ff01ee2c2207fc29d01fe136c3668101046228ac2b08a2882030f6455740ff943e042c55240f799a6328c54b8cc917a6068c66d40d38156020c00a801700160b4c33d84a104f902ae2b48083002a005c00582d30cf61284035867505960c9405580bb8962133c16a86750cf60ba428085b305621c5a055c1b7064602ac35f818504a24ee43fc87bf0f3203f4051855d202a09d458640ab87221afc0c28cb919ba34345908ab117e2024c0be4083810607bc055806b00720ad4141800b015600e404186750cf64ca42a681fc8157203c041c06b010600e420c8395025e0b94152838703a603dc1024083801601ac33d8325068202ac15a8083050502ae055806b00160c9409f40ab868201ac005867b010714e499484fd05d2119c02a8dde80d702f405d800b010619d400a80ab05c212a408082d5002e0b4c20485f70cf63e4478a80d306b605dc03581a508fa143445d89a302760cac0f682a7242243a2035c0d30176002c0418017002a17dc1ad867b05aa0b4c2048f1501564ffc33a82e109520d5408081d11f220dc40bb94e908f6069423e8561044a0cac1fd8b41054e01aa069c083002a002c00b867b05aa0b4c2048f15017617dc13e40bb8016020c00a82d5002e0b4c204876c8157002c16a8083002e0b4c00a84090cf2163a041c0bd00160b540b580ab05c24ffc041803907ea0e5419883270176109c37c85f706d6151c2958eb2810702ac9ff800b05c20b540b5867b0cea3e4419286111e961acc04186bf0d82034c53883330aa60c0a055c00b0cf203fc01c818f07ea0e542fb8617064e164411380ab06d5063e00580ff04b2109a07fc6790c22063c07f425984b200e41fa822702a109669ae822701fd036e58780db04b232a2172c0391746314c1728abc82ef005c0a98177022d01ae03581a484fb03bc13e40e781ce2a6a041c083064f04bc572408385820f140418429064e307c5a98c4f07c631021e2c3c5183e29cc5a98e87189d0f1615286c31d3e33140498abe86730ce4517420597f229845e782051761067e983819f079632c21d6c1d3078a0eb220ec9a311760e442f085b7143208b40e981ed2165105657d8381160d099e3df87af082a3f3c1338b24882b2c7c57e8b191aae2c4a1ffc1ed08ca024c74643fb959a2ca456b820f0f9612ba0e3d4e908fa074c15381bf038e03dc53043c5a02a20d219ccab31a1e2fcc1ba833880ef04640f68076827f13a409f43878b8a0692172c2e517f902ae30b953b2a4e07e4055436b95562a445518a611572296c55e94e908ca1a1c1b540ab825e0a9407380ab070e0b3417293bb10f210521c3cb6516de2e245c88ba3078a143c29742e59a320d1c69440ab97f22d045f58bcf17fa07b4232809321d602ac74642b5988231245728b53189e30e45d88c5509ba074c20e42838d860c2a09fc283056904be5668b2915ae293c1a38b1c81cf33645be8ce5068e2f6a069c6bf15c61b042f3828314e23074626809303da3a3a02ecaab157a355c551400b80ba002a044ca3b0b9628d202ec0890056006404380bf26ee21d40fc81b523ea0d0409780d31029002e17282e70682005c1fd80e7001604fc02e437188ee289a02ec21502d604942d9938703a207bc26693ff00ba1e1ca968419037611bc23b94e906e20e1c23d809d0abe52d42e2846517f22e7c1b78b28870f17146944371837611dca7481ad08320dc404e94b52906053c2f04371835a11dc20c8d291986053ca42434f949e530c53042a987fe33a209bcb911a2a2fac58e8d1903da08b4873400b8682005c191813f042a16cc092856903a207bc26693ff00ba004c23787870016268c45d83910bc2281c2db8a19059a157c7b6822d0f7a1d743ea86cd069e14b43b4400b802615a435187f90f7e1e6409b800b09b60aa411882231e1e27f451489b9134e0dc44e542a989b6004c35187f90f32120c3df8a4305523c3c52e8a89155a0dc452a436b8ac20dba154c013155e0e04546400b85523c3ca46800b19450aa608b8ca507be002a09bc0130d461fe43df82a9026e088c50f923513f504de00986a30ff21e643df82a906d6042c27783bf026d0dae5528381150d04de01d8136855333547878cd2827f0d0400b861707564c5209bcca106d632aa073c3fb05ca0d0400b838705ce4e1c0e8832301ce08540db812502d604fc407853b0986063409b83e905521434182931b0da10fa65ff8d1b157e038419cc15d1f1d0aa60db847d08ee53a40df81c71566293c53082a701ed071e118810b0f3a0ce43e181c6837f2f6c5be8ce519a2107466f418d88f215a435187f90d7e1e640c681bf145a047c51b41bf837e08c407e418d9576047c558413f85ce039c10a816b024a06dc1fd938703a20b9419193ff031a04fc45d82510bc2053c50889d1143a28bca0e841c829f11dc0d694e90a2633ec5518cb10aba042c0a7413f85ca0c8c17381d107f6039c0db821502d64ffc0c681250b660d0419f81ad05520fa4085813e867f0edc51742a9a7fe138c0b58017270e)) (q (ReplayFast.packedGroup 6 0xd04a79813708521b0c09fcae518a60a9c1169112826f075c1ad40a38146002a099c00b0a72028c01c8101802e005407fc52301b70e5c0cd40a38ad618e421d863902b251dc29c8017065211849cc403d866e26ba005c00b007a036c15c861b262a005a047c561112101d6009859f17ad00f603a803d01b6040400591d702ee028c04781b7027d023e051806b002e187c0ee813302060c8caa6941b011e03fc09b88bb29d61784088c5cb022104de035814f0ac205f409b8b8882fb158416694650fdd053e55c8a3502fa3452088c2cd03da158438c820f0c4e1d5407082fa81ff339467586270551028e5fc8b4114c22f945ed8bff13a212bc272895a80eb002c01e810101b6005c08891d7002615a403a814f014622ec0c686008147166419680130d461fe43cc87f7059a028c07f414f80ea002c01e810123ae004c2b4814f117606345ba414f807a040400591d7065a064203ac00b007a040406d80170222475c00985690c3e07740998323029e06440cf88bb0d461fe43cc807505562dfa0cfc19f0bc2281c26d80e6833f077430f86a30ff21ffc3cc87cd00ea0aac67784af19e506462cc86bf0ad2004c35187f70ea61fe43d7879919ae11d414b414f83ba187c00985691432045c35182cd0ff21fdc3cc8753025e0aac03a8cf0825f0b1c1ef82fa8223475c2db80130ad204440978083029e063e35f8b3e829f0cb435187f90ffe1f340a78bed1b4e2f220a7c561095e077c5e6889f17e104be5eb8bef17962fd40f98be08223004c2b4861f03ba04cc19186a30ff21ffc3cc87cd022204bc03a82ab17b904be5ec8b37095e2f52088cbd700ea2f82073c561041e1afc3fc85092771036e080803d001600e48eb80e728360b94097811101b62e7c5a08a5b16de2e442e2815d28da48d206dc55f00d6053c06d82cd031e1f0462787610841036e5fc80db17d5063e1668561041e1f043aa87b10aee31042f28a72829f2f3c5488cbf183e0d1c65b413794b62e945b78357172104be1a080c68203002c1298100822304bc5f940cf819e2fca080c00b0202002c08d81b7022204dc0a78ba4826f0d04a7981291fce038409d813721e904ee0fc93871cc904de0f68362819f06dc6918d251a3e2e6420d80cf03550446005803d0072040643a81008157186c05583a28203005c05ac523016902ae0558016804734ac68381110045034e26d84d91539020e35f8bd8807b04dc005880f027600f4041801710ea034c0db8101027f04fc0c78b7d173e296c5d28b6f117611cc4df418f80d6506c166818f0bc215743668f630f2e054c1e584e7033e280a0a9c1531421063e166806b28360edc0a9818f196e2a4465f8efd0461063e16683cb1ec6157455c88551a01054e0358ce519a20d7c1eb81ed06561b5c17d413f80d6337c5598d1f19f62e6451781ed059a256c19583750f2e1d4c17d410197ca2f6c4e8851307a9020e01e813b101e04dc041813f036e040209fc00b02a604fa080c0e7025e01aca0d830b0202053e3618b5282030b3417f83cb1ec615741b140e781ce30b2041c03d00d604dca0d813b101e2fe45f98bdb179e15742e283cb1ec610a4165813e807b04ec005880f026e15a401e801710ea034c0db814f0106040445d818d81de05e60af838102a9057e35f8b7a8203166419680a3859a1a8c3fc879902021afc0518f792951040635f87990146335c0808cce810721d400b80d30c0221d40a7801701a60cb41c880830ad21a8c3fb87530ff21e6416680bb02be08c435f8a2c82bf2ab454f84bf1325053e43a801701a6203c0af814f166e2ce459d81f31669053e19688750b6e005c0698569101e044e35186bf0ff22f646d38bcc807b04ec005880f026e00f40898153036e06341c64113827e05e401e880f026e0634089413f8276002c30a86b3101e04dc318813f00120fac2068343042e14740a78046831b15a416c41798276002c0db813f0325044e09d800b0c2a1acc4078137071a18c409f800907d6044c1a182170a3a069c0a7c2bb0e0211aa01ec00b029e054c01e415f8d7e2fc20a9c6790cea072411d877c829f04ec2f7800b0c2a1acc407813725ae00f4318813f00120fac1e3851d234e146c0c8413f8c621854266865f05660724338877d04ba0b9a09dc00b03ba4de209bc1bd001504be6878ab31a3e2e641a38c488203157423140d382f218c4055c37d0b5222e2041c6bf1a1901ae0358b890d0e2e7a035c6890d163402005c083002a005c035800b0cf619d47c882d505a61284055880f098607bc12381b701a604dc08082e903c614042d982b100a217a2080d4e905aa05ac09281b707d20ce400b832305c2054c2af847d0202074c0e38faf02623c92080cacd16521a241fd40d3815607bc077806b010602ac0f781b7101e005c00a800b05a619ec25082cb031a11e42b493b90ff21fdc3cc80d303a61afc59580f7961a173c58a40d38ad203fc05dc6bf19b902ae00580ab017601ac20c8083002a005c169867b094219d47c882d5059604940dd837129d203dc1d680d304261ef207bcb0f16062ca459680db8b8a1b62069c419075a0dac0e987c50f8e1e7c3a6823101b502ee0558083002a005c00582d30cf6128403586751f220c9405d81b705aa05ac00b82cb05c204941b8833907d253a4069850d0bc2268c0af814f03a6) (q (ReplayFast.packedGroup 6 0x2c1a0800f22b200e46ca82e9042a14f421180510b2d00e60058633001f002c0078039007e011434994f306824d1c8eb8129065e3fe4024404580fa002c01f8045001e00e402f407d8016003c01c803f0d2653cc1a0853d02523b34160832f009310a4226813f18a901161a080b1092e1504a3f81090302045201fc045068200fc0db800b001e00e4a79934723ae04a47fc82b51fce450415680e0808b00fc0db83410016003c01c94f30a7a4d1c09486231fce0384067834905d2079c1a9826d0b0500fe05e800b068204840078039018e036409d94f302521b0c0708d2b1f6a2e92007c00b001e14f4767400f857e0d040059347101e184430a862b036e0b0415094f3056a003c8a0403d86fa559a01dcad515a22b4c56784db04ad00ce196803c801b1e1c173400b801600cc006875b0c6a1d0c01d838521de02aa01dc61b01860acc14c824304e6124c32f400d801a00fc00580331ca200ec022804900fa175c1284045801a00fc01d800b0066475c02d8e51008a01f404681770146027412840a3a3ae32a418b8cb0813b157c00b805b23ae11b4a0d809d0db20bf4555810b144d02760b4809c808b2ff45ed8beb179e1b645f9400d808a002c01991d700b600fc728803b009201f42eb8d1b157e33ac6968cc502ba0032024cbff0bae2fca022c00b0066016c8eb846d007e00eca0d804900fa023400b8177008a520c0518cea808b475c6548cb71522011450140a38abe05a4a0d9483013b24bc54d8cd903060ca40ae84650c924162046c09d071501f600581690066016c8eb846d1ca200ec6918ab31a1e32ec0ae8465025228bc1ba8f8a8093506c5fe8bdb179e520c7288bf2807f002c019803b23ae016c08d80b301461434024807d007e02d468d8ba5157e341c046828c816b00cc8eb800b00b60276361809c807f002c0b48539002e036c09489431152219401f89531086057419581191f0d027604e8b52809305a42368048814700ec01991d70016016c08d846d016605a402480a300fa346c5d28abf1a0e34b4662815d09ba0b34345855f246d02ce01080b501bd028e01d803323ae002c0b4805b08da046c024807d001605a4019805b23ae11b436180a3022e296c5c88b6f16a6057423280170a46416a051c539001600cc02d91d7013a005c291812901b600ac00c80bf018a00fc42181f523ea081c05c83990585027616682ff14e630e46298c410d16157c0ae84dd246d01f629c88c5085203fc00b40499a462fcc5598d0f19760574232905c807700ec2cc803323ae002c02d8e5100760122032c0d31526137454a404980261afc26282df27721fe43df87990f5e0124089817900ca157c7e7820f264e3de481480fc80cb339c68b85c724ad016e8eb86930ad6185431c8877069a51da01dc033001614e47a586150072005c29180db007e3d2c30a8039002e148c29c80db00761afc059403b9e96185401c80170a72148c06d8019017e47d4062802b03ea081c13482008067002c0518017002a12240194035829217f2019c00b014600cc00a8017006a0ca402d803b02ee01941b2846100fa027428694eb0dea175c20c409d8492175c5f98cdf15662e646878195145d01f600a846106ca01f428688bb0dea10640dd816f013a144c36c8cf480fb0d94a0d824900fa027406a8a4f0a2a298206ac55f015a287451389d1137e1a2c82340ad821613ac3ce87c31e1e074c58e804515ad019600580a3002a005c194805b00661a4c197812902d205dc01d8035283651dcab3862502e603240d983a101ca233403e85d7013a02b4032850d13461bd40e981bb01aa144c8aa4065a906507c1df82b700c902b622f84711da603542d9823303a601cc527406588da01940dd409d855e334203eccdf15662e6467d8855145d00ee00580a3002a005c194805b0d2605a40948033065e00d405e814901ba04dc081846d015a18f40fa8177258e0b8c06481ad03660e84466803b0e3a548c289814d1afa2a8a01dc09d296a0504096803a80b7002c349813300b61af41b28033002600d435f84c505be14241f686a30ff21fdc3df8799029e01f478781d301ed01f66868a2d0462337202dc0330266028c00580350d76016a024cbf107c2012202dc63d0d2605a400a801706520cbc2548129064603240d983a101ca233435f84c500b61bd40be845707b601f499182f5027101f61b0807d0b7105f69068441056d016e28480130d461fe43d7862300b61acc089854529fd053e0098a9915622a842e78aba826700cc00580a3002a04cc09bc6bb01b904ce00a80dd0c7a02f423680130d260cbc094810303ea03240d983a1119a014c35f8a251402273c4d589bd21ca28da06ec5630d261af42da8461020604e2019c0a3006a002c017c6930c721af42b58015002e11840178033080a04e49eb40a38016028c3ad838505261a4c1c9863528161e12017c56b0d261fcc127823f012e00bc27140a3806a002c15f8039088d00d600580a30eb618d425d80dd0146002c34985390eb60e1414980c3072612ec234863502660d04a79822b035e01ec6e585b3042a070ca65803482031f8c35e40a3801614e4080800b0d26028c0998137065e05a4160834129e604a41f8815901be0fa48a0814f054e2b5a0acc523016d053e1f49141055a04fa09bc1330146002c349832f0582) (ReplayFast.packedGroup 6 0x44a28738808f004c0008695059e32cc1d980470065012e3f19500808f070c02a81e30a0a377a009c04b00020b3c34a867d21024ca42b280010d2a05a484c82cf12e6159c01985870b0a0784041903b049a151c02380990c5a0a049ff82ed012a032400984d3094e1092041c1b923ea133ca44845280fb54e49b883bb0ab101e61b993310ab1013e02791f7256d01d666386c304a101ae0eb852a8097000401982cf0d2a19f42c28402807b299c5378a6914c629b453283cf07f21b4a01ac12708b5008e0008023286e472c00082cf00460dfc34a925d02ca0c8408085368047000416782e703821a540c4802300b60004167802305ce070411d81f7006a19dc132869523ae065ca8e8285064100d6045802300020b3c17381db0d2a19f413c85ff0002497434a82cf0d7a05a407d402380021a5416780230a6e0dfca1b93a906423b0c2b589588047008c0008695065d008e8ed80010d2a0b3c01186770066070491084c08067000484c94fc80471a54ab780970c761baa005c0090816011a000c00b05a2008c00083792726374495f83ab04be54fa000c00b004600048eb800305a24e4c0e080bd101e00f2000c00b05a2008c9c98379000201ac132825d087d0006005802300d601d400082d127260a3ca309213002e374417984b902ce472c358856500620b7433e4001801601ac28680010a8a00d2000c023002e002c6e8834505a24e4c035807528c24844a95839b05460c8c1bc83592426418c92d822909721db49ff81d1077e01e4019804b011201f4000839d0256362a03ec07d0b9633140498b2e80fb32fc0498b288067014c4d68a03137e28d4019899a80f301e41d482550e921e6c35f84d1095901e602993b90d7e1fe450d81a9141d01d6005806b00460de41d0931b06f20d6400b854d0a9e1b42035c0030015017e16080cc809711fc55f40498b521b42022ccbb1a1e1194691403d85a212e4219403b8c361aec145403585a23a5c767817a8067024c11e402f983e314c2328c40804752f4005401583860b12007c35128b1002e007800b0046067400a8083001e002c011819d002a00bcaab807c805f002c011800f272e005c0ce84c323be19d4a9f84990e62115c2e9840e8047003c00592e7004600bc01e8434805f003c00593470a7a06c40254023801e002c024853d036200cc0118b4116de2e445668b89117600bc5d1822d08ca355c3d987b70fb61d9c0c385f502ae4efa017c033159a2e44005800f00922df49a386110c1e00bc5cc81b72811008e005800f002e4b9c01180f90756502a011c00b0066003c0d8853d002e4b9c0248045268e008c311803b0d26158c0a4803480770b34a0d806b0076017c03a80790ac2083c38987cb08ca12bc66240799a021ccc51a407594721ccc682405f80d6346c5138d151a320cac088403b99b233ac6728ca912c633a2011c00b0066003c0d8853d002e4b9c0248045059a506c9a38611005e06dc035803b02a6017c19a833f0046074c58e8733162d017eaab863b00be54fa011d41b004601d4a428733196101d667a838f1a29011613089d0807728bc6878cdf0e6633ea019c00b006600ec8ac80ee8077003c00580330a864bdc8ac819d002e01d401d80130a8606c40ac84c3022e0c149dc811f0ff21ebc0e98ac70b9a2b1201dc00f001600cc0ce80150106003c00580330a864bdc0099159002e130c0d88159060a4ee43fb87a30ea61fe43d7868500ea477c0ce9397007601142e6953f09321cc422b83f70a061afc6794045859a1efc03c9061025d00ee3df8013007641840224075801e002c019854325ee4e5c8ac819d002a005c009854303620564261830527721fe43d787d700ea020e01e807d8142032203ac0bb0b9a34345f38b191a120c4c685403fa8b251a40288062806700fc007801700164d1c9738049006600f41948435005e188c31a83e68067002c00793470a7a06c4019804b846a26a41358731019a4afc1be81fa806700fc01981b7057a004a019c00b001e00fc02486bf0066005c97385690a7a06c402584cd1d9e0c1420b849f06460d9435187f90fee1efc3d7875300ea173403e8117171648d45b4407d859a172417c8a21023233ba03ac75f0f7e01d403c8ac480eb01d408b906116e901d616685c905f2080c1a5404b8016003c01f80490d7e14f40d8953f030e012c0b68053030900ce2b4853d0bde01f476780330b6e01d435187f90f7e1ebc2de9061007501f65f88be3179a2f640f98bf680f32c245838b0b28460a6a02fc6710d724afc12f82c9003e43c2024c09f002d00fe0078017001600fc3498e510ac6052400a8035806a19f413f867d00724d1c0ad84e2807f002c0078017013e4d1c30880130ad2185c30f853d0362012401f8079050e017c1ae832d27721fe43d786bf1ef2344c65e94ab23a501e635f8d2680bf1afc671403f802600fc02f811702aa158445d86bf15962e3c16f822d08ca201c9dc405f80260cb40f6805f0d7e3de4073403f807e1afc653405f859a0cb400986bf1a0614449dc87f70ea60bec08c8a36807f057c64f86bf0ac2333c66b803f161901269a3861701a24d1c30b8083031e4d1c30880130c2e14f40d8832d0d7e2fec5f48be30a224ee43fc87af29565152022c6bf17f500fe23284dd06dd00e61e68121063201e417080f4801f)))) (q (q (ReplayFast.packedGroup 6 0x69a01dc3eb0196002201bc03700021a540058677032e54bc0ec804d000200f4017909908a200ea01ec001059e1a540058677000a00dc017952f03c24ffca44862d0046065c02d83f50192134c01e866b2422012201ec0010d2a0b3c1e0926d020900ee0008695001619dc0cb80370c5a0014a9793ff0046016c0b49099007654e490893710d8201240b1803c807700dc01d8617262900ee01b800b076200be002800100161a5401b951d059e18b40118677032e016c84c84d709c214e403c84ff077e018401981d1231e5344a8d832108220c8c02786bb0a66011403881bb010a00ec2c087bd0f8a1f1c920878d0e9a017404193fd012624ac01740859646348c65d8ab3043a08e40498d3880e301c42c087bd2482022c3608084811714643608443089227844c385a5138102162218449175230d42d28a6680e3409c28c82f0808b08240388045007616043de924100ba024c041cb2d163a355c58b4045808a4422038c0710d820f3c35187f90f7e160460c809314d501c63608267079e4322030c5391d2e00de005803700c201b6019806b8b6615e202dc6770d2a0b3ca8e860d0c76016c1734061806e000434a800b0cee065c00280232a3a0184033c6231e95018634a82cf0c161834030863b00b71aec17b40378002426401ac00b000a008c028803327fe00dc03a8034806f547401b40518cee14e427f80510b123d2a028c0610b190096a8e8976800b001401981d10a1a000484c82cf004a49744b9805b23ae0c8c028852b00b2186c42b4059812a019c0bf824508560ed4787405180021a540128169059e25cc0058677032e00cc27884f30a461d0c4d481b9074e01440044025800a00cc00580250b66085402c84e30b66000444786770d2a0b3c279852303720e9c004943901224c8c00c844480b300cc01282150b66002c271803327fe0004012821502d61a540058677032e001416784f30a4606e41d380090896014606f8050804b0014011802500b24f4c0354059804600140128001213202bc00580330a1a4ffc01a84df09e6138429180c1080e06e405f809b05d9009631c8afe800b00cc0e8850d0016000484c8695059e0014012925d03b6475c19180590a56026430d859d291212cca45405989e605142918f4b291202fc0dc800901ae0242012c02500da00cc00282150b66000434a800b0cee065c0119099059e138c1e984f30a460b04321824d037200248ea838302e20244242805906d201c2012c06d000200cc002821502d616cc34a800b0cee065c84c82cf27fe138c2798523032609340dc800902e200940298995130a10dc4c08987052a265a036c00b000a00cc2d98215023a4bdc01993ff000a002c33b80230efa06dc000821502d616cc34a819709c613cc291840f03720024028c171004a014ca06400580021a540058677032e00cc0e8850d09ae008c84c82cf12e602f49ff805102d201b431686171e964dbc74b859d0cc6196c8c792530aa60a8c3128083000a10ac15486df0f3a1d2c1a78d7d04220ee2041c05301061b04215899b1406287451389d10bf228d2041c9d513c2261c4ef89db011e2702036c023001600cc00082cf12e6076405e805127fe42640f0850d00da0b6c01a406d86d20fd2028c3af0ed9013633b82cf1dee04d40fb404b812a023403382450abe10aa01dcb03197e330c60f8295179d004e499806c8017000434a82cf0cfa004c01d800b0ad64e148478033001b223c8eb847103c600640288055089d002e006803b0026000416786950cfa00cc0e191d70b66078c2ba804d00a201540e7800a80770004167803b002600cc006932903a21a5433e855b2132012c92e832301061d0c31a923e810701d404f404b8076000444782cf211e004c019800d26521e1c9c281e300320134064804b09a611741e1800880970004009800d00760b3c994925d06461a5433e856b2132156c03a808c808f1cc404b403b801a004c00082cf0d2a19f42ad9099265200cc0e1804724ba076c191804b24520054a4492df005a0ecc041862d0c360ff41bd803b0641020e0e880010d2a0b3c04f80830611012e0ed85710f0e103c0008695059e020c22c800a808f16cc0f18787009a40ec005400d80020b3c34a80470a56003404e808b0396012c04486bd010a152c188830125ba0c7422b409d801a0004023852b00260b3c34a867d23ae130c04e856b270a0b9c0f1805127be0ada04ed1d700021a5416782e7101e16cc00a408b801a011c286801300020b3c34a867d0ab6008c84c803303a2070c045856b211e11bc04e925d0646027c2a28742813f0254033817f048a0ed42be409d911e0744295850d0d2a4ffc10a81e32a364b7c00c804d06460c3c04686350a9a1984151809d000a06ec1bb827124162a4465b8237179d027602981bb04461b04463814b13ba0f2c4eb408b80021a5401981c3008e0b3c33e800d0a56143400990990116027430d859d2912522a04ec04700024264009850d0066497419181d1013306dc0a1814704f5025e90882728117000434a82cf0b6608542ba951b039a0c8c045408d811a0256002817f0bae0912046c06702fe0914a0d842b03760ed42bd9061148602b4587408b836e019c0bf830704890036023852b0026000434a800d23ae0f6c9ab8032801b011c0008695059e0ecc009800c8113) (ReplayFast.packedGroup 6 0x7c0f2854b003209bc053801d818607d4066401984d64b0c0398065003226644c9898d0d92265a00cc05304e2177442c40118006005c3ad86350726202a007c3a701210036347815103320e240fa829f0e3a4f32005c67d04fe50e2003c007202e001c6e88017018a0e140148125003249b401581f9004202fc0da805307b9001e00382e10016003400b834100221a9400e8055001d0076126801b8372048a008c00700160034008801b085a094ca68401b83de0faa008c007037200341cf8008800f008c003400f876607bc1f74007801a002c003915907d600bc0168031073d001e016800d00060094013807b01da03a402b87312a6249b400d816b001e030c00e824101d6032c2868007002217442ee8aac804f00b4005800d004e07bc018c3eb01e5009e016800b001a103401384c70fc1009e206820c804b00b4005802500161d0c00691d707d60e7c2a880f0804b186c398807b057609da005c00d002e0d040128027006a015401b85b3021e078c0e280310d4e19cc005403785c2075401b86a5033a132201bc19d008500d6012800d004e005c1a082e705aa000c03786b300de098c1f584990b2d009e012800d002e0d0401381b905c200b41cf86a5049a0244019d3470aae00cc136823480674d1c2ab8235092a3612013c017068200bc1738675004e1a9a017c73100f6000c17380e901510096006801706820094a989349005a00bc02a82e100460fac08787410c421a94359848d0fc100c635284f3043d00be00680252a62005c01183eb071207e406691d7058100b60068008804b003400b8341002a1a9401681b905c20092016c0150046005c1a086a50a1a0034001802d0d960c7c398807b00ae49b406180e9003a006c1c2816b0012003c2d680810482001c0178010800f29245238a4b000e2912017c5e30ba2177468e402d801a0054013c40d0245009612681228047005c1a08525002b005c926834080272dcc173400d802e0d04009800d2499004e371887124a10036009854b0019004e0dc953102a1003600b8341001a149400b840d01221db4094815103c2077405e8013268e14f4a2c8617058211b418d840104e2038c177805300d21dac110820b02563592009d3ff08da004c4d989f113ce27b44cf898907fe27ca009c27116aa29d462b8c5f004e3162006c01706821a34094840d0a4a004c2a680bd28a6485c932856f26f216840c480150c2e5094764952f25b24d1c31292d50ab60e14006807314a6262453f8a7900ee2902006c00d00ca008c2e8805303fe260c4c28367130d008e5538ab5045e2a2a006cd7d001a107c0b04015802e0d0429280bd002e0d043469453242e15bc2d0805e802707a416880bd0781003e1de81610826003609e9023027a395c78240078792001a005d36907de13ea003c3f90d0e3582002c25b087900060068001000a4d1c44780071ba20dfc14494770c72086416b4007800a001c6ca800d0002223c21a92e700fd001e005800d0002223c002800700660854932853d06a2489c0f1802b0191001e29e86950a9216cc10a800709c649941a893568017003400293470a7a000434a82cf28d6158c30f80bd02b6002c019400d800214dc01980010d2a004c167800f001a475c2d98015042a00142a18f7f22b24b7c3218383088a15b427191d70b6600543ef84f3037209341e84013801a4e5c002400d800a00cc009853d1b2a3a5c00640138026003c0198001000a1a54167853d268e188c4d4853d0316499401881070029004e01981dd000a000434a82cf28d614f49a3858502b6002a007c0010a6e00140199347101e1854308800d842a14f4005d265001d001e10a853d0b2e499401f40058002008ca1a801323ae004c0f78013000a002c33b802300020b3c00381a1111e3b4c012802d06da0b9c2d9800c805b002c0028013000242640118677000e06844478ed3004a1a540cb816905820b3c26f87ab016e0f94a988009074e1f84a1c84910a9e1114991803b006d009630e81d7004a00a401684e2804b111421883f30de9001e009800b000e02f4036400780021a5484c800500260b3ca44800b0cee065c0b482c100461eac05b805107ca064c004926d0fc212448f2848f0a9e44340298643000e0e0c218833d006d004e005867700021a54009925d004a1d6c18084bc804b0004167803505ce074492e832312e6008c0058013004a001433b90990d2a0bac0b48197005e01d402c402f85ce07540ed84e1090214e47a58087017e008427f8269036a49d401b8053005e20fc1568820806b00d401e806d001500f60008013007a18d43168035000a426429c84ff00824974a68807d2815010600086350c5a001400590990e72022403e940b0b5d00f601e8035001601ac011800b00260094000803d006a426439c832300ea012a01ec0230016004c012803500cd00ee00480df00222694148403782c6548c40a40358002426400980af006900be7a38ead20863f64020817502621bf2009c001059e00bc17381d124ba0c8c4b98005001619dc01190990d2a00dc009803d0c365224023803b099a115201ec075013100de0008695001619dc0cb82cf05ce07540ed824b000a4264175853905b63d2ca4484ff135202fc0628269009e06d482485ba805f002c00082cf005e00dc03582e68077151c004803b1af6)) (q (ReplayFast.packedGroup 3 0x52004c2e700c607c41864003802e0d0400280070d1e000c0dc82e1201a1a3c3538033001e0022001c00505ce0b540018017000e004429e843880234d0c1a04005802e0d040038005002a158c1318010802b0b84347821f074e086a008c00505c2005c1a080070d1e403400282e1002e0d04003868f074e005400d80058046001c002805703d50016003801505ce045438e82e7002a001c00b8341022a4d04169800d002200141608407003e0064010801d014900862a582b68033005c00182bf0c46100a002c007002e0d043478015001a002417380110a9a000c16a81152682043409282d30a1a475c0028189080e) (q (ReplayFast.packedGroup 1 0xcec00b8341000e1a3c00280030072158c00a800d0025000e00b8341000a001c0018009202e1a3c170800f00aa00dc0f19323038a002a007cd5b0cee) (ReplayFast.packedGroup 0 0x4926924f0a52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35217 : (runProg 6 (evenMask 217) (s35217,get4 s35217 0) p35217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h74 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7281 u116 116),(R u1 Z4 1)⟩,⟨(R u20 Z972 20),(R Z4856 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨Z2761,Z6870,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4244,Z7447,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z4998,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5681 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z6957 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4504,(R Z7610 u116 116),(R u65 Z427 65)⟩,⟨Z1372,Z5265,Z1372,Z1372⟩,⟨Z2198,(R Z5809 u107 107),Z2198,Z2198⟩,⟨Z3415,(R Z7061 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z680,(R Z4734 u76 76),Z7770,Z680⟩,⟨(R u127 Z1594 127),(R Z5475 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6766,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3651,Z7175,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4000 u76 76),Z7301,(R u65 Z24 65)⟩,⟨(R u20 Z989 20),(R (R Z4878 u76 76) u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1826,(R Z5608 u107 107),Z1826,Z1826⟩,⟨(R u126 Z2818 126),(R Z6893 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4356,Z7475,Z288⟩,⟨(R u71 Z1175 71),(R Z5026 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1974,(R Z5709 u109 109),Z1974,Z1974⟩,⟨Z3091,Z6983,Z3091,Z3091⟩⟩,⟨⟨Z518,Z4570,Z7646,Z518⟩,⟨Z1393,Z5300,Z1393,Z1393⟩,⟨Z2262,Z5857,Z2262,Z2262⟩,⟨Z3458,(R (R Z7080 u74 74) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z775,(R Z4773 u76 76),Z7807,Z775⟩,⟨(R (R Z1656 u94 94) u128 128),Z5503,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,⟨Z3715,Z7198,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u76 76),Z7347,(R u1 Z40 1)⟩,⟨Z1070,Z4925,Z1070,Z1070⟩,⟨Z1846,(R Z5630 u109 109),Z1846,Z1846⟩,⟨Z2878,Z6912,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),Z4412,Z7506,(R u71 Z319 71)⟩,⟨(R Z1230 u84 84),Z5209,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2056 u48 48),Z5747,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7016,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z558,(R Z4614 u107 107),(R Z7695 u116 116),Z558⟩,⟨(R (R Z1445 u76 76) u84 84),Z5429,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),Z6724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7122 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z4813 u76 76),(R Z7851 u116 116),(R u65 Z843 65)⟩,⟨Z1717,Z5529,Z1717,Z1717⟩,⟨Z2668,Z6818,Z2668,Z2668⟩,⟨Z3778,(R Z7225 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,Z7399,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z4977,Z1106,Z1106⟩,⟨Z1873,Z5659,Z1873,Z1873⟩,⟨(R (R Z2929 u116 116) u128 128),Z6934,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4460,Z7568,(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),Z5243,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2119 121),Z5779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z7042 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z621,Z4686,Z7735,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),Z5450,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6748,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7153 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z910 90),(R Z4834 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1754,(R Z5555 u107 107),Z1754,Z1754⟩,⟨(R u20 Z2684 20),(R Z6846 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3823,Z7251,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7286,(R u1 Z12 1)⟩,⟨(R u20 Z976 20),(R Z4862 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1814 u103 103),Z5592,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2769 u125 125),(R Z6876 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4318,Z7456,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,(R Z5685 u109 109),Z1956,Z1956⟩,⟨(R u57 Z3033 57),Z6962,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4524 u109 109),Z7619,(R Z436 u74 74)⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨(R Z2214 u47 47),(R Z5823 u109 109),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3427,(R (R Z7066 u74 74) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u94 94),(R Z4739 u76 76),(R Z7780 u116 116),(R Z702 u94 94)⟩,⟨Z1611,(R Z5479 u107 107),Z1611,Z1611⟩,⟨Z2605,Z6772,Z2605,Z2605⟩,⟨Z3670,Z7179,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u76 76),Z7308,(R u65 Z28 65)⟩,⟨Z1023,(R Z4889 u76 76),Z1023,Z1023⟩,⟨Z1830,Z5613,Z1830,Z1830⟩,⟨Z2848,(R Z6897 u74 74),Z2848,Z2848⟩⟩,⟨⟨Z296,Z4364,(R Z7481 u116 116),Z296⟩,⟨Z1197,(R Z5033 u109 109),Z1197,Z1197⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6987,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4578,Z7661,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1401,Z5305,Z1401,Z1401⟩,⟨(R u112 Z2285 112),Z5864,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3472,(R Z7096 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R Z783 u48 48),(R Z4780 u76 76),(R Z7817 u116 116),(R Z783 u48 48)⟩,⟨(R u1 Z1663 1),(R Z5512 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6802,Z2652,Z2652⟩,⟨Z3721,Z7204,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,Z7356,(R u1 Z44 1)⟩,⟨Z1075,Z4931,Z1075,Z1075⟩,⟨Z1853,Z5641,Z1853,Z1853⟩,⟨(R u64 Z2886 64),Z6920,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4424,Z7513,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R Z1234 u84 84),Z5218,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 Z2071 112),(R Z5755 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3319,Z7022,Z3319,Z3319⟩⟩,⟨⟨Z562,(R Z4631 u109 109),Z7706,Z562⟩,⟨Z1464,(R Z5434 u107 107),Z1464,Z1464⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6729 u116 116),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3530,(R Z7127 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5537,Z1726,Z1726⟩,⟨Z2672,Z6825,Z2672,Z2672⟩,⟨Z3784,Z7232,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,Z4200,Z7416,Z141⟩,⟨Z1115,(R Z4983 u109 109),Z1115,Z1115⟩,⟨Z1894,(R Z5664 u109 109),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6938,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4472,Z7578,(R u71 Z365 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5248,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5784,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R Z7046 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4696,Z7742,(R (R Z649 u79 79) u109 109)⟩,⟨Z1555,(R Z5456 u109 109),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7158 u74 74),Z3608,Z3608⟩⟩,⟨⟨(R u20 Z919 20),(R Z4839 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1758,(R Z5563 u109 109),Z1758,Z1758⟩,⟨Z2719,(R Z6854 u116 116),Z2719,Z2719⟩,⟨Z3833,Z7258,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3966,Z7293,(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R Z4866 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R Z6885 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z265,Z4332,Z7463,Z265⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z6969 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4540,(R Z7628 u116 116),(R Z466 u26 26)⟩,⟨Z1384,(R (R Z5277 u107 107) u109 109),Z1384,Z1384⟩,⟨Z2245,(R Z5828 u109 109),Z2245,Z2245⟩,⟨Z3439,(R Z7071 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4743 u76 76) u109 109),Z7787,(R u7 Z710 7)⟩,⟨Z1623,(R Z5486 u109 109),Z1623,Z1623⟩,⟨(R Z2611 u122 122),Z6782,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,Z7189,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u76 76) u109 109),Z7320,(R u65 Z32 65)⟩,⟨Z1041,(R Z4894 u76 76),Z1041,Z1041⟩,⟨Z1834,(R Z5619 u107 107),Z1834,Z1834⟩,⟨(R u127 Z2853 127),Z6902,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4384,(R Z7488 u116 116),(R u7 Z304 7)⟩,⟨Z1210,Z5044,Z1210,Z1210⟩,⟨(R u7 Z1996 7),(R Z5723 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),Z6995,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,(R (R Z4590 u107 107) u109 109),Z7673,Z550⟩,⟨(R u20 Z1411 20),Z5418,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6714,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3503,(R (R Z7105 u74 74) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u112 Z800 112),(R Z4800 u76 76),Z7823,(R u112 Z800 112)⟩,⟨(R u65 Z1694 65),Z5519,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6808,Z2659,Z2659⟩,⟨Z3737,Z7215,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,Z7366,(R u65 Z67 65)⟩,⟨Z1082,Z4953,Z1082,Z1082⟩,⟨Z1862,Z5647,Z1862,Z1862⟩,⟨Z2897,Z6924,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4434 u107 107),Z7525,(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5227 u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2075,(R Z5759 u107 107),Z2075,Z2075⟩,⟨Z3328,(R Z7029 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z566,(R Z4642 u109 109),(R Z7716 u116 116),Z566⟩,⟨(R Z1473 u61 61),Z5440,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2491 112),(R Z6735 u74 74),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3551,(R Z7137 u74 74),Z3551,Z3551⟩⟩,⟨⟨Z864,(R Z4824 u76 76),Z864,Z864⟩,⟨Z1743,(R Z5542 u107 107),Z1743,Z1743⟩,⟨(R u20 Z2676 20),Z6833,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3793,Z7241,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z163,Z4212,Z7428,Z163⟩,⟨(R Z1124 u94 94),Z4988,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1923 u103 103) u109 109),Z5669,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u121 Z2955 121),Z6942,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4480 u107 107),Z7591,(R u71 Z369 71)⟩,⟨Z1349,Z5253,Z1349,Z1349⟩,⟨Z2163,(R (R Z5792 u107 107) u109 109),Z2163,Z2163⟩,⟨Z3382,(R (R Z7051 u74 74) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4702,Z7749,Z653⟩,⟨(R Z1578 u63 63),(R Z5464 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2550 121),Z6757,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z7163 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z958,(R Z4844 u76 76),Z958,Z958⟩,⟨Z1762,Z5574,Z1762,Z1762⟩,⟨(R (R Z2741 u54 54) u61 61),Z6859,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R Z7263 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3990 u76 76),Z7297,(R u65 Z20 65)⟩,⟨(R u20 Z985 20),(R (R Z4872 u76 76) u107 107),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨(R u126 Z2812 126),(R Z6889 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z270,Z4352,Z7470,Z270⟩,⟨(R u71 Z1169 71),Z5018,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,Z5702,Z1969,Z1969⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨Z503,(R Z4554 u107 107),Z7637,Z503⟩,⟨Z1389,(R Z5286 u109 109),Z1389,Z1389⟩,⟨Z2252,(R Z5833 u109 109),Z2252,Z2252⟩,⟨Z3446,(R Z7075 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4748 u76 76),Z7799,(R u7 Z722 7)⟩,⟨Z1640,Z5497,Z1640,Z1640⟩,⟨Z2619,Z6788,Z2619,Z2619⟩,⟨Z3708,Z7193,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u76 76),Z7332,(R u1 Z36 1)⟩,⟨Z1049,(R Z4899 u76 76),Z1049,Z1049⟩,⟨Z1838,(R Z5623 u107 107),Z1838,Z1838⟩,⟨(R u127 Z2862 127),Z6906,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4403,Z7495,(R u7 Z315 7)⟩,⟨Z1223,Z5049,Z1223,Z1223⟩,⟨(R Z2052 u48 48),Z5740,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7003,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z554,(R Z4603 u107 107),(R Z7683 u116 116),Z554⟩,⟨(R u90 Z1421 90),(R Z5422 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6719,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3517,(R Z7114 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z4807 u76 76),(R Z7835 u116 116),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5524 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6813,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,Z7219,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4092 u109 109),Z7383,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4963,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),(R Z5654 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2920,Z6928,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z341 7),Z4450,Z7547,(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z5235,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z5766 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,(R Z7037 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z602,Z4676,Z7722,Z602⟩,⟨Z1490,(R Z5445 u107 107),Z1490,Z1490⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6742 u74 74),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3577,(R (R Z7143 u74 74) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4829 u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1750,Z5548,Z1750,Z1750⟩,⟨Z2680,Z6841,Z2680,Z2680⟩,⟨Z3805,(R Z7246 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4232,Z7439,(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z4993 u107 107),Z1129,Z1129⟩,⟨Z1931,(R Z5675 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6948,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,Z7599,(R u1 Z389 1)⟩,⟨Z1364,Z5258,Z1364,Z1364⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5804 u107 107),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3388,(R Z7056 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4714,(R Z7757 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1583 127),Z5469,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩,⟨Z3644,(R Z7169 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R Z967 u84 84),(R Z4849 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨Z2749,Z6865,Z2749,Z2749⟩,⟨Z3859,Z7274,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7282,(R u1 Z5 1)⟩,⟨(R u20 Z973 20),(R Z4857 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1790,Z5588,Z1790,Z1790⟩,⟨Z2764,(R Z6872 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,Z7449,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z4999,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z5682 u109 109),Z1951,Z1951⟩,⟨(R u57 Z3021 57),Z6959,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,Z7613,(R u65 Z428 65)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R Z2210 u47 47),(R Z5811 u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,(R Z7062 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z693,(R Z4736 u76 76),(R Z7774 u116 116),Z693⟩,⟨(R u127 Z1597 127),(R Z5476 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2592,Z6767,Z2592,Z2592⟩,⟨Z3653,Z7176,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),Z7302,(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R (R Z4879 u76 76) u109 109),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1827,(R Z5609 u109 109),Z1827,Z1827⟩,⟨Z2821,(R Z6894 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z289,Z4358,(R Z7477 u116 116),Z289⟩,⟨Z1182,(R Z5027 u107 107),Z1182,Z1182⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨(R Z3095 u58 58),Z6984,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z519,Z4571,(R Z7650 u116 116),Z519⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R u112 Z2279 112),Z5858,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3469,(R Z7089 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z779,(R Z4774 u76 76),Z7808,Z779⟩,⟨(R Z1657 u128 128),Z5504,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2634,Z6795,Z2634,Z2634⟩,⟨Z3716,(R Z7200 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u76 76),(R Z7351 u116 116),(R u1 Z41 1)⟩,⟨Z1072,Z4926,Z1072,Z1072⟩,⟨Z1848,Z5638,Z1848,Z1848⟩,⟨(R u64 Z2883 64),(R Z6915 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4414,Z7508,(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),Z5210,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 Z2067 112),Z5748,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7017,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z559,(R Z4616 u107 107),Z7698,Z559⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,(R Z7123 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z5530,Z1718,Z1718⟩,⟨Z2669,Z6820,Z2669,Z2669⟩,⟨Z3780,Z7226,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,Z7405,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z4979,Z1108,Z1108⟩,⟨Z1876,Z5660,Z1876,Z1876⟩,⟨(R (R Z2930 u116 116) u128 128),Z6935,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4462,Z7569,(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5244,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5780,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3359,(R Z7043 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z625,Z4688,Z7737,Z625⟩,⟨(R Z1499 u125 125),Z5451,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7154 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R Z913 u84 84),(R Z4835 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5556 u107 107),Z1755,Z1755⟩,⟨(R u20 Z2685 20),Z6849,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3824,Z7252,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7288 u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z977 20),(R Z4863 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1815 u107 107),Z5593,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2770 u125 125),(R Z6879 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4320,Z7457,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6964,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z453,Z4532,(R Z7621 u116 116),Z453⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨(R Z2215 u47 47),(R Z5824 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3428,(R Z7068 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4740 u76 76),Z7782,(R (R Z703 u74 74) u94 94)⟩,⟨Z1612,(R Z5482 u109 109),Z1612,Z1612⟩,⟨(R (R Z2607 u116 116) u122 122),Z6773,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3675,Z7182,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4010 u76 76),Z7309,(R u65 Z29 65)⟩,⟨Z1024,(R Z4890 u76 76),Z1024,Z1024⟩,⟨Z1831,Z5614,Z1831,Z1831⟩,⟨(R Z2850 u63 63),(R (R Z6899 u74 74) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z297,Z4372,Z7482,Z297⟩,⟨(R u20 Z1199 20),(R Z5034 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1987 7),(R (R Z5717 u107 107) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6988,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z547,Z4580,(R Z7665 u116 116),Z547⟩,⟨(R u20 Z1402 20),Z5307,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5866,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3473,(R Z7098 u74 74),Z3473,Z3473⟩⟩,⟨⟨(R Z784 u48 48),(R Z4781 u76 76),Z7819,(R Z784 u48 48)⟩,⟨(R u1 Z1672 1),Z5515,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z6804 u116 116),Z2655,Z2655⟩,⟨Z3722,Z7209,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,Z7357,(R u65 Z62 65)⟩,⟨Z1076,Z4932,Z1076,Z1076⟩,⟨Z1855,Z5643,Z1855,Z1855⟩,⟨Z2888,Z6921,Z2888,Z2888⟩⟩,⟨⟨Z334,Z4426,Z7516,Z334⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨Z2072,(R Z5756 u107 107),Z2072,Z2072⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩,⟨⟨Z563,(R Z4636 u109 109),Z7708,Z563⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6731 u74 74),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3531,(R Z7131 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R Z4820 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5538,Z1729,Z1729⟩,⟨(R u20 Z2673 20),Z6829,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3786,Z7234,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4206,Z7417,(R u20 Z158 20)⟩,⟨Z1118,Z4985,Z1118,Z1118⟩,⟨(R (R Z1919 u103 103) u109 109),Z5666,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4474,Z7582,(R u71 Z366 71)⟩,⟨Z1341,(R Z5249 u107 107),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z5786,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,(R Z7047 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),Z4698,Z7743,(R Z650 u109 109)⟩,⟨Z1556,Z5460,Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z6754,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7159 u74 74),Z3609,Z3609⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4840 u76 76) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1759,(R Z5564 u109 109),Z1759,Z1759⟩,⟨Z2735,Z6856,Z2735,Z2735⟩,⟨Z3835,Z7259,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3974 u76 76),Z7294,(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨(R u126 Z2806 126),(R Z6886 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z267,(R Z4340 u109 109),Z7464,Z267⟩,⟨(R u71 Z1163 71),(R Z5012 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,Z5698,Z1965,Z1965⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6971,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z493,Z4544,Z7633,Z493⟩,⟨Z1385,(R Z5279 u107 107),Z1385,Z1385⟩,⟨Z2246,(R Z5829 u109 109),Z2246,Z2246⟩,⟨Z3441,(R Z7072 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R Z7789 u116 116),(R u7 Z713 7)⟩,⟨(R Z1627 u30 30),Z5494,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6783,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3691,Z7190,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u76 76),Z7323,(R u65 Z33 65)⟩,⟨Z1044,(R Z4895 u76 76),Z1044,Z1044⟩,⟨Z1835,(R Z5620 u107 107),Z1835,Z1835⟩,⟨Z2855,Z6903,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R Z4388 u107 107),Z7489,(R u7 Z305 7)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨Z2030,(R Z5726 u109 109),Z2030,Z2030⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6997,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4592 u107 107) u109 109),Z7674,Z551⟩,⟨(R u20 Z1412 20),Z5419,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6715,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3505,(R Z7107 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u112 Z804 112),(R Z4801 u76 76),(R Z7825 u116 116),(R u112 Z804 112)⟩,⟨(R u65 Z1695 65),Z5521,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6809,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3738,Z7216,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,Z7370,(R u65 Z68 65)⟩,⟨Z1088,Z4954,Z1088,Z1088⟩,⟨(R Z1865 u116 116),Z5648,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2907,Z6925,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z338 7),(R Z4440 u109 109),(R Z7529 u116 116),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5229,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 Z2076 112),(R Z5762 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3333,Z7030,Z3333,Z3333⟩⟩,⟨⟨Z569,(R Z4644 u109 109),Z7718,Z569⟩,⟨Z1484,Z5441,Z1484,Z1484⟩,⟨(R u112 Z2493 112),(R Z6737 u74 74),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3572,(R Z7139 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z877 20),(R Z4826 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1744,Z5545,Z1744,Z1744⟩,⟨Z2677,Z6835,Z2677,Z2677⟩,⟨Z3799,Z7242,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4216,Z7429,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z4989,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z6944 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4484 u109 109),Z7593,(R u71 Z370 71)⟩,⟨Z1358,Z5254,Z1358,Z1358⟩,⟨Z2164,(R (R Z5793 u107 107) u109 109),Z2164,Z2164⟩,⟨Z3384,(R Z7052 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z654,Z4703,Z7750,Z654⟩,⟨(R Z1579 u63 63),(R Z5465 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),Z6758,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,(R (R Z7165 u74 74) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z961,(R Z4845 u76 76),Z961,Z961⟩,⟨Z1763,Z5575,Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6861 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3841,Z7266,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3992 u76 76),Z7298,(R u65 Z21 65)⟩,⟨(R u20 Z986 20),(R (R Z4873 u76 76) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1823,Z5604,Z1823,Z1823⟩,⟨(R u126 Z2813 126),(R Z6890 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z271,Z4353,(R Z7472 u116 116),Z271⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1971,Z5703,Z1971,Z1971⟩,⟨(R u64 Z3076 64),Z6978,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z514,(R Z4558 u109 109),Z7639,Z514⟩,⟨Z1390,(R Z5288 u109 109),Z1390,Z1390⟩,⟨Z2256,(R Z5835 u109 109),Z2256,Z2256⟩,⟨Z3447,(R Z7076 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4749 u76 76),(R Z7801 u116 116),Z758⟩,⟨Z1649,Z5499,Z1649,Z1649⟩,⟨Z2620,Z6789,Z2620,Z2620⟩,⟨Z3710,Z7195,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4036 u76 76),Z7333,(R u1 Z37 1)⟩,⟨Z1053,(R Z4901 u76 76),Z1053,Z1053⟩,⟨Z1843,(R Z5626 u109 109),Z1843,Z1843⟩,⟨(R u127 Z2866 127),Z6907,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4404,(R Z7499 u116 116),(R u7 Z316 7)⟩,⟨Z1224,Z5051,Z1224,Z1224⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7004,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z555,(R Z4604 u107 107),Z7688,Z555⟩,⟨(R u90 Z1424 90),Z5426,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6720,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3519,(R Z7119 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4809 u76 76),(R Z7838 u116 116),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z6814,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,Z7221,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,Z7384,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4964,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),(R Z5655 u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6930 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4451,(R Z7555 u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5236,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7038 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z605,Z4680,Z7723,Z605⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5446 u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,(R Z6743 u74 74),Z2507,Z2507⟩,⟨Z3579,(R Z7146 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4830 u76 76) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1751,Z5549,Z1751,Z1751⟩,⟨(R u20 Z2681 20),Z6842,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3806,Z7248,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4235,Z7440,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z4994 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z5676 u107 107),Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4496,Z7601,(R u1 Z392 1)⟩,⟨Z1365,(R Z5260 u109 109),Z1365,Z1365⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5805 u107 107),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3390,(R Z7058 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4716,(R Z7761 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1586 127),Z5470,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6763,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,(R (R Z7172 u74 74) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4851 u76 76) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1776,Z5581,Z1776,Z1776⟩,⟨Z2755,(R Z6867 u116 116),Z2755,Z2755⟩,⟨Z3860,(R Z7276 u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z7283,(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R (R Z4859 u76 76) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1794,(R Z5589 u107 107),Z1794,Z1794⟩,⟨(R Z2766 u125 125),Z6873,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R Z7451 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,(R Z5683 u109 109),Z1953,Z1953⟩,⟨(R u57 Z3022 57),Z6960,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4508,Z7614,(R u65 Z430 65)⟩,⟨Z1375,(R Z5268 u107 107),Z1375,Z1375⟩,⟨(R Z2212 u47 47),(R Z5812 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3424,(R Z7063 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4737 u76 76),Z7776,(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1600 u79 79),(R Z5477 u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2593,Z6769,Z2593,Z2593⟩,⟨Z3656,Z7177,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4004 u76 76),Z7303,(R u65 Z26 65)⟩,⟨(R u20 Z992 20),(R (R Z4880 u76 76) u109 109),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨Z2825,(R Z6895 u74 74),Z2825,Z2825⟩⟩,⟨⟨Z294,Z4360,Z7478,Z294⟩,⟨(R u20 Z1193 20),(R Z5030 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1976,Z5713,Z1976,Z1976⟩,⟨Z3107,Z6985,Z3107,Z3107⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4574,Z7654,(R (R Z540 u76 76) u79 79)⟩,⟨(R u20 Z1399 20),Z5303,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 Z2280 112),Z5860,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3470,(R (R Z7093 u74 74) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4775 u76 76) u107 107),(R Z7810 u116 116),(R Z780 u48 48)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5506,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2635,Z6796,Z2635,Z2635⟩,⟨Z3718,Z7202,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,Z7353,(R u1 Z42 1)⟩,⟨Z1073,Z4927,Z1073,Z1073⟩,⟨Z1849,Z5639,Z1849,Z1849⟩,⟨Z2884,Z6918,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z325 71),Z4416,(R Z7510 u116 116),(R u71 Z325 71)⟩,⟨Z1232,Z5212,Z1232,Z1232⟩,⟨Z2068,Z5750,Z2068,Z2068⟩,⟨Z3317,(R Z7020 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z560,(R Z4628 u109 109),Z7699,Z560⟩,⟨Z1459,Z5432,Z1459,Z1459⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6726,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3527,(R Z7124 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),(R Z4815 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5532,Z1723,Z1723⟩,⟨(R u20 Z2670 20),Z6822,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3782,Z7227,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,Z7407,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z4980,Z1109,Z1109⟩,⟨Z1879,Z5661,Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6936,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4464,Z7572,(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5245,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨Z3372,(R Z7044 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z631,Z4694,(R Z7739 u116 116),Z631⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z6751,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,(R (R Z7156 u74 74) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z917,(R Z4836 u76 76),Z917,Z917⟩,⟨Z1756,(R Z5557 u107 107),Z1756,Z1756⟩,⟨(R u20 Z2686 20),Z6850,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3825,Z7253,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3922,Z7289,(R u1 Z14 1)⟩,⟨(R u20 Z978 20),(R Z4864 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5594,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2771 u125 125),Z6880,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R Z7459 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5008,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1961,Z5694,Z1961,Z1961⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6965,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z461 u26 26),Z4534,Z7622,(R Z461 u26 26)⟩,⟨Z1379,Z5274,Z1379,Z1379⟩,⟨Z2242,(R Z5825 u109 109),Z2242,Z2242⟩,⟨Z3430,(R Z7069 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4741 u76 76),Z7783,(R (R Z704 u74 74) u94 94)⟩,⟨Z1614,(R Z5484 u109 109),Z1614,Z1614⟩,⟨(R (R Z2608 u116 116) u122 122),Z6774,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3677,Z7183,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u76 76) u107 107),Z7311,(R u65 Z30 65)⟩,⟨Z1032,(R Z4891 u76 76),Z1032,Z1032⟩,⟨Z1832,Z5615,Z1832,Z1832⟩,⟨(R Z2851 u63 63),(R Z6900 u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z298,Z4376,(R Z7484 u116 116),Z298⟩,⟨(R u20 Z1200 20),Z5042,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u7 Z1990 7),(R Z5720 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6990 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z548,Z4582,Z7667,Z548⟩,⟨(R u20 Z1403 20),Z5308,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,⟨Z3475,(R Z7100 u74 74),Z3475,Z3475⟩⟩,⟨⟨Z798,(R Z4782 u76 76),(R Z7821 u116 116),Z798⟩,⟨(R u65 Z1689 65),Z5517,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6806,Z2657,Z2657⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,Z7358,(R u65 Z64 65)⟩,⟨Z1077,Z4934,Z1077,Z1077⟩,⟨Z1857,Z5644,Z1857,Z1857⟩,⟨(R u64 Z2895 64),Z6922,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4428,Z7518,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2073 112),(R Z5757 u107 107),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3325,(R Z7025 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z564,(R Z4638 u109 109),Z7712,Z564⟩,⟨(R (R Z1470 u30 30) u61 61),Z5438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6732 u74 74),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3534,(R Z7132 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z4822 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z5539,Z1740,Z1740⟩,⟨Z2674,Z6830,Z2674,Z2674⟩,⟨Z3789,(R Z7236 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4208,(R Z7421 u116 116),(R u20 Z160 20)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨(R (R Z1921 u103 103) u109 109),Z5667,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u57 Z2946 57),Z6940,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4476,Z7584,(R u71 Z367 71)⟩,⟨Z1346,(R Z5250 u109 109),Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5790 u107 107) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z7048 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4699,(R Z7746 u116 116),(R (R Z651 u79 79) u109 109)⟩,⟨Z1574,Z5461,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6755,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R (R Z7161 u74 74) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4841 u76 76) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1760,Z5572,Z1760,Z1760⟩,⟨Z2738,Z6857,Z2738,Z2738⟩,⟨Z3837,Z7260,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),Z7295,(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R (R Z4870 u76 76) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1820,(R Z5599 u107 107),Z1820,Z1820⟩,⟨(R u126 Z2807 126),(R Z6887 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z268,Z4348,Z7468,Z268⟩,⟨(R u71 Z1165 71),(R Z5013 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6972,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z494,Z4546,Z7634,Z494⟩,⟨Z1387,(R Z5282 u107 107),Z1387,Z1387⟩,⟨Z2250,(R Z5830 u109 109),Z2250,Z2250⟩,⟨Z3443,(R Z7073 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4746 u76 76),(R Z7792 u116 116),(R u7 Z716 7)⟩,⟨Z1637,Z5495,Z1637,Z1637⟩,⟨Z2613,Z6786,Z2613,Z2613⟩,⟨Z3696,Z7191,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u76 76),Z7325,(R u65 Z34 65)⟩,⟨Z1046,(R Z4896 u76 76),Z1046,Z1046⟩,⟨Z1836,(R Z5621 u107 107),Z1836,Z1836⟩,⟨(R u127 Z2856 127),Z6904,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4392 u109 109),Z7490,(R u7 Z306 7)⟩,⟨Z1217,Z5047,Z1217,Z1217⟩,⟨Z2031,(R Z5729 u109 109),Z2031,Z2031⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z6999 u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z552,(R Z4600 u107 107),(R Z7676 u116 116),Z552⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R (R Z2320 u46 46) u61 61),Z6716,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,(R Z7111 u74 74),Z3509,Z3509⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4803 u76 76),(R Z7828 u116 116),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1698 65),Z5522,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6811,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3739,Z7217,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R Z7375 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4960,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1866,Z5650,Z1866,Z1866⟩,⟨Z2908,Z6926,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z339 7),Z4446,Z7533,(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5231,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2079 u103 103),(R Z5764 u109 109),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3337,(R Z7032 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z570,Z4674,Z7719,Z570⟩,⟨Z1485,Z5443,Z1485,Z1485⟩,⟨(R u112 Z2495 112),(R Z6738 u74 74),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3574,(R Z7140 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u90 Z895 90),(R Z4827 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1746,Z5546,Z1746,Z1746⟩,⟨Z2678,(R Z6837 u116 116),Z2678,Z2678⟩,⟨Z3801,Z7243,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4220 u107 107),Z7437,(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),Z4991,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1925,(R (R Z5672 u107 107) u109 109),Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6946,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,Z4490,(R Z7595 u116 116),Z386⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨Z2173,(R (R Z5794 u107 107) u109 109),Z2173,Z2173⟩,⟨Z3385,(R Z7054 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z657,Z4704,(R Z7752 u116 116),Z657⟩,⟨Z1580,Z5467,Z1580,Z1580⟩,⟨Z2556,Z6759,Z2556,Z2556⟩,⟨Z3620,(R Z7166 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R Z964 u84 84),(R Z4846 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1764,Z5577,Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),Z6863,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,Z7267,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u76 76),Z7299,(R u65 Z22 65)⟩,⟨(R u20 Z987 20),(R (R Z4874 u76 76) u107 107),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1824,Z5605,Z1824,Z1824⟩,⟨(R u126 Z2815 126),(R Z6891 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z272,Z4354,Z7473,Z272⟩,⟨(R u71 Z1172 71),(R (R Z5021 u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,Z5705,Z1972,Z1972⟩,⟨(R u64 Z3088 64),(R Z6980 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z515,(R Z4560 u109 109),(R Z7641 u116 116),Z515⟩,⟨Z1391,(R Z5290 u109 109),Z1391,Z1391⟩,⟨Z2257,Z5854,Z2257,Z2257⟩,⟨Z3451,(R Z7077 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z759,(R Z4771 u76 76),Z7803,Z759⟩,⟨(R (R Z1654 u94 94) u128 128),Z5500,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2623,(R Z6791 u116 116),Z2623,Z2623⟩,⟨Z3712,Z7196,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u76 76),Z7334,(R u1 Z38 1)⟩,⟨Z1058,Z4922,Z1058,Z1058⟩,⟨Z1844,(R Z5628 u109 109),Z1844,Z1844⟩,⟨(R u127 Z2869 127),Z6909,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4408,Z7501,(R u7 Z317 7)⟩,⟨Z1228,Z5052,Z1228,Z1228⟩,⟨(R Z2054 u48 48),Z5744,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7005,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z556,(R Z4610 u107 107),Z7691,Z556⟩,⟨Z1427,Z5427,Z1427,Z1427⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6722,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3521,(R Z7120 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4810 u76 76),(R Z7844 u116 116),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6816 u116 116),Z2665,Z2665⟩,⟨Z3775,Z7222,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R Z7386 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z4973,Z1103,Z1103⟩,⟨(R Z1870 u116 116),Z5657,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6932,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4456,(R Z7562 u116 116),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z5239 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7040 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z609,Z4682,(R Z7725 u116 116),Z609⟩,⟨(R (R Z1496 u94 94) u125 125),Z5448,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6744 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7147 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z908 90),(R Z4832 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1752,(R (R Z5551 u107 107) u109 109),Z1752,Z1752⟩,⟨(R u20 Z2682 20),Z6843,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3808,Z7249,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z194,Z4240,(R Z7442 u116 116),Z194⟩,⟨(R u7 Z1135 7),Z4996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5677 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6953,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,Z7605,(R u1 Z398 1)⟩,⟨Z1366,Z5262,Z1366,Z1366⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5807 u107 107),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3412,(R Z7059 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4722,(R Z7764 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),Z5471,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6764,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,Z7173,Z3647,Z3647⟩⟩,⟨⟨Z969,(R Z4853 u76 76),Z969,Z969⟩,⟨Z1777,Z5582,Z1777,Z1777⟩,⟨Z2757,Z6868,Z2757,Z2757⟩,⟨Z3861,Z7278,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z7285 u116 116),(R u1 Z7 1)⟩,⟨(R u20 Z975 20),(R (R Z4860 u76 76) u109 109),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5590 u109 109),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2767 u125 125),Z6874,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4316,Z7455,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5004 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R Z5684 u109 109),Z1955,Z1955⟩,⟨(R u57 Z3032 57),Z6961,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4514,Z7618,(R u65 Z431 65)⟩,⟨Z1376,(R Z5269 u109 109),Z1376,Z1376⟩,⟨Z2213,(R Z5814 u107 107),Z2213,Z2213⟩,⟨Z3425,(R Z7064 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4738 u76 76),Z7777,(R (R Z701 u74 74) u94 94)⟩,⟨Z1606,(R Z5478 u107 107),Z1606,Z1606⟩,⟨Z2596,Z6770,Z2596,Z2596⟩,⟨Z3663,Z7178,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4006 u76 76),(R Z7305 u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z996 20),(R (R Z4881 u76 76) u109 109),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1829,Z5612,Z1829,Z1829⟩,⟨Z2826,(R Z6896 u74 74),Z2826,Z2826⟩⟩,⟨⟨Z295,Z4362,Z7479,Z295⟩,⟨(R u20 Z1195 20),(R Z5031 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1981 7),Z5714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6986,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4576,Z7656,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1400,Z5304,Z1400,Z1400⟩,⟨Z2282,Z5863,Z2282,Z2282⟩,⟨Z3471,(R Z7095 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R Z782 u48 48),(R Z4778 u76 76),(R Z7813 u116 116),(R Z782 u48 48)⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨Z2637,Z6800,Z2637,Z2637⟩,⟨Z3719,Z7203,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,Z7354,(R u1 Z43 1)⟩,⟨Z1074,(R Z4928 u107 107),Z1074,Z1074⟩,⟨Z1851,Z5640,Z1851,Z1851⟩,⟨Z2885,Z6919,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z328 71),Z4422,Z7512,(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R Z5214 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2070 112),(R (R Z5753 u107 107) u109 109),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3318,Z7021,Z3318,Z3318⟩⟩,⟨⟨Z561,(R Z4630 u109 109),Z7701,Z561⟩,⟨Z1461,Z5433,Z1461,Z1461⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6727,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3528,(R (R Z7126 u74 74) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R Z4816 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5536,Z1724,Z1724⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z3783,Z7228,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4196,Z7412,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z4982 u107 107),Z1114,Z1114⟩,⟨Z1893,(R Z5663 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6937,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4470,(R Z7576 u116 116),(R u71 Z364 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5247,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2151,Z5783,Z2151,Z2151⟩,⟨Z3373,(R Z7045 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4695,Z7741,(R (R Z647 u79 79) u109 109)⟩,⟨Z1554,Z5454,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6752,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7157 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z918 20),(R Z4838 u76 76),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1757,(R Z5560 u109 109),Z1757,Z1757⟩,⟨Z2687,Z6851,Z2687,Z2687⟩,⟨Z3830,(R Z7255 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R Z7292 u116 116),(R u1 Z15 1)⟩,⟨(R u20 Z979 20),(R Z4865 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5595,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 Z2800 126),(R Z6884 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,Z4328,Z7462,Z247⟩,⟨(R u71 Z1158 71),Z5009,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,Z5695,Z1962,Z1962⟩,⟨(R u121 Z3046 121),Z6967,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z462,Z4535,Z7623,Z462⟩,⟨Z1381,Z5275,Z1381,Z1381⟩,⟨Z2244,(R Z5826 u109 109),Z2244,Z2244⟩,⟨Z3433,(R Z7070 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4742 u76 76) u107 107),(R Z7785 u116 116),(R u7 Z707 7)⟩,⟨(R u64 Z1616 64),(R Z5485 u109 109),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6780,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3689,(R Z7186 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u76 76) u107 107),Z7314,(R u65 Z31 65)⟩,⟨Z1038,(R Z4892 u76 76),Z1038,Z1038⟩,⟨Z1833,(R (R Z5617 u107 107) u109 109),Z1833,Z1833⟩,⟨Z2852,Z6901,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z302 7),Z4380,Z7485,(R u7 Z302 7)⟩,⟨Z1206,Z5043,Z1206,Z1206⟩,⟨(R u7 Z1993 7),(R Z5722 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6991,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z549,Z4584,(R Z7671 u116 116),Z549⟩,⟨Z1404,Z5310,Z1404,Z1404⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6713 u74 74),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3501,(R Z7101 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u112 Z799 112),(R Z4799 u76 76),Z7822,(R u112 Z799 112)⟩,⟨(R u65 Z1692 65),Z5518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6807,Z2658,Z2658⟩,⟨Z3735,(R Z7213 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,Z7364,(R u65 Z65 65)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨(R u64 Z2896 64),Z6923,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4430,(R Z7520 u116 116),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5225,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u112 Z2074 112),(R Z5758 u107 107),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3326,Z7026,Z3326,Z3326⟩⟩,⟨⟨Z565,(R Z4640 u109 109),Z7713,Z565⟩,⟨(R (R Z1472 u30 30) u61 61),Z5439,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6733 u74 74),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3550,(R Z7133 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),(R Z4823 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5540,Z1741,Z1741⟩,⟨(R u20 Z2675 20),Z6832,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3792,Z7238,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4210,Z7423,(R u20 Z161 20)⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1922 u109 109),Z5668,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6941,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4478 u107 107),(R Z7586 u116 116),(R u71 Z368 71)⟩,⟨Z1347,Z5252,Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5791 u107 107) u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7049 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z652,Z4700,Z7748,Z652⟩,⟨(R Z1577 u63 63),Z5462,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7162 u74 74),Z3611,Z3611⟩⟩,⟨⟨Z943,(R Z4843 u76 76),Z943,Z943⟩,⟨Z1761,Z5573,Z1761,Z1761⟩,⟨(R (R Z2740 u54 54) u61 61),Z6858,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3839,Z7261,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3984 u76 76),Z7296,(R u65 Z19 65)⟩,⟨(R u20 Z984 20),(R (R Z4871 u76 76) u107 107),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1821,(R Z5600 u109 109),Z1821,Z1821⟩,⟨(R u126 Z2809 126),(R Z6888 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z269,Z4351,Z7469,Z269⟩,⟨(R u71 Z1167 71),Z5015,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u121 Z3059 121),Z6974,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,Z4548,Z7636,Z500⟩,⟨Z1388,(R Z5283 u107 107),Z1388,Z1388⟩,⟨Z2251,(R Z5832 u109 109),Z2251,Z2251⟩,⟨Z3445,(R Z7074 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z4747 u76 76),Z7798,(R u7 Z719 7)⟩,⟨Z1638,Z5496,Z1638,Z1638⟩,⟨Z2618,Z6787,Z2618,Z2618⟩,⟨Z3707,Z7192,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),Z7326,Z35⟩,⟨Z1047,(R Z4898 u76 76),Z1047,Z1047⟩,⟨Z1837,(R Z5622 u107 107),Z1837,Z1837⟩,⟨(R u127 Z2860 127),Z6905,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4400,Z7491,(R u7 Z314 7)⟩,⟨Z1222,Z5048,Z1222,Z1222⟩,⟨Z2042,(R Z5730 u109 109),Z2042,Z2042⟩,⟨(R u127 Z3255 127),Z7001,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z553,(R Z4602 u107 107),(R Z7680 u116 116),Z553⟩,⟨(R u20 Z1414 20),Z5421,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6718,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3512,(R Z7112 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z811,(R (R Z4804 u76 76) u107 107),(R Z7832 u116 116),Z811⟩,⟨(R u65 Z1700 65),(R Z5523 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6812,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3741,Z7218,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4088 u107 107),Z7377,Z88⟩,⟨(R (R Z1100 u30 30) u54 54),Z4962,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),Z5653,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2914,Z6927,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),Z4448,Z7540,(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z5765 u109 109),Z2083,Z2083⟩,⟨Z3339,(R Z7036 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z599,Z4675,(R Z7721 u116 116),Z599⟩,⟨Z1487,Z5444,Z1487,Z1487⟩,⟨(R u112 Z2498 112),(R Z6741 u74 74),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3575,(R Z7141 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z897,(R Z4828 u76 76),Z897,Z897⟩,⟨Z1749,Z5547,Z1749,Z1749⟩,⟨(R u20 Z2679 20),Z6840,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3803,Z7244,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4224 u109 109),Z7438,(R Z190 u84 84)⟩,⟨(R Z1128 u94 94),Z4992,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1928,(R Z5674 u107 107),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6947,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4492,Z7598,Z387⟩,⟨Z1363,Z5256,Z1363,Z1363⟩,⟨(R Z2183 u122 122),(R Z5802 u107 107),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3386,(R Z7055 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4712,Z7754,Z663⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,⟨Z3642,(R (R Z7168 u74 74) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z966 u84 84),(R Z4847 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨Z2748,Z6864,Z2748,Z2748⟩,⟨Z3858,(R Z7270 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u76 76),Z7300,(R u65 Z23 65)⟩,⟨(R u20 Z988 20),(R (R Z4877 u76 76) u109 109),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R Z6892 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,Z4355,Z7474,Z287⟩,⟨(R u71 Z1174 71),(R Z5023 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1973,(R Z5708 u107 107),Z1973,Z1973⟩,⟨(R u64 Z3089 64),Z6982,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z517,Z4566,Z7644,Z517⟩,⟨Z1392,Z5299,Z1392,Z1392⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3454,(R Z7078 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z770,(R Z4772 u76 76),(R Z7806 u116 116),Z770⟩,⟨(R (R Z1655 u94 94) u128 128),Z5501,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2630,Z6793,Z2630,Z2630⟩,⟨Z3713,Z7197,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4040 u76 76),Z7337,(R u1 Z39 1)⟩,⟨Z1062,Z4923,Z1062,Z1062⟩,⟨Z1845,(R Z5629 u109 109),Z1845,Z1845⟩,⟨(R Z2874 u103 103),Z6911,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z318 71),Z4410,Z7503,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5054,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2055 u48 48),Z5745,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7007 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z557,(R Z4612 u107 107),Z7693,Z557⟩,⟨(R u90 Z1433 90),Z5428,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2391 126),Z6723,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7121 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),(R Z4811 u76 76),(R Z7848 u116 116),(R u65 Z840 65)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨Z2667,Z6817,Z2667,Z2667⟩,⟨Z3776,Z7223,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R Z7393 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4976,Z1105,Z1105⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R Z2928 u128 128),Z6933,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4458,Z7567,(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z5241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7041 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z620,Z4684,(R Z7728 u116 116),Z620⟩,⟨(R (R Z1497 u94 94) u125 125),Z5449,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z6746 u74 74) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7152 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z909,(R Z4833 u76 76),Z909,Z909⟩,⟨Z1753,(R Z5553 u107 107),Z1753,Z1753⟩,⟨Z2683,Z6844,Z2683,Z2683⟩,⟨Z3821,Z7250,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4242,Z7443,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z4997,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5678 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4502,Z7608,(R u65 Z424 65)⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5808 u107 107),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3413,(R Z7060 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4724,(R Z7768 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R (R Z5473 u107 107) u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6765,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7174,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z971 20),(R Z4855 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨Z2758,Z6869,Z2758,Z2758⟩,⟨Z3862,Z7279,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35217 ok35217)
